"""Decision-oriented adaptive calibration framework and baseline acquisition policies.

Implements the sequential acquisition loop:

    a^* = argmax_a  [ G(pi) - E_{Z | a, pi}[G(pi_{a, Z})] ] / c(a),

with physical measurement-round cost model ``c(a) = N_a * (T_a + c_0)``.

Provides:
- Exact outcome enumeration for single-shot / tractable discrete observation spaces.
- Stratified common-random-number (CRN) posterior-predictive Monte Carlo for
  multi-shot batches, guaranteeing exact zero utility on uninformative actions
  and minimal variance across candidate actions.
- All comparative baseline policies under an identical prior, likelihood,
  recovery rule, cost model, and anytime-valid stopping certificate:
    ``decision_oriented``, ``info_gain``, ``fixed_short``, ``fixed_full``,
    ``uniform``, ``random``, ``progressive``, ``oracle_horizon``, ``oracle_decoder``.
"""

from __future__ import annotations

from dataclasses import dataclass, field
import time
from typing import Any, Callable

import numpy as np

from renewal_qec.decision_risk import (
    CrossDecodingRiskProblem,
    ExactCosetDecisionProblem,
    kl_divergence,
)
from renewal_qec.sequential_certification import (
    CertificateStatus,
    LowDimAdequacyGuard,
    SequentialCertifier,
)


def posterior_entropy(posterior: np.ndarray) -> float | np.ndarray:
    """Shannon entropy ``H(pi) = -sum_m pi_m log pi_m`` (nats) for 1D or 2D batch."""
    pi = np.asarray(posterior, dtype=np.float64)
    single = pi.ndim == 1
    pi2 = pi[None, :] if single else pi
    with np.errstate(divide="ignore", invalid="ignore"):
        terms = np.where(pi2 > 1e-300, -pi2 * np.log(np.maximum(pi2, 1e-300)), 0.0)
    out = np.maximum(terms.sum(axis=1), 0.0)
    return float(out[0]) if single else out


@dataclass(frozen=True)
class CalibrationAction:
    """A prospective syndrome-acquisition action at calibration horizon ``horizon``."""

    name: str
    horizon: int
    batch_size: int
    cost_overhead: float = 0.0

    @property
    def cost(self) -> float:
        """Physical measurement-round acquisition cost ``N_a * (T_a + c_0)``."""
        return float(self.batch_size) * (float(self.horizon) + float(self.cost_overhead))


@dataclass
class DiscreteObservationModel:
    """Exact discrete syndrome likelihood table across candidate actions.

    ``likelihoods[action.name]`` has shape ``(M, K_a)`` where row ``m`` is the
    probability distribution over ``K_a`` discrete syndrome outcomes at that
    action's horizon under candidate law ``theta_m``.
    """

    likelihoods: dict[str, np.ndarray]

    def __post_init__(self) -> None:
        self.log_likelihoods: dict[str, np.ndarray] = {}
        self.cdfs: dict[str, np.ndarray] = {}
        self._active_bins: dict[str, np.ndarray] = {}
        for key, mat in self.likelihoods.items():
            p = np.asarray(mat, dtype=np.float64)
            if p.ndim != 2:
                raise ValueError(f"Expected 2D likelihood table for {key}, got {p.shape}")
            if np.any(p < -1e-12):
                raise ValueError(f"Negative likelihoods in {key}: min={p.min()}")
            p = np.clip(p, 0.0, None)
            p = p / p.sum(axis=1, keepdims=True)
            self.likelihoods[key] = p
            with np.errstate(divide="ignore"):
                self.log_likelihoods[key] = np.where(p > 0.0, np.log(p), -np.inf)
            # Compress zero-probability columns for fast multinomial sampling & exact enum
            nonzero = np.where(p.max(axis=0) > 0.0)[0]
            self._active_bins[key] = nonzero
            p_nz = p[:, nonzero]
            cdf = np.cumsum(p_nz, axis=1)
            cdf[:, -1] = 1.0
            self.cdfs[key] = cdf

    def sample_counts(
        self,
        action_name: str,
        probs: np.ndarray,
        batch_size: int,
        rng: np.random.Generator,
    ) -> np.ndarray:
        """Sample a multinomial count vector of length ``K_a`` from ``probs``."""
        p = np.asarray(probs, dtype=np.float64)
        k = p.size
        if k > max(256, 4 * batch_size):
            cdf = np.cumsum(np.clip(p, 0.0, None))
            cdf /= cdf[-1]
            idx = np.searchsorted(cdf, rng.random(batch_size), side="right")
            np.minimum(idx, k - 1, out=idx)
            return np.bincount(idx, minlength=k)
        p = np.clip(p, 0.0, None)
        p = p / p.sum()
        return rng.multinomial(batch_size, p)

    def sample_model_counts(
        self,
        action_name: str,
        model_idx: int,
        batch_size: int,
        rng: np.random.Generator,
    ) -> np.ndarray:
        """Fast cached-CDF multinomial draw for in-family candidate ``model_idx``."""
        nz = self._active_bins[action_name]
        k_full = self.likelihoods[action_name].shape[1]
        if nz.size > max(256, 4 * batch_size):
            cdf = self.cdfs[action_name][model_idx]
            idx_nz = np.searchsorted(cdf, rng.random(batch_size), side="right")
            np.minimum(idx_nz, nz.size - 1, out=idx_nz)
            counts = np.zeros(k_full, dtype=np.int64)
            np.add.at(counts, nz[idx_nz], 1)
            return counts
        return rng.multinomial(batch_size, self.likelihoods[action_name][model_idx])

    def sample_model_log_likelihood(
        self,
        action_name: str,
        model_idx: int,
        batch_size: int,
        rng: np.random.Generator,
    ) -> np.ndarray:
        """Fast sparse draw returning exact batch log-likelihoods ``[M]`` without dense allocation."""
        nz = self._active_bins[action_name]
        cdf = self.cdfs[action_name][model_idx]
        idx_nz = np.searchsorted(cdf, rng.random(batch_size), side="right")
        np.minimum(idx_nz, nz.size - 1, out=idx_nz)
        return self.log_likelihoods[action_name][:, nz[idx_nz]].sum(axis=1)

    def batch_log_likelihood(self, action_name: str, counts: np.ndarray) -> np.ndarray:
        """Exact log-likelihood vector ``[M]`` for observed bin counts."""
        c = np.asarray(counts, dtype=np.float64)
        nz = c > 0.0
        if not np.any(nz):
            return np.zeros(self.likelihoods[action_name].shape[0], dtype=np.float64)
        ll_mat = self.log_likelihoods[action_name][:, nz]  # (M, n_nz)
        # Careful: 0 * (-inf) avoided because we already filtered to c > 0
        return ll_mat @ c[nz]


def _posterior_from_counts(
    posterior: np.ndarray,
    log_p_active: np.ndarray,
    counts_active: np.ndarray,
) -> np.ndarray:
    """Compute batch of updated posteriors ``(B, M)`` given active-bin counts ``(B, K_nz)``."""
    active_models = np.where(posterior > 1e-15)[0]
    m_total = posterior.size
    b_size = counts_active.shape[0]
    out = np.zeros((b_size, m_total), dtype=np.float64)
    if active_models.size == 1:
        out[:, active_models[0]] = 1.0
        return out

    log_pi_a = np.log(posterior[active_models])  # (M_a,)
    lp_a = log_p_active[active_models]  # (M_a, K_nz)

    # Identify impossible draws per active model without generating NaN from 0 * (-inf)
    has_zero_prob = ~np.isfinite(lp_a)
    safe_lp = np.where(has_zero_prob, 0.0, lp_a)
    ll = counts_active @ safe_lp.T  # (B, M_a)
    if np.any(has_zero_prob):
        impossible = (counts_active > 0) @ has_zero_prob.T  # (B, M_a)
        ll = np.where(impossible > 0, -np.inf, ll)

    log_unnorm = ll + log_pi_a[None, :]
    max_l = np.max(log_unnorm, axis=1, keepdims=True)
    # Guard against rows where all active models had -inf (should not occur for predictive draws)
    finite_row = np.isfinite(max_l[:, 0])
    w = np.zeros_like(log_unnorm)
    if np.any(finite_row):
        w[finite_row] = np.exp(log_unnorm[finite_row] - max_l[finite_row])
        w[finite_row] /= w[finite_row].sum(axis=1, keepdims=True)
    if not np.all(finite_row):
        w[~finite_row] = posterior[active_models][None, :]
    out[:, active_models] = w
    return out


def score_action_exact(
    action: CalibrationAction,
    posterior: np.ndarray,
    obs_model: DiscreteObservationModel,
    decision_problem: ExactCosetDecisionProblem | CrossDecodingRiskProblem,
    objective: str = "decision_oriented",
) -> dict[str, float]:
    """Exact outcome-enumeration acquisition utility for a single-shot action (``batch_size == 1``)."""
    if action.batch_size != 1:
        raise ValueError("Exact enumeration requires batch_size == 1; use score_action_mc for batches.")

    pi = np.asarray(posterior, dtype=np.float64)
    pi = pi / pi.sum()
    nz_bins = obs_model._active_bins[action.name]
    p_mat = obs_model.likelihoods[action.name][:, nz_bins]  # (M, K_nz)

    # Predictive probability p(z) = sum_m pi_m P(z | theta_m)
    p_pred = pi @ p_mat  # (K_nz,)
    valid = p_pred > 1e-15
    p_pred_v = p_pred[valid]
    # Posterior pi_{a, z}(m) = pi_m * P(z | theta_m) / p(z)
    post_next = (pi[:, None] * p_mat[:, valid]) / p_pred_v[None, :]  # (M, K_v)
    post_next = post_next.T  # (K_v, M)

    if objective == "decision_oriented":
        cur = float(decision_problem.expected_excess_risk(pi))
        nxt = np.asarray(decision_problem.expected_excess_risk(post_next), dtype=np.float64)
    elif objective == "info_gain":
        cur = float(posterior_entropy(pi))
        nxt = np.asarray(posterior_entropy(post_next), dtype=np.float64)
    else:
        raise ValueError(f"Unknown objective: {objective}")

    expected_next = float(p_pred_v @ nxt)
    reduction = max(cur - expected_next, 0.0)
    return {
        "current": cur,
        "expected_next": expected_next,
        "reduction": reduction,
        "utility_per_cost": reduction / max(action.cost, 1e-12),
    }


def score_action_mc(
    action: CalibrationAction,
    posterior: np.ndarray,
    obs_model: DiscreteObservationModel,
    decision_problem: ExactCosetDecisionProblem | CrossDecodingRiskProblem,
    objective: str = "decision_oriented",
    n_mc_per_model: int = 32,
    rng: np.random.Generator | None = None,
    crn_seed: int | None = None,
) -> dict[str, float]:
    """Stratified CRN posterior-predictive Monte Carlo acquisition utility for arbitrary ``batch_size``.

    Computes ``E_{Z|a,pi}[f(pi_{a,Z})] = sum_m pi_m E_{Z ~ P_a(.|m)^{N_a}}[f(pi_{a,Z})]``.
    If all active models share the exact same observation distribution at ``action``,
    returns exact ``0.0`` reduction with zero Monte Carlo noise.
    """
    if action.batch_size == 1:
        return score_action_exact(action, posterior, obs_model, decision_problem, objective=objective)

    pi = np.asarray(posterior, dtype=np.float64)
    pi = pi / pi.sum()
    active_models = np.where(pi > 1e-6)[0]
    if active_models.size == 0:
        active_models = np.array([int(np.argmax(pi))], dtype=int)

    if objective == "decision_oriented":
        cur = (
            float(decision_problem.expected_excess_risk(pi, use_acq_pruned=True))
            if isinstance(decision_problem, ExactCosetDecisionProblem)
            else float(decision_problem.expected_excess_risk(pi))
        )
    elif objective == "info_gain":
        cur = float(posterior_entropy(pi))
    else:
        raise ValueError(f"Unknown objective: {objective}")

    if active_models.size <= 1 or cur <= 1e-15:
        return {
            "current": cur,
            "expected_next": cur,
            "reduction": 0.0,
            "utility_per_cost": 0.0,
        }

    nz_bins = obs_model._active_bins[action.name]
    p_active = obs_model.likelihoods[action.name][:, nz_bins]
    lp_active = obs_model.log_likelihoods[action.name][:, nz_bins]

    # Exact short-circuit if all active models are indistinguishable under this action
    p_sub = p_active[active_models]
    if np.max(np.abs(p_sub - p_sub[0:1, :])) <= 1e-13:
        return {
            "current": cur,
            "expected_next": cur,
            "reduction": 0.0,
            "utility_per_cost": 0.0,
        }

    local_rng = np.random.default_rng(crn_seed) if crn_seed is not None else (
        rng if rng is not None else np.random.default_rng(0)
    )

    # Exact proportional stratification: allocate total_mc draws across active models
    # so compute stays O(total_mc) even for large candidate libraries (M = 45+).
    pi_act = pi[active_models]
    pi_act = pi_act / pi_act.sum()
    total_mc = max(64, min(int(n_mc_per_model) * active_models.size, int(n_mc_per_model) * 6))
    alloc = np.maximum(1, np.round(total_mc * pi_act).astype(int))
    k_nz = p_active.shape[1]
    use_sparse_index = k_nz > max(256, 4 * action.batch_size)

    if use_sparse_index:
        # Exact sparse-index multinomial simulation: O(M_a * total_mc * N_a) independent of K_nz!
        cdfs = obs_model.cdfs[action.name]  # (M, K_nz)
        lp_sub = lp_active[active_models]  # (M_a, K_nz)
        log_pi_a = np.log(pi[active_models])
        m_total = pi.size

        post_chunks = []
        weights_list = []
        for idx_local, m in enumerate(active_models):
            nm = int(alloc[idx_local])
            u = local_rng.random((nm, action.batch_size))
            idx = np.searchsorted(cdfs[m], u, side="right")
            np.minimum(idx, k_nz - 1, out=idx)
            # lp_sub[:, idx] has shape (M_a, nm, N_a) -> sum over N_a -> (nm, M_a)
            ll = lp_sub[:, idx].sum(axis=2).T
            log_unnorm = ll + log_pi_a[None, :]
            max_l = np.max(log_unnorm, axis=1, keepdims=True)
            finite_row = np.isfinite(max_l[:, 0])
            w = np.zeros_like(log_unnorm)
            if np.any(finite_row):
                w[finite_row] = np.exp(log_unnorm[finite_row] - max_l[finite_row])
                w[finite_row] /= w[finite_row].sum(axis=1, keepdims=True)
            if not np.all(finite_row):
                w[~finite_row] = pi[active_models][None, :]
            out_m = np.zeros((nm, m_total), dtype=np.float64)
            out_m[:, active_models] = w
            post_chunks.append(out_m)
            weights_list.append(np.full(nm, pi_act[idx_local] / nm, dtype=np.float64))

        post_next = np.vstack(post_chunks)
        all_weights = np.concatenate(weights_list)
        all_weights /= all_weights.sum()
    else:
        # Stratified dense multinomial draws per active model (fast when K_nz is small)
        weights_list = []
        counts_list = []
        for idx_local, m in enumerate(active_models):
            nm = int(alloc[idx_local])
            c_m = local_rng.multinomial(action.batch_size, p_active[m], size=nm)
            counts_list.append(c_m)
            weights_list.append(np.full(nm, pi_act[idx_local] / nm, dtype=np.float64))

        all_counts = np.vstack(counts_list).astype(np.float64)
        all_weights = np.concatenate(weights_list)
        all_weights /= all_weights.sum()
        post_next = _posterior_from_counts(pi, lp_active, all_counts)
    if objective == "decision_oriented":
        vals = np.asarray(
            decision_problem.expected_excess_risk(post_next, use_acq_pruned=True)
            if isinstance(decision_problem, ExactCosetDecisionProblem)
            else decision_problem.expected_excess_risk(post_next),
            dtype=np.float64,
        )
    else:
        vals = np.asarray(posterior_entropy(post_next), dtype=np.float64)

    expected_next = float(all_weights @ vals)
    reduction = max(cur - expected_next, 0.0)
    return {
        "current": cur,
        "expected_next": expected_next,
        "reduction": reduction,
        "utility_per_cost": reduction / max(action.cost, 1e-12),
    }


def select_acquisition(
    policy: str,
    actions: list[CalibrationAction],
    posterior: np.ndarray,
    obs_model: DiscreteObservationModel,
    decision_problem: ExactCosetDecisionProblem | CrossDecodingRiskProblem,
    step_idx: int,
    rng: np.random.Generator,
    oracle_horizon: int | None = None,
    n_mc_per_model: int = 32,
    progressive_steps_per_horizon: int = 2,
) -> tuple[CalibrationAction, dict[str, Any]]:
    """Choose the next calibration action according to ``policy``."""
    if not actions:
        raise ValueError("actions must be non-empty")

    sorted_actions = sorted(actions, key=lambda a: (a.horizon, a.batch_size))

    if policy == "fixed_short":
        return sorted_actions[0], {"policy": policy}
    if policy == "fixed_full":
        return sorted_actions[-1], {"policy": policy}
    if policy == "uniform":
        return sorted_actions[step_idx % len(sorted_actions)], {"policy": policy}
    if policy == "random":
        idx = int(rng.integers(0, len(sorted_actions)))
        return sorted_actions[idx], {"policy": policy}
    if policy == "progressive":
        tier = min(step_idx // max(progressive_steps_per_horizon, 1), len(sorted_actions) - 1)
        return sorted_actions[tier], {"policy": policy, "tier": tier}
    if policy == "oracle_horizon":
        if oracle_horizon is None:
            raise ValueError("oracle_horizon must be provided for policy='oracle_horizon'")
        matches = [a for a in sorted_actions if a.horizon == oracle_horizon]
        if matches:
            return matches[0], {"policy": policy, "oracle_horizon": oracle_horizon}
        # Fallback to closest horizon >= oracle_horizon
        ge = [a for a in sorted_actions if a.horizon >= oracle_horizon]
        chosen = ge[0] if ge else sorted_actions[-1]
        return chosen, {"policy": policy, "oracle_horizon": oracle_horizon}

    if policy in ("decision_oriented", "info_gain"):
        crn_seed = int(rng.integers(0, 2**31 - 1))
        scores: dict[str, dict[str, float]] = {}
        best_action: CalibrationAction | None = None
        best_val = -1.0
        for act in sorted_actions:
            s = score_action_mc(
                act,
                posterior,
                obs_model,
                decision_problem,
                objective=policy,
                n_mc_per_model=n_mc_per_model,
                crn_seed=crn_seed,
            )
            scores[act.name] = s
            val = s["utility_per_cost"]
            # Prefer shorter/cheaper horizon on exact ties
            if val > best_val + 1e-14:
                best_val = val
                best_action = act
        assert best_action is not None
        return best_action, {
            "policy": policy,
            "best_utility_per_cost": best_val,
            "scores": {k: v["utility_per_cost"] for k, v in scores.items()},
        }

    raise ValueError(f"Unknown acquisition policy: {policy}")


@dataclass
class EpisodeTrajectory:
    """Full trajectory record of one adaptive calibration episode."""

    policy: str
    true_model_name: str
    true_model_idx: int | None
    certified: bool
    stop_reason: str
    total_cost: float
    total_shots: int
    total_rounds: int
    max_horizon_used: int
    n_steps: int
    final_posterior: np.ndarray
    final_confidence_set: np.ndarray
    final_risk_bound: float
    true_excess_risk: float
    true_rel_excess_risk: float
    true_bayes_risk: float
    true_deployed_risk: float
    certificate_valid_for_truth: bool | None
    true_in_confidence_set: bool | None
    compute_time_sec: float
    steps: list[dict[str, Any]] = field(default_factory=list)


def run_calibration_episode(
    policy: str,
    actions: list[CalibrationAction],
    obs_model: DiscreteObservationModel,
    decision_problem: ExactCosetDecisionProblem | CrossDecodingRiskProblem,
    prior: np.ndarray,
    budget_cost: float,
    tolerance: float,
    alpha: float = 0.05,
    relative: bool = True,
    zero_risk_abs_tol: float = 1e-4,
    adequacy_alpha: float = 0.0,
    true_model_idx: int | None = None,
    true_model_name: str = "unknown",
    true_obs_probs: dict[str, np.ndarray] | None = None,
    true_eval_fn: Callable[[np.ndarray], tuple[float, float]] | None = None,
    oracle_horizon: int | None = None,
    initial_action: CalibrationAction | None = None,
    n_mc_per_model: int = 32,
    seed: int = 0,
    record_steps: bool = True,
    stop_on_zero_utility: bool = False,
    stop_mode: str = "decision",
    param_entropy_tol: float = 0.05,
    tv_tol: float = 0.01,
    kl_tol: float = 1e-3,
    param_vectors: np.ndarray | None = None,
    param_tol: float = 0.05,
    lowdim_adequacy_guard: LowDimAdequacyGuard | None = None,
    adequacy_split_fraction: float = 0.0,
) -> EpisodeTrajectory:
    """Execute one complete sequential calibration episode under ``policy``.

    Either ``true_model_idx`` (in-family candidate index) OR ``true_obs_probs`` +
    ``true_eval_fn`` (out-of-family / misspecified generating law) must be supplied.
    ``true_eval_fn(posterior) -> (deployed_risk, bayes_risk)`` evaluates the true
    held-out logical error rate without ever exposing logical labels to calibration.
    """
    t0 = time.perf_counter()
    rng = np.random.default_rng(seed)

    if true_model_idx is None and true_obs_probs is None:
        raise ValueError("Must specify either true_model_idx or true_obs_probs")

    def _eval_truth(post: np.ndarray) -> tuple[float, float, float, float]:
        if true_eval_fn is not None:
            r_dep, r_opt = true_eval_fn(post)
            ex = max(r_dep - r_opt, 0.0)
            rel = ex / r_opt if r_opt > 1e-12 else (0.0 if ex <= 1e-12 else float("inf"))
            return float(r_dep), float(r_opt), float(ex), float(rel)
        assert true_model_idx is not None
        r_all = decision_problem.rule_risks(post)
        r_dep = float(r_all[true_model_idx])
        r_opt = float(decision_problem.bayes_risk[true_model_idx])
        ex = max(r_dep - r_opt, 0.0)
        rel = ex / r_opt if r_opt > 1e-12 else (0.0 if ex <= 1e-12 else float("inf"))
        return r_dep, r_opt, ex, rel

    # Oracle decoder reference: zero cost, exact true law
    if policy == "oracle_decoder":
        if true_model_idx is not None:
            p_true = np.zeros(decision_problem.n_models, dtype=np.float64)
            p_true[true_model_idx] = 1.0
            r_dep, r_opt, ex, rel = _eval_truth(p_true)
        else:
            p_true = np.asarray(prior, dtype=np.float64)
            r_dep, r_opt, ex, rel = _eval_truth(p_true)
            r_dep, ex, rel = r_opt, 0.0, 0.0
        return EpisodeTrajectory(
            policy=policy,
            true_model_name=true_model_name,
            true_model_idx=true_model_idx,
            certified=True,
            stop_reason="oracle",
            total_cost=0.0,
            total_shots=0,
            total_rounds=0,
            max_horizon_used=0,
            n_steps=0,
            final_posterior=p_true,
            final_confidence_set=np.array([true_model_idx] if true_model_idx is not None else [], dtype=int),
            final_risk_bound=0.0,
            true_excess_risk=ex,
            true_rel_excess_risk=rel,
            true_bayes_risk=r_opt,
            true_deployed_risk=r_dep,
            certificate_valid_for_truth=True,
            true_in_confidence_set=True if true_model_idx is not None else None,
            compute_time_sec=time.perf_counter() - t0,
            steps=[],
        )

    certifier = SequentialCertifier(
        prior=prior,
        alpha=alpha,
        monotone=True,
        adequacy_alpha=adequacy_alpha,
    )
    if lowdim_adequacy_guard is not None:
        lowdim_adequacy_guard.reset()

    # Precompute pairwise TV / KL matrices on the longest action if needed for conventional stop modes
    max_act_name = max(actions, key=lambda a: a.horizon).name
    p_ref_mat = obs_model.likelihoods[max_act_name]
    tv_mat: np.ndarray | None = None
    kl_mat: np.ndarray | None = None
    if stop_mode == "tv_tol":
        m_n = p_ref_mat.shape[0]
        tv_mat = np.zeros((m_n, m_n), dtype=np.float64)
        for ii in range(m_n):
            for jj in range(ii + 1, m_n):
                tv = 0.5 * float(np.sum(np.abs(p_ref_mat[ii] - p_ref_mat[jj])))
                tv_mat[ii, jj] = tv_mat[jj, ii] = tv
    elif stop_mode == "kl_tol":
        m_n = p_ref_mat.shape[0]
        kl_mat = np.zeros((m_n, m_n), dtype=np.float64)
        for ii in range(m_n):
            for jj in range(m_n):
                if ii != jj:
                    kl_mat[ii, jj] = kl_divergence(p_ref_mat[ii], p_ref_mat[jj])

    spent_cost = 0.0
    total_shots = 0
    total_rounds = 0
    max_horizon_used = 0
    step_idx = 0
    step_log: list[dict[str, Any]] = []
    stop_reason = "budget_exhausted"
    status: CertificateStatus
    lowdim_adeq_passed = True
    lowdim_adeq_models = np.arange(decision_problem.n_models, dtype=int)

    def _acquire(act: CalibrationAction) -> None:
        nonlocal spent_cost, total_shots, total_rounds, max_horizon_used
        nonlocal lowdim_adeq_passed, lowdim_adeq_models
        if true_obs_probs is None and adequacy_alpha == 0.0 and lowdim_adequacy_guard is None:
            assert true_model_idx is not None
            dll = obs_model.sample_model_log_likelihood(act.name, true_model_idx, act.batch_size, rng)
            certifier.update(dll)
        else:
            if lowdim_adequacy_guard is not None and adequacy_split_fraction > 0.0 and act.batch_size >= 4:
                # Strict disjoint fit / validation split inside each paid batch!
                n_val = max(1, int(round(act.batch_size * adequacy_split_fraction)))
                n_fit = act.batch_size - n_val
                if true_obs_probs is not None:
                    p_true = true_obs_probs[act.name]
                    counts_fit = obs_model.sample_counts(act.name, p_true, n_fit, rng)
                    counts_val = obs_model.sample_counts(act.name, p_true, n_val, rng)
                else:
                    assert true_model_idx is not None
                    counts_fit = obs_model.sample_model_counts(act.name, true_model_idx, n_fit, rng)
                    counts_val = obs_model.sample_model_counts(act.name, true_model_idx, n_val, rng)
                dll = obs_model.batch_log_likelihood(act.name, counts_fit)
                certifier.update(dll, action_key=act.name, bin_counts=counts_fit)
                ld_res = lowdim_adequacy_guard.update_and_check(act.name, counts_val)
                lowdim_adeq_passed = bool(ld_res["adequacy_passed"])
                lowdim_adeq_models = ld_res["adequate_models"]
            else:
                if true_obs_probs is not None:
                    p_true = true_obs_probs[act.name]
                    counts = obs_model.sample_counts(act.name, p_true, act.batch_size, rng)
                else:
                    assert true_model_idx is not None
                    counts = obs_model.sample_model_counts(act.name, true_model_idx, act.batch_size, rng)
                dll = obs_model.batch_log_likelihood(act.name, counts)
                certifier.update(dll, action_key=act.name, bin_counts=counts)
                if lowdim_adequacy_guard is not None:
                    ld_res = lowdim_adequacy_guard.update_and_check(act.name, counts)
                    lowdim_adeq_passed = bool(ld_res["adequacy_passed"])
                    lowdim_adeq_models = ld_res["adequate_models"]
        spent_cost += act.cost
        total_shots += act.batch_size
        total_rounds += act.batch_size * act.horizon
        max_horizon_used = max(max_horizon_used, act.horizon)

    # Optional initial short-window calibration step
    if initial_action is not None and initial_action.cost <= budget_cost + 1e-12:
        _acquire(initial_action)
        step_idx += 1

    while True:
        post = certifier.posterior()
        override_cset = None
        lowdim_rejected_cset = False
        if lowdim_adequacy_guard is not None:
            c_raw = certifier.confidence_set(include_adequacy=True)
            if not lowdim_adeq_passed:
                override_cset = np.array([], dtype=int)
                lowdim_rejected_cset = True
            else:
                override_cset = np.intersect1d(c_raw, lowdim_adeq_models)
                if c_raw.size > 0 and override_cset.size == 0:
                    lowdim_rejected_cset = True
        status = certifier.check_certificate(
            decision_problem,
            tolerance=tolerance,
            relative=relative,
            zero_risk_abs_tol=zero_risk_abs_tol,
            override_confidence_set=override_cset,
        )
        if lowdim_adequacy_guard is not None and lowdim_rejected_cset:
            status = CertificateStatus(
                certified=False,
                reason="model_inadequate",
                confidence_set=np.array([], dtype=int),
                risk_bound=float("inf"),
                worst_abs_risk=float("inf"),
                worst_rel_risk=float("inf"),
                max_e_values=status.max_e_values,
                current_e_values=status.current_e_values,
                adequacy_passed=False,
                adequacy_e_values=status.adequacy_e_values,
                worst_model=None,
            )

        if record_steps:
            r_dep, r_opt, ex, rel = _eval_truth(post)
            step_log.append(
                {
                    "step": step_idx,
                    "cost": spent_cost,
                    "shots": total_shots,
                    "rounds": total_rounds,
                    "max_horizon": max_horizon_used,
                    "expected_regret": float(decision_problem.expected_excess_risk(post)),
                    "entropy": float(posterior_entropy(post)),
                    "risk_bound": float(status.risk_bound) if np.isfinite(status.risk_bound) else None,
                    "cset_size": int(status.confidence_set.size),
                    "certified": bool(status.certified),
                    "true_excess_risk": ex,
                    "true_rel_excess_risk": rel if np.isfinite(rel) else None,
                }
            )

        if status.reason in ("empty_confidence_set", "model_inadequate"):
            stop_reason = status.reason
            break
        if stop_mode == "decision":
            if status.certified:
                stop_reason = "certified"
                break
        elif stop_mode == "param_ident":
            # Conventional statistical noise-identification stopping: require BOTH
            # full parameter identification (|C_t| == 1 and posterior entropy <= tol)
            # AND decision certificate.
            if status.certified and status.confidence_set.size == 1 and float(posterior_entropy(post)) <= param_entropy_tol:
                stop_reason = "certified"
                break
        elif stop_mode == "tv_tol":
            # Conventional predictive-distribution accuracy: max pairwise TV within C_t <= tv_tol
            assert tv_mat is not None
            c_idx = status.confidence_set
            max_tv = float(np.max(tv_mat[np.ix_(c_idx, c_idx)])) if c_idx.size > 1 else 0.0
            if status.certified and max_tv <= tv_tol:
                stop_reason = "certified"
                break
        elif stop_mode == "kl_tol":
            # Conventional predictive log-loss accuracy: max KL(P_theta || P_map) within C_t <= kl_tol
            assert kl_mat is not None
            c_idx = status.confidence_set
            j_map = int(np.argmax(post))
            max_kl = float(np.max(kl_mat[c_idx, j_map])) if c_idx.size > 0 else float("inf")
            if status.certified and max_kl <= kl_tol:
                stop_reason = "certified"
                break
        elif stop_mode == "param_tol":
            # Conventional fixed parameter-estimation tolerance: L_inf diameter of C_t <= param_tol
            if param_vectors is None:
                raise ValueError("param_vectors must be provided when stop_mode='param_tol'")
            c_idx = status.confidence_set
            if c_idx.size <= 1:
                diam = 0.0
            else:
                pv = param_vectors[c_idx]
                diam = float(np.max(pv.max(axis=0) - pv.min(axis=0)))
            if status.certified and diam <= param_tol:
                stop_reason = "certified"
                break
        else:
            raise ValueError(f"Unknown stop_mode: {stop_mode}")

        affordable = [a for a in actions if spent_cost + a.cost <= budget_cost + 1e-12]
        if not affordable:
            stop_reason = "budget_exhausted"
            break

        chosen, meta = select_acquisition(
            policy=policy,
            actions=affordable,
            posterior=post,
            obs_model=obs_model,
            decision_problem=decision_problem,
            step_idx=step_idx,
            rng=rng,
            oracle_horizon=oracle_horizon,
            n_mc_per_model=n_mc_per_model,
        )

        if (
            stop_on_zero_utility
            and policy in ("decision_oriented", "info_gain")
            and meta.get("best_utility_per_cost", 1.0) <= 1e-15
        ):
            stop_reason = "no_informative_action"
            break

        _acquire(chosen)
        step_idx += 1
        if record_steps and step_log:
            step_log[-1]["next_action"] = chosen.name
            step_log[-1]["next_horizon"] = chosen.horizon

    final_post = certifier.posterior()
    r_dep, r_opt, ex, rel = _eval_truth(final_post)

    true_in_cset: bool | None = None
    if true_model_idx is not None:
        true_in_cset = bool(true_model_idx in status.confidence_set)

    cert_valid: bool | None = None
    if status.certified:
        if relative:
            if r_opt <= decision_problem.zero_risk_tol:
                cert_valid = bool(ex <= zero_risk_abs_tol + 1e-12)
            else:
                cert_valid = bool(rel <= tolerance + 1e-12)
        else:
            cert_valid = bool(ex <= tolerance + 1e-12)

    return EpisodeTrajectory(
        policy=policy,
        true_model_name=true_model_name,
        true_model_idx=true_model_idx,
        certified=bool(status.certified),
        stop_reason=stop_reason,
        total_cost=float(spent_cost),
        total_shots=int(total_shots),
        total_rounds=int(total_rounds),
        max_horizon_used=int(max_horizon_used),
        n_steps=int(step_idx),
        final_posterior=final_post,
        final_confidence_set=status.confidence_set,
        final_risk_bound=float(status.risk_bound),
        true_excess_risk=ex,
        true_rel_excess_risk=rel,
        true_bayes_risk=r_opt,
        true_deployed_risk=r_dep,
        certificate_valid_for_truth=cert_valid,
        true_in_confidence_set=true_in_cset,
        compute_time_sec=time.perf_counter() - t0,
        steps=step_log,
    )
