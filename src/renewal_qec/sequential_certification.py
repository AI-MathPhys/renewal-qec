"""Anytime-valid sequential likelihood-ratio certification for adaptive QEC calibration.

Extends the finite-sample decision certificate of Supplementary Theorem S12 to
adaptive stopping times (Supplementary Theorem S13) via the sequential mixture
likelihood-ratio e-process:

    E_t(theta) = [sum_j pi_0(j) L_t(theta_j)] / L_t(theta),

which is a nonnegative martingale with E_theta[E_0(theta)] = 1 under any
F_{t-1}-adapted acquisition policy when theta belongs to the finite candidate
family and the observation likelihood is correctly specified. By Ville's
inequality, the running confidence set

    C_t = { theta : max_{s <= t} E_s(theta) < 1 / alpha }

satisfies P_theta(exists t >= 0 : theta not in C_t) <= alpha.

Also supports an optional Krichevsky-Trofimov (Jeffreys Dirichlet-multinomial)
universal model-adequacy e-process to detect out-of-family model misspecification
and force explicit abstention rather than spurious certification.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any

import numpy as np
from scipy.special import gammaln, logsumexp
from scipy.stats import binomtest

from renewal_qec.decision_risk import (
    CrossDecodingRiskProblem,
    ExactCosetDecisionProblem,
    clopper_pearson_upper,
)


@dataclass
class CertificateStatus:
    """Result of evaluating the sequential decision certificate at step ``t``."""

    certified: bool
    reason: str
    confidence_set: np.ndarray
    risk_bound: float
    worst_abs_risk: float
    worst_rel_risk: float
    max_e_values: np.ndarray
    current_e_values: np.ndarray
    adequacy_passed: bool
    adequacy_e_values: np.ndarray | None = None
    worst_model: int | None = None


def krichevsky_trofimov_log_prob(counts: np.ndarray, alpha_dir: float = 0.5) -> float:
    """Exact log marginal probability of multinomial ``counts`` under symmetric Dirichlet(alpha_dir).

    For ``alpha_dir = 0.5`` (Jeffreys / Krichevsky-Trofimov prior), this defines a valid
    normalized probability distribution over count sequences, so ``P_KT(counts) / P_theta(counts)``
    is a valid e-value against ``theta``.
    """
    c = np.asarray(counts, dtype=np.float64)
    k = float(c.size)
    n = float(c.sum())
    if n <= 0.0:
        return 0.0
    # Multinomial coefficient cancels when comparing sequence probabilities;
    # here we compute the exact sequence log-probability (not count-vector log-prob)
    # so that it matches sum_i log P_theta(z_i) directly!
    return float(
        gammaln(k * alpha_dir)
        - gammaln(n + k * alpha_dir)
        + np.sum(gammaln(c + alpha_dir) - gammaln(alpha_dir))
    )


@dataclass
class SequentialCertifier:
    """Maintains anytime-valid sequential e-values, posterior, and confidence set.

    Parameters:
        prior: Initial prior distribution ``pi_0`` over ``M`` candidate noise laws.
        alpha: Miscoverage level for the finite-family confidence set (default ``0.05``).
        monotone: If ``True`` (default), retain candidates whose running-max e-value has
            never reached ``1/alpha``. If ``False``, use instantaneous ``E_t(theta) < 1/alpha``.
        adequacy_alpha: Optional miscoverage level for Krichevsky-Trofimov universal
            model-adequacy check. Set to ``0.0`` (default) to disable adequacy rejection
            in pure finite-family certification; set e.g. ``0.01`` to guard against
            misspecified noise laws outside the library.
        adequacy_dirichlet: Symmetric Dirichlet concentration for KT universal code.
    """

    prior: np.ndarray
    alpha: float = 0.05
    monotone: bool = True
    adequacy_alpha: float = 0.0
    adequacy_dirichlet: float = 0.5
    log_likelihoods: np.ndarray = field(init=False)
    max_log_e: np.ndarray = field(init=False)
    current_log_e: np.ndarray = field(init=False)
    horizon_counts: dict[str, np.ndarray] = field(init=False, default_factory=dict)
    horizon_log_liks: dict[str, np.ndarray] = field(init=False, default_factory=dict)
    max_adequacy_log_e: np.ndarray = field(init=False)
    steps: int = field(init=False, default=0)

    def __post_init__(self) -> None:
        pi0 = np.asarray(self.prior, dtype=np.float64)
        if pi0.ndim != 1 or pi0.size == 0 or np.any(pi0 <= 0.0):
            raise ValueError("Prior must be a strictly positive 1D vector")
        if not (0.0 < self.alpha < 1.0):
            raise ValueError(f"alpha must lie in (0, 1), got {self.alpha}")
        if not (0.0 <= self.adequacy_alpha < 1.0):
            raise ValueError(f"adequacy_alpha must lie in [0, 1), got {self.adequacy_alpha}")
        self.prior = pi0 / pi0.sum()
        self.log_prior = np.log(self.prior)
        self.n_models = self.prior.size
        self.log_threshold = float(np.log(1.0 / self.alpha))
        self.log_adequacy_threshold = (
            float(np.log(1.0 / self.adequacy_alpha)) if self.adequacy_alpha > 0.0 else float("inf")
        )
        self.reset()

    def reset(self) -> None:
        """Reset all accumulated log-likelihoods and e-processes to t = 0."""
        self.log_likelihoods = np.zeros(self.n_models, dtype=np.float64)
        self.current_log_e = np.zeros(self.n_models, dtype=np.float64)
        self.max_log_e = np.zeros(self.n_models, dtype=np.float64)
        self.horizon_counts = {}
        self.horizon_log_liks = {}
        self.max_adequacy_log_e = np.zeros(self.n_models, dtype=np.float64)
        self.steps = 0

    def update(
        self,
        batch_log_likelihoods: np.ndarray,
        action_key: str | None = None,
        bin_counts: np.ndarray | None = None,
    ) -> None:
        """Incorporate a newly acquired batch's per-model log-likelihoods ``[M]``."""
        dll = np.asarray(batch_log_likelihoods, dtype=np.float64)
        if dll.shape != (self.n_models,):
            raise ValueError(f"Expected shape ({self.n_models},), got {dll.shape}")
        self.log_likelihoods = self.log_likelihoods + dll
        log_mix = float(logsumexp(self.log_prior + self.log_likelihoods))
        # Handle -inf log_likelihoods cleanly (exact zero-likelihood rejection)
        with np.errstate(invalid="ignore"):
            self.current_log_e = np.where(
                np.isfinite(self.log_likelihoods),
                log_mix - self.log_likelihoods,
                np.inf,
            )
        self.max_log_e = np.maximum(self.max_log_e, self.current_log_e)
        self.steps += 1

        if action_key is not None and bin_counts is not None:
            c = np.asarray(bin_counts, dtype=np.float64)
            if action_key not in self.horizon_counts:
                self.horizon_counts[action_key] = c.copy()
                self.horizon_log_liks[action_key] = dll.copy()
            else:
                self.horizon_counts[action_key] = self.horizon_counts[action_key] + c
                self.horizon_log_liks[action_key] = self.horizon_log_liks[action_key] + dll

            if self.adequacy_alpha > 0.0:
                # Joint KT sequence log-prob across independent horizon blocks
                kt_ll = sum(
                    krichevsky_trofimov_log_prob(cnt, alpha_dir=self.adequacy_dirichlet)
                    for cnt in self.horizon_counts.values()
                )
                tot_model_ll = sum(self.horizon_log_liks.values())
                with np.errstate(invalid="ignore"):
                    adeq_log_e = np.where(
                        np.isfinite(tot_model_ll),
                        kt_ll - tot_model_ll,
                        np.inf,
                    )
                self.max_adequacy_log_e = np.maximum(self.max_adequacy_log_e, adeq_log_e)

    def posterior(self) -> np.ndarray:
        """Return exact normalized posterior ``pi_t(m)``."""
        log_post = self.log_prior + self.log_likelihoods
        if not np.any(np.isfinite(log_post)):
            # All candidates have literally zero likelihood; fall back to uniform
            # (note confidence_set() will be empty, so certification is impossible!)
            return np.full(self.n_models, 1.0 / self.n_models, dtype=np.float64)
        log_z = float(logsumexp(log_post))
        p = np.exp(log_post - log_z)
        return p / p.sum()

    def e_values(self) -> np.ndarray:
        """Current (instantaneous) e-values ``E_t(theta)``."""
        with np.errstate(over="ignore"):
            return np.exp(np.minimum(self.current_log_e, 700.0))

    def max_e_values(self) -> np.ndarray:
        """Running-maximum e-values ``max_{s <= t} E_s(theta)``."""
        with np.errstate(over="ignore"):
            return np.exp(np.minimum(self.max_log_e, 700.0))

    def confidence_set(self, include_adequacy: bool = True) -> np.ndarray:
        """Return indices of candidates currently retained in the anytime confidence set ``C_t``."""
        stat = self.max_log_e if self.monotone else self.current_log_e
        keep = stat < self.log_threshold
        if include_adequacy and self.adequacy_alpha > 0.0:
            keep = keep & (self.max_adequacy_log_e < self.log_adequacy_threshold)
        return np.where(keep)[0].astype(int)

    def adequacy_passed(self) -> bool:
        """Return ``True`` unless universal adequacy check has rejected every candidate."""
        if self.adequacy_alpha <= 0.0:
            return True
        return bool(np.any(self.max_adequacy_log_e < self.log_adequacy_threshold))

    def check_certificate(
        self,
        decision_problem: ExactCosetDecisionProblem | CrossDecodingRiskProblem,
        tolerance: float,
        relative: bool = True,
        zero_risk_abs_tol: float = 1e-4,
        override_confidence_set: np.ndarray | list[int] | None = None,
    ) -> CertificateStatus:
        """Evaluate whether the current posterior-optimal recovery is certified at ``tolerance``.

        Strict safety invariants:
        - Empty confidence set -> NEVER certified (``reason = "empty_confidence_set"``).
        - Failed model-adequacy check -> NEVER certified (``reason = "model_inadequate"``).
        - Any candidate in ``C_t`` with ``R_m^* == 0`` must satisfy ``abs_excess <= zero_risk_abs_tol``.
        """
        post = self.posterior()
        adeq_ok = self.adequacy_passed()
        if override_confidence_set is not None:
            c_set = np.asarray(override_confidence_set, dtype=int)
        else:
            c_set = self.confidence_set(include_adequacy=True)

        adeq_vals = None
        if self.adequacy_alpha > 0.0:
            with np.errstate(over="ignore"):
                adeq_vals = np.exp(np.minimum(self.max_adequacy_log_e, 700.0))

        if not adeq_ok:
            return CertificateStatus(
                certified=False,
                reason="model_inadequate",
                confidence_set=c_set,
                risk_bound=float("inf"),
                worst_abs_risk=float("inf"),
                worst_rel_risk=float("inf"),
                max_e_values=self.max_e_values(),
                current_e_values=self.e_values(),
                adequacy_passed=False,
                adequacy_e_values=adeq_vals,
                worst_model=None,
            )

        if c_set.size == 0:
            return CertificateStatus(
                certified=False,
                reason="empty_confidence_set",
                confidence_set=c_set,
                risk_bound=float("inf"),
                worst_abs_risk=float("inf"),
                worst_rel_risk=float("inf"),
                max_e_values=self.max_e_values(),
                current_e_values=self.e_values(),
                adequacy_passed=adeq_ok,
                adequacy_e_values=adeq_vals,
                worst_model=None,
            )

        wc = decision_problem.worst_case_regret(
            post,
            c_set,
            relative=relative,
            zero_risk_abs_tol=zero_risk_abs_tol,
        )
        bound = float(wc["bound"])
        zero_ok = (not wc["has_zero_bayes_risk"]) or (wc["worst_zero_risk_abs"] <= zero_risk_abs_tol)
        ok = bool(wc["valid_set"] and np.isfinite(bound) and (bound <= tolerance) and zero_ok)
        return CertificateStatus(
            certified=ok,
            reason="certified" if ok else "unresolved",
            confidence_set=c_set,
            risk_bound=bound,
            worst_abs_risk=float(wc["worst_abs"]),
            worst_rel_risk=float(wc["worst_rel"]),
            max_e_values=self.max_e_values(),
            current_e_values=self.e_values(),
            adequacy_passed=adeq_ok,
            adequacy_e_values=adeq_vals,
            worst_model=wc["worst_model"],
        )


# =============================================================================
# Low-Dimensional Sequential Model-Adequacy Guard (Experiment 15B)
# =============================================================================


def repetition3_lowdim_feature_matrix(horizon: int) -> tuple[np.ndarray, tuple[str, ...]]:
    """Build bounded ``[0, 1]`` low-dimensional syndrome diagnostic feature matrix ``(4^T, K)``.

    Bit layout matches ``exact_repetition3_syndrome_probs``:
    for round ``r in 0..T-1``, bits ``(2*r)`` and ``(2*r+1)`` hold ``(y_{L,r}, y_{R,r})``
    at bit shifts ``2*(T-1-r)+1`` (left) and ``2*(T-1-r)`` (right).

    Features capture:
      - Left and right marginal defect rates (readout asymmetry & marginal calibration)
      - Simultaneous overlapping-check firing ``y_{L,r} y_{R,r}`` (middle-qubit / correlated fault)
      - Cross-check lag-1 co-firing ``0.5*(y_{L,r} y_{R,r-1} + y_{R,r} y_{L,r-1})``
      - Same-check lagged co-firing at lags ``k = 1 .. min(4, T-1)``
      - Same-check triple-run indicator ``y_r y_{r-1} y_{r-2}`` (separates non-renewal / bursty
        regimes from refractory renewal dynamics)
      - Total active defect count squared normalized ``(sum y / (2T))^2`` (dispersion / mixture
        overdispersion across shots, directly separating mixtures & persistent bursts!)
    """
    n_syn = 1 << (2 * horizon)
    idx = np.arange(n_syn, dtype=np.int32)
    y_l = np.zeros((n_syn, horizon), dtype=np.float64)
    y_r = np.zeros((n_syn, horizon), dtype=np.float64)
    for r in range(horizon):
        shift = 2 * (horizon - 1 - r)
        y_l[:, r] = (idx >> (shift + 1)) & 1
        y_r[:, r] = (idx >> shift) & 1

    feats: list[np.ndarray] = []
    names: list[str] = []

    # Check-change (detector) bits: d_0 = y_0, d_r = y_r XOR y_{r-1}
    d_l = y_l.copy()
    d_r = y_r.copy()
    if horizon >= 2:
        d_l[:, 1:] = np.abs(y_l[:, 1:] - y_l[:, :-1])
        d_r[:, 1:] = np.abs(y_r[:, 1:] - y_r[:, :-1])

    feats.append(d_l.mean(axis=1))
    names.append("det_marg_L")
    feats.append(d_r.mean(axis=1))
    names.append("det_marg_R")
    feats.append((d_l * d_r).mean(axis=1))
    names.append("det_overlap_LR")
    feats.append((y_l * y_r).mean(axis=1))
    names.append("syn_overlap_LR")

    if horizon >= 2:
        cross1 = 0.5 * ((d_l[:, 1:] * d_r[:, :-1]).mean(axis=1) + (d_r[:, 1:] * d_l[:, :-1]).mean(axis=1))
        feats.append(cross1)
        names.append("det_cross_LR_lag1")

    for k in range(1, min(5, horizon)):
        lag_k = 0.5 * ((d_l[:, k:] * d_l[:, :-k]).mean(axis=1) + (d_r[:, k:] * d_r[:, :-k]).mean(axis=1))
        feats.append(lag_k)
        names.append(f"det_same_lag{k}")

    if horizon >= 3:
        trip = 0.5 * (
            (d_l[:, 2:] * d_l[:, 1:-1] * d_l[:, :-2]).mean(axis=1)
            + (d_r[:, 2:] * d_r[:, 1:-1] * d_r[:, :-2]).mean(axis=1)
        )
        feats.append(trip)
        names.append("det_triple_run")

    # Shot-level dispersion: detects overdispersion from mixtures & persistent bursts
    shot_rate = 0.5 * (d_l.mean(axis=1) + d_r.mean(axis=1))
    feats.append(shot_rate * shot_rate)
    names.append("det_shot_rate_sq")

    return np.column_stack(feats), tuple(names)


@dataclass
class LowDimAdequacyGuard:
    """Anytime-valid low-dimensional model-adequacy check using exact Bernstein bounds.

    For each candidate noise law ``m`` and each horizon ``T_a``, precomputes exact null
    expectations ``mu[m, k]`` and exact null variances ``var[m, k]`` of bounded ``[0, 1]``
    diagnostic syndrome statistics. At each sequential check ``t >= 1`` on cumulative
    validation counts (ideally drawn from a validation split disjoint from fitting), spends
    ``alpha_t = alpha_adequacy * 6 / (pi^2 * t^2)`` (Bonferroni across ``K`` features) and
    applies the exact finite-sample two-sided Bernstein inequality for bounded ``[0, 1]``
    random variables:

        |bar_phi_k - mu_{m,k}| <= sqrt(2 * var_{m,k} * log(2/delta) / N) + log(2/delta) / (3 N).

    Guarantees false-rejection probability ``<= alpha_adequacy`` uniformly over all ``t >= 1``
    whenever the true law is ``theta_m``. Passing adequacy is necessary for safety, NOT proof
    that the candidate family is correctly specified.
    """

    obs_probs_by_action: dict[str, np.ndarray]
    horizons_by_action: dict[str, int]
    alpha_adequacy: float = 0.01
    feature_matrices: dict[str, np.ndarray] = field(init=False)
    feature_names: dict[str, tuple[str, ...]] = field(init=False)
    model_means: dict[str, np.ndarray] = field(init=False)
    model_vars: dict[str, np.ndarray] = field(init=False)
    cum_counts: dict[str, np.ndarray] = field(init=False)
    rejected_models: np.ndarray = field(init=False)
    n_checks: int = field(init=False, default=0)

    def __post_init__(self) -> None:
        if not (0.0 < self.alpha_adequacy < 1.0):
            raise ValueError(f"alpha_adequacy must lie in (0, 1), got {self.alpha_adequacy}")
        self.feature_matrices = {}
        self.feature_names = {}
        self.model_means = {}
        self.model_vars = {}
        n_models = None
        for akey, mat in self.obs_probs_by_action.items():
            p = np.asarray(mat, dtype=np.float64)
            n_models = p.shape[0]
            h = int(self.horizons_by_action[akey])
            fmat, fnames = repetition3_lowdim_feature_matrix(h)
            if fmat.shape[0] != p.shape[1]:
                raise ValueError(f"Action {akey}: feature matrix rows {fmat.shape[0]} != alphabet {p.shape[1]}")
            means = p @ fmat  # (M, K)
            means_sq = p @ (fmat * fmat)  # (M, K)
            variances = np.maximum(means_sq - means * means, 0.0)
            self.feature_matrices[akey] = fmat
            self.feature_names[akey] = fnames
            self.model_means[akey] = means
            self.model_vars[akey] = variances
        assert n_models is not None
        self.n_models = n_models
        self.reset()

    def reset(self) -> None:
        self.cum_counts = {}
        self.rejected_models = np.zeros(self.n_models, dtype=bool)
        self.n_checks = 0

    def update_and_check(self, action_key: str, bin_counts: np.ndarray) -> dict[str, Any]:
        """Update cumulative counts for ``action_key`` and run an alpha-spent adequacy check."""
        c = np.asarray(bin_counts, dtype=np.float64)
        if action_key not in self.cum_counts:
            self.cum_counts[action_key] = c.copy()
        else:
            self.cum_counts[action_key] = self.cum_counts[action_key] + c

        self.n_checks += 1
        # Alpha-spending across sequential checks t = 1, 2, ... (sum 6/(pi^2 t^2) = 1)
        alpha_t = self.alpha_adequacy * (6.0 / (np.pi * np.pi * float(self.n_checks * self.n_checks)))
        # Allocate equally across active horizons currently observed
        n_active_h = len(self.cum_counts)
        max_z_ratios = np.zeros(self.n_models, dtype=np.float64)

        for akey, cnt in self.cum_counts.items():
            n_obs = float(cnt.sum())
            if n_obs <= 0.0:
                continue
            fmat = self.feature_matrices[akey]
            k_dim = fmat.shape[1]
            emp_mean = (cnt @ fmat) / n_obs  # (K,)
            delta = alpha_t / float(n_active_h * k_dim)
            log_term = float(np.log(2.0 / max(delta, 1e-300)))
            mu = self.model_means[akey]  # (M, K)
            var = self.model_vars[akey]  # (M, K)
            # Exact two-sided Bernstein radius for bounded [0, 1] variables
            rad = np.sqrt(2.0 * var * log_term / n_obs) + (log_term / (3.0 * n_obs))
            diff = np.abs(emp_mean[None, :] - mu)
            viol = diff > rad
            self.rejected_models |= np.any(viol, axis=1)
            ratios = np.max(diff / np.maximum(rad, 1e-15), axis=1)
            max_z_ratios = np.maximum(max_z_ratios, ratios)

        adequate_indices = np.where(~self.rejected_models)[0].astype(int)
        return {
            "adequacy_passed": bool(adequate_indices.size > 0),
            "adequate_models": adequate_indices,
            "rejected_models": np.where(self.rejected_models)[0].astype(int),
            "max_ratio_to_radius": max_z_ratios,
            "n_checks": self.n_checks,
        }


# =============================================================================
# Model-Free Reference-Decoder Disagreement Safety Guard (Proposition S9)
# =============================================================================


@dataclass
class ReferenceDecoderSafetyGuard:
    """Model-free reference-decoder safety bound (Proposition S9).

    For logical block-error loss and ANY physical noise distribution P,
        R_P(delta_1) - R_P(delta_0) <= P(delta_1(Y) != delta_0(Y)).

    Given an independent unlabeled calibration-validation batch of disagreement bits
    ``dis = (pred_cand != pred_ref)``, computes an exact Clopper-Pearson upper confidence
    bound ``U_dis`` (with optional alpha-spending for repeated sequential checks) and
    approves deployment of ``delta_1`` only when ``U_dis <= eps_safe``.
    """

    eps_safe: float = 0.01
    alpha_safe: float = 0.05
    sequential: bool = False
    n_checks: int = field(init=False, default=0)

    def reset(self) -> None:
        self.n_checks = 0

    def evaluate(
        self,
        disagreement_count: int,
        n_val: int,
        step: int | None = None,
    ) -> dict[str, Any]:
        """Evaluate whether ``U_dis <= eps_safe`` on ``n_val`` independent unlabeled shots."""
        self.n_checks = int(step) if step is not None else (self.n_checks + 1)
        if self.sequential:
            alpha_t = self.alpha_safe * (6.0 / (np.pi * np.pi * float(self.n_checks * self.n_checks)))
        else:
            alpha_t = self.alpha_safe

        p_hat = float(disagreement_count) / float(max(n_val, 1))
        u_dis = clopper_pearson_upper(int(disagreement_count), int(n_val), alpha_t)
        deploy = bool(u_dis <= self.eps_safe)
        return {
            "deploy_candidate": deploy,
            "fallback_to_reference": not deploy,
            "disagreement_count": int(disagreement_count),
            "n_val": int(n_val),
            "p_hat_dis": p_hat,
            "u_dis": u_dis,
            "eps_safe": self.eps_safe,
            "alpha_used": alpha_t,
            "reason": "safe_within_disagreement_bound" if deploy else "disagreement_exceeds_safe_tolerance",
        }


def labeled_calibration_gate(
    err_ref: np.ndarray,
    err_cand: np.ndarray,
    alpha: float = 0.05,
    min_gain: float = 0.0,
) -> dict[str, Any]:
    """Optional separate small-budget labeled calibration gate (never touches held-out test labels!).

    Tests whether candidate decoder ``cand`` significantly outperforms reference ``ref``
    on paired labeled calibration validation shots using an exact one-sided McNemar
    binomial test on discordant outcomes ``(rescued, spoiled)``.
    """
    er = (np.asarray(err_ref) != 0).astype(np.uint8)
    ec = (np.asarray(err_cand) != 0).astype(np.uint8)
    n = len(er)
    rescued = int(np.sum((er == 1) & (ec == 0)))
    spoiled = int(np.sum((er == 0) & (ec == 1)))
    n_disc = rescued + spoiled
    gain = float(er.mean() - ec.mean())
    if n_disc == 0:
        p_val = 1.0
    else:
        p_val = float(binomtest(rescued, n_disc, p=0.5, alternative="greater").pvalue)
    deploy = bool(gain > min_gain and p_val <= alpha)
    return {
        "deploy_candidate": deploy,
        "n_labeled_cal": n,
        "rescued": rescued,
        "spoiled": spoiled,
        "cal_gain_pp": 100.0 * gain,
        "one_sided_mcnemar_p": p_val,
        "alpha": alpha,
    }
