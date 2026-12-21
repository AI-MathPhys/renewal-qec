"""Decision-oriented logical risk, Bayes regret, and worst-case risk bounds.

Implements exact and approximate decision-risk primitives for quantum error
correction calibration:

- Exact logical-coset mode: given exact joint syndrome-and-class masses
  ``W[m, y, ell] = P_{theta_m}(Y = y, L = ell)`` for candidate noise laws
  ``m = 0 .. M-1``, computes:
    - Posterior-optimal recovery rule ``delta_pi(y) = argmax_ell E_pi[W_{theta,ell}(y)]``
    - Exact Bayes-optimal risk ``R_m^* = 1 - sum_y max_ell W_{m,ell}(y)``
    - Exact expected excess logical risk (Bayes regret):
        ``G(pi) = E_{theta~pi}[R_theta(delta_pi) - R_theta^*]
                = sum_y [E_pi max_ell W_{theta,ell}(y) - max_ell E_pi W_{theta,ell}(y)]``
    - Fast disagreement-pruned exact evaluation for binary logical classes (L = 2),
      which is algebraically identical to full-syndrome summation up to floating-point
      precision.
- Cross-decoding risk matrix mode (for scalable approximate decoders such as
  ``FastExchange`` on larger surface codes): given an independently estimated
  matrix ``R[i, j] = P_{theta_i}(delta_j(Y) != L)``, computes the best-in-library
  candidate decoder ``j^*(pi) = argmin_j sum_i pi_i R[i, j]``, expected excess
  risk relative to the best decoder in the tested candidate library, and
  worst-case risk bounds over a confidence set.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

import numpy as np
from scipy.optimize import minimize_scalar
from scipy.stats import beta as beta_dist


def _normalize_posterior(posterior: np.ndarray) -> np.ndarray:
    pi = np.asarray(posterior, dtype=np.float64)
    if pi.ndim == 1:
        total = float(pi.sum())
        if total <= 0.0 or not np.isfinite(total):
            raise ValueError(f"Invalid posterior sum: {total}")
        return np.clip(pi, 0.0, None) / total
    totals = pi.sum(axis=-1, keepdims=True)
    if np.any(totals <= 0.0) or not np.all(np.isfinite(totals)):
        raise ValueError("Invalid batch posterior sums")
    return np.clip(pi, 0.0, None) / totals


@dataclass
class ExactCosetDecisionProblem:
    """Exact logical-coset decision problem over a finite library of M noise laws.

    Attributes:
        weights: Array of shape ``(M, S, L)`` with ``W[m, y, ell] = P_m(Y=y, L=ell)``.
        model_names: Optional sequence of length ``M`` naming each candidate law.
        zero_risk_tol: Threshold below which ``R_m^*`` is treated as zero Bayes risk,
            switching relative-risk bounds to an explicit absolute-risk criterion.
    """

    weights: np.ndarray
    model_names: tuple[str, ...] | None = None
    zero_risk_tol: float = 1e-12
    acq_prune_tol: float = 0.0
    risk_prune_tol: float = 0.0

    def __post_init__(self) -> None:
        w = np.asarray(self.weights, dtype=np.float64)
        if w.ndim != 3:
            raise ValueError(f"Expected 3D weights (M, S, L), got shape {w.shape}")
        if np.any(w < -1e-12):
            raise ValueError(f"Negative joint probabilities detected: min={w.min()}")
        w = np.clip(w, 0.0, None)
        row_sums = w.sum(axis=(1, 2))
        if not np.allclose(row_sums, 1.0, atol=1e-7):
            raise ValueError(f"Model weight sums must equal 1.0, got {row_sums}")
        w = w / row_sums[:, None, None]
        self.weights = w
        self.n_models, self.n_syndromes, self.n_classes = w.shape
        if self.model_names is None:
            self.model_names = tuple(f"model_{i}" for i in range(self.n_models))
        elif len(self.model_names) != self.n_models:
            raise ValueError("model_names length must match n_models")

        # Exact Bayes-optimal accuracy and risk per candidate law
        self.bayes_correct = w.max(axis=2).sum(axis=1)  # shape (M,)
        self.bayes_risk = np.clip(1.0 - self.bayes_correct, 0.0, 1.0)

        # Precompute exact disagreement-only representation for fast G(pi)
        if self.n_classes == 2:
            diff = w[:, :, 0] - w[:, :, 1]  # shape (M, S)
            # Only syndromes where candidates disagree on sign can contribute to G(pi)
            has_pos = np.any(diff > 1e-15, axis=0)
            has_neg = np.any(diff < -1e-15, axis=0)
            disagree = has_pos & has_neg
            if self.risk_prune_tol > 0.0:
                disagree = disagree & (np.max(np.abs(diff), axis=0) > self.risk_prune_tol)
            self._binary_disagree_idx = np.where(disagree)[0]
            self._binary_diff_disagree = np.ascontiguousarray(diff[:, disagree])  # (M, S_d)
            self._binary_tot_disagree = np.ascontiguousarray(
                w[:, disagree, 0] + w[:, disagree, 1]
            )  # (M, S_d)
            self._binary_abs_sum_disagree = np.abs(self._binary_diff_disagree).sum(axis=1)  # (M,)
            if self.acq_prune_tol > 0.0 and self._binary_diff_disagree.shape[1] > 20000:
                keep_acq = np.max(np.abs(self._binary_diff_disagree), axis=0) > self.acq_prune_tol
                self._binary_diff_acq = np.ascontiguousarray(self._binary_diff_disagree[:, keep_acq])
                self._binary_abs_sum_acq = np.abs(self._binary_diff_acq).sum(axis=1)
            else:
                self._binary_diff_acq = self._binary_diff_disagree
                self._binary_abs_sum_acq = self._binary_abs_sum_disagree
        else:
            # Prune syndromes where every candidate agrees on argmax
            argmax_m = np.argmax(w, axis=2)  # (M, S)
            disagree = np.any(argmax_m != argmax_m[0:1, :], axis=0)
            self._disagree_idx = np.where(disagree)[0]
            self._w_disagree = np.ascontiguousarray(w[:, disagree, :])  # (M, S_d, L)
            self._max_disagree_sum = self._w_disagree.max(axis=2).sum(axis=1)  # (M,)

    @classmethod
    def from_binary_cosets(
        cls,
        w0: np.ndarray,
        w1: np.ndarray,
        model_names: tuple[str, ...] | None = None,
        zero_risk_tol: float = 1e-12,
        acq_prune_tol: float = 0.0,
        risk_prune_tol: float = 0.0,
    ) -> ExactCosetDecisionProblem:
        """Construct from binary logical-coset arrays ``w0, w1`` of shape ``(M, S)``."""
        w = np.stack([np.asarray(w0, dtype=np.float64), np.asarray(w1, dtype=np.float64)], axis=-1)
        return cls(
            weights=w,
            model_names=model_names,
            zero_risk_tol=zero_risk_tol,
            acq_prune_tol=acq_prune_tol,
            risk_prune_tol=risk_prune_tol,
        )

    def posterior_optimal_rule(self, posterior: np.ndarray, tie_rtol: float = 1e-13) -> np.ndarray:
        """Return posterior-optimal recovery ``delta_pi(y) = argmax_ell E_pi[W_{theta,ell}(y)]``.

        Returns integer class index array of shape ``(S,)`` (with ``-1`` marking exact ties
        only if ``tie_rtol > 0`` and queried via ``rule_risks``; here returns hard indices
        with deterministic tie-break to lowest class index, matching MAP decoding).
        """
        pi = _normalize_posterior(posterior)
        # w_bar[y, ell] = sum_m pi[m] * W[m, y, ell]
        w_bar = np.tensordot(pi, self.weights, axes=(0, 0))  # (S, L)
        return np.argmax(w_bar, axis=1).astype(np.int32)

    def rule_risks(
        self,
        posterior: np.ndarray,
        tie_rtol: float = 1e-13,
    ) -> np.ndarray:
        """Exact logical error risk ``R_m(delta_pi)`` for every candidate ``m = 0..M-1``.

        Uses symmetric tie-splitting across tied argmax classes (consistent with
        ``renewal_qec.exact_bayes.exact_bayes_risk``) so that exact symmetry ties
        are evaluated without arbitrary tie-breaking bias.
        """
        pi = _normalize_posterior(posterior)
        if self.n_classes == 2:
            # Exact binary formulation: R_m(delta) = R_m^* + excess_m(delta)
            # On non-disagree syndromes, excess_m = 0 identically.
            if self._binary_diff_disagree.shape[1] == 0:
                return self.bayes_risk.copy()
            d_bar = pi @ self._binary_diff_disagree  # (S_d,)
            tot_bar = pi @ self._binary_tot_disagree
            ties = np.abs(d_bar) <= tie_rtol * np.maximum(tot_bar, 1e-300)
            s = np.where(ties, 0.0, np.where(d_bar > 0.0, 1.0, -1.0))
            # Exact identity: excess_m = 0.5 * (sum_y |D_m(y)| - sum_y s_y * D_m(y))
            excess = np.maximum(
                0.5 * (self._binary_abs_sum_disagree - (self._binary_diff_disagree @ s)),
                0.0,
            )
            return np.clip(self.bayes_risk + excess, 0.0, 1.0)

        w_bar = np.tensordot(pi, self.weights, axes=(0, 0))  # (S, L)
        max_bar = w_bar.max(axis=1, keepdims=True)
        tot_bar = w_bar.sum(axis=1, keepdims=True)
        is_max = (max_bar - w_bar) <= tie_rtol * np.maximum(tot_bar, 1e-300)
        choose_prob = is_max / is_max.sum(axis=1, keepdims=True)  # (S, L)
        correct = np.einsum("msl,sl->m", self.weights, choose_prob)
        return np.clip(1.0 - correct, 0.0, 1.0)

    def excess_risks(self, posterior: np.ndarray, tie_rtol: float = 1e-13) -> np.ndarray:
        """Exact excess logical risk ``R_m(delta_pi) - R_m^* >= 0`` for every candidate ``m``."""
        return np.maximum(self.rule_risks(posterior, tie_rtol=tie_rtol) - self.bayes_risk, 0.0)

    def relative_excess_risks(
        self, posterior: np.ndarray, tie_rtol: float = 1e-13
    ) -> tuple[np.ndarray, np.ndarray]:
        """Return ``(rel_excess, abs_excess)`` per candidate model.

        For candidates with ``R_m^* <= zero_risk_tol``, ``rel_excess[m]`` is set to
        ``0.0`` if ``abs_excess[m] <= zero_risk_tol`` else ``np.inf``; callers should
        check the zero-Bayes-risk absolute criterion explicitly.
        """
        abs_ex = self.excess_risks(posterior, tie_rtol=tie_rtol)
        rel_ex = np.empty_like(abs_ex)
        pos = self.bayes_risk > self.zero_risk_tol
        rel_ex[pos] = abs_ex[pos] / self.bayes_risk[pos]
        rel_ex[~pos] = np.where(abs_ex[~pos] <= self.zero_risk_tol, 0.0, np.inf)
        return rel_ex, abs_ex

    def expected_excess_risk(self, posterior: np.ndarray, use_acq_pruned: bool = False) -> float | np.ndarray:
        """Compute ``G(pi) = E_pi[R_theta(delta_pi) - R_theta^*] >= 0``.

        Supports either a single posterior of shape ``(M,)`` (returns ``float``)
        or a batch of posteriors of shape ``(B, M)`` (returns array of shape ``(B,)``).
        """
        pi = _normalize_posterior(posterior)
        single = pi.ndim == 1
        pi2 = pi[None, :] if single else pi  # (B, M)

        if self.n_classes == 2:
            diff_mat = self._binary_diff_acq if use_acq_pruned else self._binary_diff_disagree
            abs_sum = self._binary_abs_sum_acq if use_acq_pruned else self._binary_abs_sum_disagree
            if diff_mat.shape[1] == 0:
                out = np.zeros(pi2.shape[0], dtype=np.float64)
            else:
                # G(pi) = 0.5 * [sum_m pi_m sum_{y in D} |D_m(y)| - sum_{y in D} |sum_m pi_m D_m(y)|]
                exp_abs = pi2 @ abs_sum  # (B,)
                abs_exp = np.abs(pi2 @ diff_mat).sum(axis=1)  # (B,)
                out = np.maximum(0.5 * (exp_abs - abs_exp), 0.0)
        else:
            if self._w_disagree.shape[1] == 0:
                out = np.zeros(pi2.shape[0], dtype=np.float64)
            else:
                exp_max = pi2 @ self._max_disagree_sum  # (B,)
                w_mix = np.tensordot(pi2, self._w_disagree, axes=(1, 0))  # (B, S_d, L)
                max_exp = w_mix.max(axis=2).sum(axis=1)  # (B,)
                out = np.maximum(exp_max - max_exp, 0.0)

        return float(out[0]) if single else out

    def expected_excess_risk_full(self, posterior: np.ndarray) -> float:
        """Unpruned reference computation of ``G(pi)`` over all ``S`` syndromes (for testing)."""
        pi = _normalize_posterior(posterior)
        exp_max = float(pi @ self.bayes_correct)
        w_bar = np.tensordot(pi, self.weights, axes=(0, 0))
        max_exp = float(w_bar.max(axis=1).sum())
        return max(exp_max - max_exp, 0.0)

    def worst_case_regret(
        self,
        posterior: np.ndarray,
        confidence_set: np.ndarray | list[int],
        relative: bool = True,
        zero_risk_abs_tol: float | None = None,
    ) -> dict[str, Any]:
        """Compute worst-case excess logical risk over ``confidence_set``.

        Returns a dictionary containing:
            - ``valid_set``: ``False`` when ``confidence_set`` is empty
            - ``worst_abs``: ``sup_{m in C} (R_m(delta_pi) - R_m^*)``
            - ``worst_rel``: ``sup_{m in C, R_m^* > tol} (R_m(delta_pi) - R_m^*) / R_m^*``
            - ``has_zero_bayes_risk``: whether any ``m in C`` has ``R_m^* <= zero_risk_tol``
            - ``worst_zero_risk_abs``: worst absolute excess risk among zero-Bayes-risk laws in ``C``
            - ``bound``: primary scalar bound (``worst_rel`` if ``relative=True`` else ``worst_abs``)
            - ``worst_model``: index of worst-case candidate in ``C``
        """
        idx = np.asarray(confidence_set, dtype=int)
        if idx.size == 0:
            return {
                "valid_set": False,
                "worst_abs": float("inf"),
                "worst_rel": float("inf"),
                "has_zero_bayes_risk": False,
                "worst_zero_risk_abs": float("inf"),
                "bound": float("inf"),
                "worst_model": None,
            }

        rel_ex, abs_ex = self.relative_excess_risks(posterior)
        abs_sub = abs_ex[idx]
        rel_sub = rel_ex[idx]
        zero_mask = self.bayes_risk[idx] <= self.zero_risk_tol
        has_zero = bool(np.any(zero_mask))
        worst_abs = float(np.max(abs_sub))
        worst_zero_abs = float(np.max(abs_sub[zero_mask])) if has_zero else 0.0

        if np.any(~zero_mask):
            worst_rel_pos = float(np.max(rel_sub[~zero_mask]))
        else:
            worst_rel_pos = 0.0

        if has_zero:
            if zero_risk_abs_tol is not None:
                worst_rel = worst_rel_pos if worst_zero_abs <= zero_risk_abs_tol else float("inf")
            else:
                worst_rel = float(np.max(rel_sub))
        else:
            worst_rel = worst_rel_pos

        if relative:
            bound = worst_rel
            worst_local = int(np.argmax(rel_sub))
        else:
            bound = worst_abs
            worst_local = int(np.argmax(abs_sub))

        return {
            "valid_set": True,
            "worst_abs": worst_abs,
            "worst_rel": worst_rel,
            "has_zero_bayes_risk": has_zero,
            "worst_zero_risk_abs": worst_zero_abs,
            "bound": bound,
            "worst_model": int(idx[worst_local]),
        }


@dataclass
class CrossDecodingRiskProblem:
    """Decision problem defined by a cross-decoding risk matrix ``R[i, j]``.

    ``risk_matrix[i, j] = P_{theta_i}(delta_j(Y) != L)`` where row ``i`` is a candidate
    generating noise law (``M`` laws) and column ``j`` is a candidate decoder (``J`` decoders).

    Note: risk guarantees in this mode are strictly relative to the best decoder in the
    tested candidate library ``R_i^{lib} = min_j R[i, j]``, not necessarily the globally
    Bayes-optimal decoder.
    """

    risk_matrix: np.ndarray
    model_names: tuple[str, ...] | None = None
    decoder_names: tuple[str, ...] | None = None
    zero_risk_tol: float = 1e-12

    def __post_init__(self) -> None:
        r = np.asarray(self.risk_matrix, dtype=np.float64)
        if r.ndim != 2:
            raise ValueError(f"Expected 2D risk matrix (M, J), got shape {r.shape}")
        if np.any(r < -1e-12) or np.any(r > 1.0 + 1e-12):
            raise ValueError("Risk matrix entries must lie in [0, 1]")
        r = np.clip(r, 0.0, 1.0)
        self.risk_matrix = r
        self.n_models, self.n_decoders = r.shape
        if self.model_names is None:
            self.model_names = tuple(f"model_{i}" for i in range(self.n_models))
        if self.decoder_names is None:
            self.decoder_names = tuple(f"decoder_{j}" for j in range(self.n_decoders))
        self.bayes_risk = r.min(axis=1)  # best-in-library risk per generating law
        self.best_in_library_decoder = np.argmin(r, axis=1)

    def select_decoder(self, posterior: np.ndarray) -> int:
        """Return candidate decoder index ``j^* = argmin_j sum_i pi_i R[i, j]``."""
        pi = _normalize_posterior(posterior)
        exp_risks = pi @ self.risk_matrix
        return int(np.argmin(exp_risks))

    def rule_risks(self, posterior: np.ndarray) -> np.ndarray:
        """Risk vector ``R[:, j^*(pi)]`` of the posterior-optimal library decoder."""
        j_star = self.select_decoder(posterior)
        return self.risk_matrix[:, j_star].copy()

    def excess_risks(self, posterior: np.ndarray) -> np.ndarray:
        """Best-in-library excess risk ``R[m, j^*(pi)] - min_j R[m, j] >= 0``."""
        return np.maximum(self.rule_risks(posterior) - self.bayes_risk, 0.0)

    def relative_excess_risks(self, posterior: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        """Return ``(rel_excess, abs_excess)`` relative to best-in-library risk."""
        abs_ex = self.excess_risks(posterior)
        rel_ex = np.empty_like(abs_ex)
        pos = self.bayes_risk > self.zero_risk_tol
        rel_ex[pos] = abs_ex[pos] / self.bayes_risk[pos]
        rel_ex[~pos] = np.where(abs_ex[~pos] <= self.zero_risk_tol, 0.0, np.inf)
        return rel_ex, abs_ex

    def expected_excess_risk(self, posterior: np.ndarray) -> float | np.ndarray:
        """Expected best-in-library excess logical risk ``G_lib(pi) >= 0``."""
        pi = _normalize_posterior(posterior)
        single = pi.ndim == 1
        pi2 = pi[None, :] if single else pi  # (B, M)
        min_exp = (pi2 @ self.risk_matrix).min(axis=1)
        exp_min = pi2 @ self.bayes_risk
        out = np.maximum(min_exp - exp_min, 0.0)
        return float(out[0]) if single else out

    def worst_case_regret(
        self,
        posterior: np.ndarray,
        confidence_set: np.ndarray | list[int],
        relative: bool = True,
        zero_risk_abs_tol: float | None = None,
    ) -> dict[str, Any]:
        """Worst-case best-in-library excess logical risk over ``confidence_set``."""
        idx = np.asarray(confidence_set, dtype=int)
        if idx.size == 0:
            return {
                "valid_set": False,
                "worst_abs": float("inf"),
                "worst_rel": float("inf"),
                "has_zero_bayes_risk": False,
                "worst_zero_risk_abs": float("inf"),
                "bound": float("inf"),
                "worst_model": None,
                "selected_decoder": self.select_decoder(posterior),
            }

        rel_ex, abs_ex = self.relative_excess_risks(posterior)
        abs_sub = abs_ex[idx]
        rel_sub = rel_ex[idx]
        zero_mask = self.bayes_risk[idx] <= self.zero_risk_tol
        has_zero = bool(np.any(zero_mask))
        worst_abs = float(np.max(abs_sub))
        worst_zero_abs = float(np.max(abs_sub[zero_mask])) if has_zero else 0.0

        if np.any(~zero_mask):
            worst_rel_pos = float(np.max(rel_sub[~zero_mask]))
        else:
            worst_rel_pos = 0.0

        if has_zero:
            if zero_risk_abs_tol is not None:
                worst_rel = worst_rel_pos if worst_zero_abs <= zero_risk_abs_tol else float("inf")
            else:
                worst_rel = float(np.max(rel_sub))
        else:
            worst_rel = worst_rel_pos

        if relative:
            bound = worst_rel
            worst_local = int(np.argmax(rel_sub))
        else:
            bound = worst_abs
            worst_local = int(np.argmax(abs_sub))

        return {
            "valid_set": True,
            "worst_abs": worst_abs,
            "worst_rel": worst_rel,
            "has_zero_bayes_risk": has_zero,
            "worst_zero_risk_abs": worst_zero_abs,
            "bound": bound,
            "worst_model": int(idx[worst_local]),
            "selected_decoder": self.select_decoder(posterior),
        }


def clopper_pearson_bounds(k: int, n: int, alpha_two_sided: float) -> tuple[float, float]:
    """Exact two-sided Clopper-Pearson confidence interval ``[L, H]`` for ``Binomial(n, p)``."""
    if n <= 0:
        return 0.0, 1.0
    a2 = 0.5 * alpha_two_sided
    lo = 0.0 if k <= 0 else float(beta_dist.ppf(a2, k, n - k + 1))
    hi = 1.0 if k >= n else float(beta_dist.ppf(1.0 - a2, k + 1, n - k))
    return lo, hi


def clopper_pearson_upper(k: int, n: int, alpha_one_sided: float) -> float:
    """Exact one-sided Clopper-Pearson upper confidence bound at miscoverage ``alpha_one_sided``."""
    if n <= 0 or k >= n:
        return 1.0
    return float(beta_dist.ppf(1.0 - alpha_one_sided, k + 1, n - k))


def clopper_pearson_lower(k: int, n: int, alpha_one_sided: float) -> float:
    """Exact one-sided Clopper-Pearson lower confidence bound at miscoverage ``alpha_one_sided``."""
    if n <= 0 or k <= 0:
        return 0.0
    return float(beta_dist.ppf(alpha_one_sided, k, n - k + 1))


@dataclass
class UncertainCrossDecodingRiskProblem(CrossDecodingRiskProblem):
    """Cross-decoding risk problem incorporating finite-sample risk-estimation uncertainty.

    Constructed from an independent risk-estimation split of ``n_shots`` paired simulated
    shots per generating law ``i`` (evaluated identically across all candidate decoders ``j``).

    Provides two simultaneous ``(1 - alpha_risk)`` non-asymptotic bounds:
      1. ``marginal``: simultaneous Clopper-Pearson intervals ``L[i, j] <= R[i, j] <= H[i, j]``.
      2. ``paired``: sharper simultaneous paired-difference upper bounds
         ``U_pair[i, j, k] >= R[i, j] - R[i, k]`` computed from discordant shot counts
         ``(n_10, n_01)`` on identical shots, combined with simultaneous lower bounds
         ``L[i, k] <= R[i, k]``.

    Also supports the combined absolute+relative criterion
        ``R[i, j] - min_k R[i, k] <= eps_abs + eps_rel * min_k R[i, k]``,
    which removes zero-risk ambiguity cleanly.
    """

    n_shots: int = 0
    error_counts: np.ndarray | None = None
    discordant_10: np.ndarray | None = None  # shape (M, J, J): j wrong & k right
    discordant_01: np.ndarray | None = None  # shape (M, J, J): j right & k wrong
    alpha_risk: float = 0.025
    bound_mode: str = "paired"  # "paired" | "marginal" | "plugin"

    def __post_init__(self) -> None:
        super().__post_init__()
        if not (0.0 < self.alpha_risk < 1.0):
            raise ValueError(f"alpha_risk must lie in (0, 1), got {self.alpha_risk}")
        if self.n_shots <= 0:
            raise ValueError("n_shots must be positive for UncertainCrossDecodingRiskProblem")
        m, j = self.n_models, self.n_decoders
        if self.error_counts is None:
            self.error_counts = np.rint(self.risk_matrix * self.n_shots).astype(int)
        else:
            self.error_counts = np.asarray(self.error_counts, dtype=int)

        # 1. Marginal simultaneous bounds [L_marg, H_marg] at total level alpha_risk
        alpha_cell_marg = self.alpha_risk / float(m * j)
        self.L_marg = np.zeros((m, j), dtype=np.float64)
        self.H_marg = np.ones((m, j), dtype=np.float64)
        for ii in range(m):
            for jj in range(j):
                lo, hi = clopper_pearson_bounds(int(self.error_counts[ii, jj]), self.n_shots, alpha_cell_marg)
                self.L_marg[ii, jj] = lo
                self.H_marg[ii, jj] = hi
        self.min_L_marg = self.L_marg.min(axis=1)

        # 2. Paired simultaneous bounds: allocate alpha_risk/2 to lower bounds L_pair[i,k]
        #    and alpha_risk/2 to all M*J*(J-1) paired differences U_pair[i,j,k] >= R[i,j] - R[i,k].
        alpha_lo_pair = (0.5 * self.alpha_risk) / float(m * j)
        self.L_pair = np.zeros((m, j), dtype=np.float64)
        for ii in range(m):
            for jj in range(j):
                self.L_pair[ii, jj] = clopper_pearson_lower(int(self.error_counts[ii, jj]), self.n_shots, alpha_lo_pair)
        self.min_L_pair = self.L_pair.min(axis=1)

        self.U_diff_pair = np.zeros((m, j, j), dtype=np.float64)
        if self.discordant_10 is not None and self.discordant_01 is not None and j > 1:
            d10 = np.asarray(self.discordant_10, dtype=int)
            d01 = np.asarray(self.discordant_01, dtype=int)
            self.discordant_10 = d10
            self.discordant_01 = d01
            # For each ordered pair (j != k), bound p_+ - p_- <= U_CP(n_10; delta/2) - L_CP(n_01; delta/2)
            # where delta = (alpha_risk / 2) / (M * J * (J - 1)).
            delta_pair = (0.5 * self.alpha_risk) / float(m * j * (j - 1))
            for ii in range(m):
                for jj in range(j):
                    for kk in range(j):
                        if jj == kk:
                            self.U_diff_pair[ii, jj, kk] = 0.0
                        else:
                            u_pos = clopper_pearson_upper(int(d10[ii, jj, kk]), self.n_shots, 0.5 * delta_pair)
                            l_neg = clopper_pearson_lower(int(d01[ii, jj, kk]), self.n_shots, 0.5 * delta_pair)
                            self.U_diff_pair[ii, jj, kk] = max(0.0, u_pos - l_neg)
        else:
            # Fallback if paired counts were not provided: H_marg[i,j] - L_marg[i,k]
            for ii in range(m):
                for jj in range(j):
                    for kk in range(j):
                        self.U_diff_pair[ii, jj, kk] = 0.0 if jj == kk else max(0.0, self.H_marg[ii, jj] - self.L_marg[ii, kk])

    @classmethod
    def from_error_outcomes(
        cls,
        error_outcomes: np.ndarray,
        model_names: tuple[str, ...] | None = None,
        decoder_names: tuple[str, ...] | None = None,
        alpha_risk: float = 0.025,
        bound_mode: str = "paired",
    ) -> "UncertainCrossDecodingRiskProblem":
        """Build directly from boolean/uint8 shot error tensor ``(M, J, N_shots)``."""
        e = (np.asarray(error_outcomes) != 0).astype(np.uint8)
        if e.ndim != 3:
            raise ValueError(f"Expected 3D tensor (M, J, N_shots), got shape {e.shape}")
        m, j, n = e.shape
        counts = e.sum(axis=2, dtype=int)
        rmat = counts.astype(np.float64) / float(n)
        d10 = np.zeros((m, j, j), dtype=int)
        d01 = np.zeros((m, j, j), dtype=int)
        for ii in range(m):
            ei = e[ii]  # (J, N)
            for jj in range(j):
                for kk in range(j):
                    if jj != kk:
                        d10[ii, jj, kk] = int(np.sum((ei[jj] == 1) & (ei[kk] == 0)))
                        d01[ii, jj, kk] = int(np.sum((ei[jj] == 0) & (ei[kk] == 1)))
        return cls(
            risk_matrix=rmat,
            model_names=model_names,
            decoder_names=decoder_names,
            n_shots=n,
            error_counts=counts,
            discordant_10=d10,
            discordant_01=d01,
            alpha_risk=alpha_risk,
            bound_mode=bound_mode,
        )

    def worst_case_regret_uncertain(
        self,
        posterior: np.ndarray,
        confidence_set: np.ndarray | list[int],
        eps_rel: float = 0.10,
        eps_abs: float = 0.0,
        mode: str | None = None,
    ) -> dict[str, Any]:
        """Evaluate uncertainty-aware worst-case excess risk over ``confidence_set``.

        Checks both the pure relative bound ``U_rel`` and the combined criterion
            ``U_abs_i <= eps_abs + eps_rel * L_star_i`` for all ``i in C_t``.
        """
        idx = np.asarray(confidence_set, dtype=int)
        j_sel = self.select_decoder(posterior)
        use_mode = self.bound_mode if mode is None else mode
        if idx.size == 0:
            return {
                "valid_set": False,
                "mode": use_mode,
                "selected_decoder": j_sel,
                "worst_abs": float("inf"),
                "worst_rel": float("inf"),
                "combined_certified": False,
                "combined_max_violation": float("inf"),
                "worst_model": None,
            }

        if use_mode == "plugin":
            wc = super().worst_case_regret(posterior, idx, relative=True)
            abs_sub = self.excess_risks(posterior)[idx]
            l_star = self.bayes_risk[idx]
            viol = abs_sub - (eps_abs + eps_rel * l_star)
            return {
                "valid_set": True,
                "mode": "plugin",
                "selected_decoder": j_sel,
                "worst_abs": float(wc["worst_abs"]),
                "worst_rel": float(wc["worst_rel"]),
                "combined_certified": bool(np.all(viol <= 1e-15)),
                "combined_max_violation": float(np.max(viol)),
                "worst_model": wc["worst_model"],
            }

        if use_mode == "marginal":
            l_star = self.min_L_marg[idx]
            abs_ub = np.maximum(self.H_marg[idx, j_sel] - l_star, 0.0)
        elif use_mode == "paired":
            l_star = self.min_L_pair[idx]
            # R[i, j_sel] - min_k R[i, k] = max_k (R[i, j_sel] - R[i, k]) <= max_k U_diff_pair[i, j_sel, k]
            abs_ub = np.max(self.U_diff_pair[idx, j_sel, :], axis=1)
        else:
            raise ValueError(f"Unknown bound_mode: {use_mode}")

        rel_ub = np.where(l_star > self.zero_risk_tol, abs_ub / np.maximum(l_star, 1e-30), np.where(abs_ub <= self.zero_risk_tol, 0.0, np.inf))
        viol = abs_ub - (eps_abs + eps_rel * l_star)
        worst_local = int(np.argmax(viol))
        return {
            "valid_set": True,
            "mode": use_mode,
            "selected_decoder": j_sel,
            "worst_abs": float(np.max(abs_ub)),
            "worst_rel": float(np.max(rel_ub)),
            "min_oracle_lb": float(np.min(l_star)),
            "combined_certified": bool(np.all(viol <= 1e-15)),
            "combined_max_violation": float(np.max(viol)),
            "worst_model": int(idx[worst_local]),
        }

    def worst_case_regret(
        self,
        posterior: np.ndarray,
        confidence_set: np.ndarray | list[int],
        relative: bool = True,
        zero_risk_abs_tol: float | None = None,
    ) -> dict[str, Any]:
        """Drop-in override for ``SequentialCertifier`` respecting ``self.bound_mode``."""
        if self.bound_mode == "plugin":
            return super().worst_case_regret(posterior, confidence_set, relative=relative, zero_risk_abs_tol=zero_risk_abs_tol)
        u = self.worst_case_regret_uncertain(posterior, confidence_set, mode=self.bound_mode)
        if not u["valid_set"]:
            return {
                "valid_set": False,
                "worst_abs": float("inf"),
                "worst_rel": float("inf"),
                "has_zero_bayes_risk": False,
                "worst_zero_risk_abs": float("inf"),
                "bound": float("inf"),
                "worst_model": None,
                "selected_decoder": u["selected_decoder"],
            }
        has_zero = bool(u["min_oracle_lb"] <= self.zero_risk_tol)
        bound = float(u["worst_rel"]) if relative else float(u["worst_abs"])
        return {
            "valid_set": True,
            "worst_abs": float(u["worst_abs"]),
            "worst_rel": float(u["worst_rel"]),
            "has_zero_bayes_risk": has_zero,
            "worst_zero_risk_abs": float(u["worst_abs"]) if has_zero else 0.0,
            "bound": bound,
            "worst_model": u["worst_model"],
            "selected_decoder": u["selected_decoder"],
        }


# =============================================================================
# Information-Theoretic Calibration Cost Lower Bound (Theorem S11)
# =============================================================================


def binary_kl(p: float, q: float) -> float:
    """Exact binary KL divergence ``kl(p, q) = p log(p/q) + (1-p) log((1-p)/(1-q))``."""
    p = float(np.clip(p, 0.0, 1.0))
    q = float(np.clip(q, 0.0, 1.0))
    if p == q:
        return 0.0
    if (p > 0.0 and q == 0.0) or (p < 1.0 and q == 1.0):
        return float("inf")
    t1 = 0.0 if p == 0.0 else p * float(np.log(p / q))
    t2 = 0.0 if p == 1.0 else (1.0 - p) * float(np.log((1.0 - p) / (1.0 - q)))
    return max(0.0, t1 + t2)


def kl_divergence(p: np.ndarray, q: np.ndarray) -> float:
    """Exact discrete KL divergence ``D_KL(P || Q)`` in nats."""
    pa = np.asarray(p, dtype=np.float64)
    qa = np.asarray(q, dtype=np.float64)
    pa = pa / pa.sum()
    qa = qa / qa.sum()
    pos = pa > 0.0
    if np.any(qa[pos] <= 0.0):
        return float("inf")
    return float(max(0.0, np.sum(pa[pos] * np.log(pa[pos] / qa[pos]))))


def pairwise_minimax_excess_risk(
    decision_problem: ExactCosetDecisionProblem | CrossDecodingRiskProblem,
    idx_a: int,
    idx_b: int,
    relative: bool = True,
) -> float:
    """Exact minimax (relative or absolute) excess risk between two models over all randomized rules.

    By von Neumann's minimax theorem, for two models ``A, B`` with weights
    ``w_A = 1 / R_A^*`` (relative) or ``1`` (absolute), the minimax excess risk equals
    ``max_{lam in [0, 1]} G_weighted(lam * e_A + (1 - lam) * e_B)``.
    If this value exceeds ``tolerance``, the sets of ``tolerance``-acceptable recovery rules
    under ``A`` and ``B`` are strictly disjoint (even allowing randomized decoders!).
    """
    if isinstance(decision_problem, ExactCosetDecisionProblem):
        wa = decision_problem.weights[idx_a]  # (S, L)
        wb = decision_problem.weights[idx_b]  # (S, L)
        sa = (1.0 / decision_problem.bayes_risk[idx_a]) if (relative and decision_problem.bayes_risk[idx_a] > 1e-15) else 1.0
        sb = (1.0 / decision_problem.bayes_risk[idx_b]) if (relative and decision_problem.bayes_risk[idx_b] > 1e-15) else 1.0
        max_a = wa.max(axis=1)
        max_b = wb.max(axis=1)

        def _dual(lam: float) -> float:
            mix = lam * sa * wa + (1.0 - lam) * sb * wb
            return float(np.sum(lam * sa * max_a + (1.0 - lam) * sb * max_b - mix.max(axis=1)))

        res = minimize_scalar(lambda x: -_dual(x), bounds=(0.0, 1.0), method="bounded", options={"xatol": 1e-12})
        return float(max(0.0, -res.fun))

    # CrossDecodingRiskProblem: exact minimax over randomized library decoders
    ra = decision_problem.risk_matrix[idx_a] - decision_problem.bayes_risk[idx_a]
    rb = decision_problem.risk_matrix[idx_b] - decision_problem.bayes_risk[idx_b]
    if relative:
        ra = ra / max(float(decision_problem.bayes_risk[idx_a]), 1e-15)
        rb = rb / max(float(decision_problem.bayes_risk[idx_b]), 1e-15)

    def _dual_lib(lam: float) -> float:
        return float(np.min(lam * ra + (1.0 - lam) * rb))

    res = minimize_scalar(lambda x: -_dual_lib(x), bounds=(0.0, 1.0), method="bounded", options={"xatol": 1e-12})
    return float(max(0.0, -res.fun))


def calibration_cost_lower_bound(
    obs_probs_by_action: dict[str, np.ndarray],
    action_costs: dict[str, float],
    action_batch_sizes: dict[str, int],
    idx_a: int,
    idx_b: int,
    alpha: float = 0.05,
    beta: float = 0.0,
) -> dict[str, Any]:
    """Sequential KL change-of-measure lower bound on expected calibration cost (Theorem S11).

    For two laws ``A, B`` with disjoint ``tolerance``-acceptable recovery sets, any
    ``(alpha, beta)``-sound adaptive calibration rule satisfies:
        ``E_A[C] >= kl(1 - alpha - beta, alpha) / max_a [I_a(A, B) / c(a)]``,
    where ``I_a(A, B) = N_a * D_KL(P_A^{(T_a)} || P_B^{(T_a)})`` and ``c(a) = N_a * (T_a + c_0)``.
    Note ``N_a`` cancels in the information rate ``I_a / c(a) = D_KL(P_A^{(T_a)} || P_B^{(T_a)}) / (T_a + c_0)``.
    """
    p_succ = 1.0 - alpha - beta
    if p_succ <= alpha:
        kl_num = 0.0
    else:
        kl_num = binary_kl(p_succ, alpha)

    per_action: dict[str, dict[str, float]] = {}
    best_rate = 0.0
    best_action = None
    for akey, mat in obs_probs_by_action.items():
        d_kl_1shot = kl_divergence(mat[idx_a], mat[idx_b])
        n_a = float(action_batch_sizes[akey])
        c_a = float(action_costs[akey])
        info_batch = n_a * d_kl_1shot
        rate = info_batch / c_a if c_a > 0.0 else 0.0
        per_action[akey] = {
            "kl_1shot_nats": d_kl_1shot,
            "kl_batch_nats": info_batch,
            "cost": c_a,
            "info_per_cost_nats_per_round": rate,
        }
        if rate > best_rate:
            best_rate = rate
            best_action = akey

    if best_rate <= 0.0:
        lb = float("inf") if kl_num > 0.0 else 0.0
    elif not np.isfinite(best_rate):
        lb = 0.0
    else:
        lb = float(kl_num / best_rate)

    return {
        "alpha": alpha,
        "beta": beta,
        "kl_numerator": kl_num,
        "max_info_per_cost": best_rate,
        "best_action": best_action,
        "expected_cost_lower_bound": lb,
        "per_action": per_action,
    }
