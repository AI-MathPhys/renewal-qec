"""Anytime-valid sequential likelihood-ratio certification for adaptive QEC calibration.

Extends the finite-sample decision certificate of Supplementary Theorem S2 to
adaptive stopping times via the sequential mixture likelihood-ratio e-process:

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

from renewal_qec.decision_risk import CrossDecodingRiskProblem, ExactCosetDecisionProblem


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
