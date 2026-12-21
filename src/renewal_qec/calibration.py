"""Syndrome-only calibration of renewal and HMM temporal fault models.

Implements:
- ``ParityFeatures``: Space-time syndrome parity statistics (boundary defect rates,
  adjacent lag autocovariances, run-length histograms, and horizontal pair co-activation)
  computed strictly from observed detector syndromes without access to true fault words.
- ``fit_background``: Syndrome-only estimation of background gate/measurement error rate
  and shared horizontal pair fraction.
- ``fit_specialist``: Syndrome-only fitting of Renewal and 4-state HMM temporal source
  parameters by matching simulated calibration syndromes to observed syndrome features.
"""

from __future__ import annotations

from dataclasses import dataclass
import json
from pathlib import Path
from typing import Any

import numpy as np
from scipy.optimize import minimize

from renewal_qec.circuit import CircuitModel, P_GATE, row_pairs, sample_circuit
from renewal_qec.models import (
    BlockHMM,
    EdgeHMM,
    burst_hazards,
    local_from_record,
    partition_probabilities,
    rate,
)


class ParityFeatures:
    """Extract temporal and spatial syndrome moment statistics from detector records."""

    def __init__(self, cm: CircuitModel) -> None:
        self.cm = cm
        t_rounds = cm.rounds
        n_data = cm.n_data
        round_dets: list[set[int]] = [set() for _ in range(t_rounds)]
        qubit_round_dets: list[list[tuple[int, ...]]] = [
            [() for _ in range(n_data)] for _ in range(t_rounds)
        ]
        for r in range(t_rounds):
            for i in range(n_data):
                d, _ = cm.data_mechs[r][i]
                qubit_round_dets[r][i] = tuple(d)
                round_dets[r].update(d)
        only_r: list[list[int]] = []
        for r in range(t_rounds):
            prev = round_dets[r - 1] if r > 0 else set()
            only_r.append(sorted(round_dets[r] - prev))
        self.round_dets = only_r
        self.qubit_round_dets = qubit_round_dets
        self.pairs = row_pairs(cm)

    def summarize(self, det: np.ndarray) -> dict[str, Any]:
        """Compute empirical syndrome summary moments from detector array ``det``."""
        t_rounds = self.cm.rounds
        n_data = self.cm.n_data
        act = np.zeros((det.shape[0], t_rounds, n_data), dtype=float)
        for r in range(t_rounds):
            for i in range(n_data):
                ds = self.qubit_round_dets[r][i]
                if ds:
                    act[:, r, i] = det[:, ds].mean(axis=1)
        mean_act = float(act.mean())
        centered = act - act.mean(axis=(0, 2), keepdims=True)
        max_lag = min(6, t_rounds - 1)
        ac = np.zeros(max_lag, dtype=float)
        for lag in range(1, max_lag + 1):
            ac[lag - 1] = float(
                np.mean(centered[:, :-lag, :] * centered[:, lag:, :])
            )

        pair_Excess = 0.0
        if self.pairs:
            vals = []
            for a, b in self.pairs:
                da = act[:, :, a]
                db = act[:, :, b]
                vals.append(float(np.mean(da * db) - np.mean(da) * np.mean(db)))
            pair_Excess = float(np.mean(vals))

        thr = act > 0.49
        runs = np.zeros(max_lag, dtype=float)
        for lag in range(1, max_lag + 1):
            if lag == 1:
                m = thr[:, :-1, :] & thr[:, 1:, :]
            else:
                mid = ~np.any(thr[:, 1 : 1 + (lag - 1), :], axis=1)
                m = thr[:, 0, :] & mid & thr[:, lag, :]
            runs[lag - 1] = float(np.mean(m))

        boundary = float(np.mean(act[:, [0, -1], :]))
        bulk = (
            float(np.mean(act[:, 1:-1, :]))
            if t_rounds > 2
            else boundary
        )
        return {
            "mean": mean_act,
            "ac": ac,
            "pair_excess": pair_Excess,
            "runs": runs,
            "boundary_ratio": boundary / max(bulk, 1e-6),
        }


def score(a: dict[str, Any], b: dict[str, Any]) -> float:
    """Weighted distance between two ``ParityFeatures`` summaries."""
    return float(
        35.0 * (a["mean"] - b["mean"]) ** 2
        + 120.0 * np.sum((a["ac"] - b["ac"]) ** 2)
        + 90.0 * (a["pair_excess"] - b["pair_excess"]) ** 2
        + 40.0 * np.sum((a["runs"] - b["runs"]) ** 2)
        + 2.0 * (a["boundary_ratio"] - b["boundary_ratio"]) ** 2
    )


def fit_background(
    det: np.ndarray, d_cal: int = 5, rounds: int = 7, seed: int = 0
) -> tuple[float, float, CircuitModel, ParityFeatures, dict[str, Any]]:
    """Estimate background gate error and shared pair fraction from syndromes alone."""
    cm0 = CircuitModel(d_cal, rounds, 0.03, P_GATE, basis="Z")
    pf0 = ParityFeatures(cm0)
    target = pf0.summarize(det)
    best: tuple[float, float, float, CircuitModel, ParityFeatures] | None = None
    for g in (0.0018, 0.003, 0.0045):
        cm = (
            cm0
            if abs(g - P_GATE) < 1e-9
            else CircuitModel(d_cal, rounds, 0.03, g, basis="Z")
        )
        pf = ParityFeatures(cm)
        t = pf.summarize(det)
        for sf in (0.0, 0.25, 0.55):
            spec = ModelSpec(
                "renewal",
                "init",
                rate=0.03,
                hazards=np.full(rounds + 4, 0.03),
            )
            sim, _, _ = sample_circuit(
                cm, 320, spec, seed=seed + int(1000 * g + 100 * sf), shared_pair_fraction=sf
            )
            val = score(t, pf.summarize(sim))
            if best is None or val < best[0]:
                best = (val, g, sf, cm, pf)
    assert best is not None
    _, g_hat, sf_hat, cm, pf = best
    return g_hat, sf_hat, cm, pf, pf.summarize(det)


def _hmm_from_params(theta: np.ndarray) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Map unconstrained 10-parameter vector to a 4-state reversible-plus-persistent HMM."""
    logits = theta[:6].reshape(3, 2)
    trans = np.eye(4, dtype=float) * 0.65
    for i in range(3):
        p_up = 0.25 / (1.0 + np.exp(-logits[i, 0]))
        p_dn = 0.25 / (1.0 + np.exp(-logits[i, 1]))
        trans[i, i + 1] = p_up
        trans[i + 1, i] = p_dn
    trans = np.clip(trans, 1e-4, None)
    trans /= trans.sum(axis=1, keepdims=True)
    evals, evecs = np.linalg.eig(trans.T)
    idx = int(np.argmin(np.abs(evals - 1.0)))
    stat = np.abs(np.real(evecs[:, idx]))
    stat /= stat.sum()
    emit = 1.0 / (1.0 + np.exp(-theta[6:10]))
    emit = np.clip(emit, 1e-4, 0.45)
    return trans, emit, stat


def fit_specialist(
    det: np.ndarray,
    family: str,
    d_cal: int = 5,
    rounds: int = 7,
    seed: int = 0,
) -> dict[str, Any]:
    """Fit a Renewal or 4-state HMM candidate from calibration detector syndromes."""
    g_hat, sf_hat, cm, pf, target = fit_background(
        det, d_cal=d_cal, rounds=rounds, seed=seed
    )
    L = rounds + 4

    if family == "renewal":
        def obj_ren(x: np.ndarray) -> float:
            p = float(np.clip(x[0], 0.008, 0.08))
            h1 = float(np.clip(x[1], 0.002, 0.18))
            h2 = float(np.clip(x[2], 0.005, 0.22))
            ht = float(np.clip(x[3], 0.008, 0.12))
            sf = float(np.clip(x[4], 0.0, 0.75))
            h = np.full(L, ht, dtype=float)
            h[0] = h1
            h[1] = h2
            if L > 2:
                h[2] = 0.5 * (h2 + ht)
            spec = ModelSpec("renewal", "fit_ren", rate=p, hazards=h)
            sim, _, _ = sample_circuit(
                cm, 360, spec, seed=seed + 17, shared_pair_fraction=sf
            )
            return score(target, pf.summarize(sim))

        x0 = np.array([0.03, 0.015, 0.055, 0.03, sf_hat], dtype=float)
        res = minimize(
            obj_ren,
            x0,
            method="Powell",
            options={"maxiter": 18, "ftol": 1e-3},
        )
        x = res.x
        p = float(np.clip(x[0], 0.008, 0.08))
        h = np.full(L, float(np.clip(x[3], 0.008, 0.12)), dtype=float)
        h[0] = float(np.clip(x[1], 0.002, 0.18))
        h[1] = float(np.clip(x[2], 0.005, 0.22))
        if L > 2:
            h[2] = 0.5 * (h[1] + h[3])
        sf = float(np.clip(x[4], 0.0, 0.75))
        return {
            "family": "renewal",
            "rate": p,
            "hazards": h.tolist(),
            "shared_fraction": sf,
            "gate_error": g_hat,
            "loss": float(res.fun),
        }

    if family == "hmm":
        def obj_hmm(x: np.ndarray) -> float:
            trans, emit, stat = _hmm_from_params(x[:10])
            sf = float(np.clip(x[10], 0.0, 0.75))
            spec = ModelSpec("hmm", "fit_hmm", trans=trans, emit=emit, stat=stat)
            sim, _, _ = sample_circuit(
                cm, 360, spec, seed=seed + 31, shared_pair_fraction=sf
            )
            return score(target, pf.summarize(sim))

        x0 = np.array(
            [0.0, 0.0, 0.0, 0.0, 0.0, 0.0, -4.2, -3.5, -2.8, -2.2, sf_hat],
            dtype=float,
        )
        res = minimize(
            obj_hmm,
            x0,
            method="Powell",
            options={"maxiter": 18, "ftol": 1e-3},
        )
        trans, emit, stat = _hmm_from_params(res.x[:10])
        sf = float(np.clip(res.x[10], 0.0, 0.75))
        return {
            "family": "hmm",
            "trans": trans.tolist(),
            "emit": emit.tolist(),
            "stat": stat.tolist(),
            "rate": float(stat @ emit),
            "shared_fraction": sf,
            "gate_error": g_hat,
            "loss": float(res.fun),
        }

    raise ValueError(f"Unknown family: {family}")


def build_temporal_source(fit: dict[str, Any], rounds: int) -> Any:
    """Reconstruct an ``EdgeHMM`` (for renewal) or ``BlockHMM`` (for HMM) from serialized fit dict."""
    fam = fit["family"]
    if fam == "renewal":
        p = float(fit["rate"])
        h = np.asarray(fit["hazards"], dtype=float)
        if len(h) < rounds:
            h = np.pad(h, (0, rounds - len(h)), mode="edge")
        q, g, t0 = partition_probabilities(h, p)
        return EdgeHMM.from_renewal(rounds, p, h, q, g, t0)
    if fam == "hmm":
        trans = np.asarray(fit["trans"], dtype=float)
        emit = np.asarray(fit["emit"], dtype=float)
        stat = np.asarray(fit["stat"], dtype=float)
        return BlockHMM(trans, emit, stat)
    raise ValueError(f"Unknown family: {fam}")


# =============================================================================
# 64-Bin Three-Round Noisy Syndrome Likelihood, Fisher Information & MLE
# =============================================================================

_LATENT_GRID = np.arange(512, dtype=np.int32)
_LATENT_I1 = (_LATENT_GRID >> 6) & 7
_LATENT_I2 = (_LATENT_GRID >> 3) & 7
_LATENT_I3 = _LATENT_GRID & 7
_F1 = (_LATENT_I1 >> 2) & 1
_F2 = _F1 ^ ((_LATENT_I1 >> 1) & 1)
_F3 = _F2 ^ (_LATENT_I1 & 1)
_G1 = (_LATENT_I2 >> 2) & 1
_G2 = _G1 ^ ((_LATENT_I2 >> 1) & 1)
_G3 = _G2 ^ (_LATENT_I2 & 1)
_H1 = (_LATENT_I3 >> 2) & 1
_H2 = _H1 ^ ((_LATENT_I3 >> 1) & 1)
_H3 = _H2 ^ (_LATENT_I3 & 1)
_IDEAL_IDX = (
    ((_F1 ^ _G1) << 5)
    | ((_G1 ^ _H1) << 4)
    | ((_F2 ^ _G2) << 3)
    | ((_G2 ^ _H2) << 2)
    | ((_F3 ^ _G3) << 1)
    | (_G3 ^ _H3)
)
_ZERO_TERM = ((_F3 ^ _G3) == 0) & ((_G3 ^ _H3) == 0)
_ZERO_SIGN = np.where(_F3[_ZERO_TERM] == 0, 1.0, -1.0)
_ZERO_LF = (_F1[_ZERO_TERM] ^ _G1[_ZERO_TERM]) + (_F2[_ZERO_TERM] ^ _G2[_ZERO_TERM])
_ZERO_RF = (_G1[_ZERO_TERM] ^ _H1[_ZERO_TERM]) + (_G2[_ZERO_TERM] ^ _H2[_ZERO_TERM])
_OBS_GRID = np.arange(64)[:, None]
_ID_GRID = np.arange(64)[None, :]
_SAME_TERM = (_OBS_GRID & 3) == (_ID_GRID & 3)
_FLIP_BITS = _OBS_GRID ^ _ID_GRID
_LF_MAT = ((_FLIP_BITS >> 5) & 1) + ((_FLIP_BITS >> 3) & 1)
_RF_MAT = ((_FLIP_BITS >> 4) & 1) + ((_FLIP_BITS >> 2) & 1)


def _three_round_word_weights(p: float, r1: float, r2: float) -> np.ndarray:
    p111 = p * r1 * r1
    p110 = p011 = p * r1 - p111
    p101 = p * r2 - p111
    p100 = p001 = p - p110 - p101 - p111
    p010 = p - p110 - p011 - p111
    p000 = 1.0 - (p100 + p010 + p001 + p110 + p101 + p011 + p111)
    return np.array([p000, p001, p010, p011, p100, p101, p110, p111], dtype=np.float64)


def exact_64bin_probs(
    p: float,
    r1: float,
    r2: float,
    q_l: float,
    q_r: float,
    all_three_noisy: bool = False,
) -> np.ndarray:
    """Exact 64-bin probability distribution over 3-round observed noisy syndromes ``(L1,R1,L2,R2,L3,R3)``.

    Matches the C.2 likelihood model (noisy intermediate rounds 1-2 with ideal terminal round 3 by default,
    or independent readout noise on all 3 rounds when ``all_three_noisy=True``).
    """
    w = _three_round_word_weights(p, r1, r2)
    wt = w[_LATENT_I1] * w[_LATENT_I2] * w[_LATENT_I3]
    ideal_p = np.bincount(_IDEAL_IDX, weights=wt, minlength=64)
    if all_three_noisy:
        lf3 = _LF_MAT + ((_FLIP_BITS >> 1) & 1)
        rf3 = _RF_MAT + (_FLIP_BITS & 1)
        ql3 = np.array([(1.0 - q_l) ** 3, q_l * (1.0 - q_l) ** 2, (q_l ** 2) * (1.0 - q_l), q_l ** 3])
        qr3 = np.array([(1.0 - q_r) ** 3, q_r * (1.0 - q_r) ** 2, (q_r ** 2) * (1.0 - q_r), q_r ** 3])
        probs = (ql3[lf3] * qr3[rf3]) @ ideal_p
    else:
        ql_pow = np.array([(1.0 - q_l) ** 2, q_l * (1.0 - q_l), q_l ** 2])
        qr_pow = np.array([(1.0 - q_r) ** 2, q_r * (1.0 - q_r), q_r ** 2])
        trans = np.where(_SAME_TERM, ql_pow[_LF_MAT] * qr_pow[_RF_MAT], 0.0)
        probs = trans @ ideal_p
    return np.clip(probs, 0.0, 1.0)


def all_zero_logical_margin(p: float, r1: float, r2: float, q_l: float = 0.0, q_r: float = 0.0) -> float:
    """Exact noisy-readout logical margin ``G_y = W_I - W_X`` on the 3-round all-zero record."""
    w = _three_round_word_weights(p, r1, r2)
    wt = w[_LATENT_I1] * w[_LATENT_I2] * w[_LATENT_I3]
    ql_pow = np.array([(1.0 - q_l) ** 2, q_l * (1.0 - q_l), q_l ** 2])
    qr_pow = np.array([(1.0 - q_r) ** 2, q_r * (1.0 - q_r), q_r ** 2])
    return float(np.sum(_ZERO_SIGN * wt[_ZERO_TERM] * ql_pow[_ZERO_LF] * qr_pow[_ZERO_RF]))


def fisher_information_64bin(
    p: float,
    r1: float,
    r2: float,
    q_l: float,
    q_r: float,
    all_three_noisy: bool = False,
    eps: float = 1e-6,
) -> dict[str, Any]:
    """Numerically evaluate the 5x5 Fisher information matrix and CRLB for ``G_y``."""
    theta0 = np.array([p, r1, r2, q_l, q_r], dtype=np.float64)
    pi0 = exact_64bin_probs(*theta0, all_three_noisy=all_three_noisy)
    jac = np.zeros((64, 5), dtype=np.float64)
    grad_g = np.zeros(5, dtype=np.float64)
    for j in range(5):
        if j == 1 and r1 < 2 * eps:
            tp = theta0.copy()
            tp[j] += eps
            jac[:, j] = (exact_64bin_probs(*tp, all_three_noisy=all_three_noisy) - pi0) / eps
            grad_g[j] = (all_zero_logical_margin(*tp) - all_zero_logical_margin(*theta0)) / eps
        else:
            tp, tm = theta0.copy(), theta0.copy()
            tp[j] += eps
            tm[j] -= eps
            jac[:, j] = (
                exact_64bin_probs(*tp, all_three_noisy=all_three_noisy)
                - exact_64bin_probs(*tm, all_three_noisy=all_three_noisy)
            ) / (2.0 * eps)
            grad_g[j] = (all_zero_logical_margin(*tp) - all_zero_logical_margin(*tm)) / (2.0 * eps)

    nz = pi0 > 1e-15
    fim = jac[nz].T @ (jac[nz] / pi0[nz, None])
    cov = np.linalg.inv(fim)
    var1 = float(grad_g @ cov @ grad_g)
    gy = all_zero_logical_margin(*theta0)
    z95, z975 = 1.6448536269514722, 1.959963984540054
    return {
        "G_y": float(gy),
        "fisher_matrix": fim,
        "cov_1shot": cov,
        "var_1shot_Gy": var1,
        "N_5pct_error": float((z95 ** 2) * var1 / (gy * gy)),
        "N_95pct_cert": float(((z975 + z95) ** 2) * var1 / (gy * gy)),
    }


def fit_64bin_mle(
    counts: np.ndarray,
    init_theta: tuple[float, float, float, float, float] = (0.30, 0.02, 0.70, 0.05, 0.10),
    constrained: bool = True,
    all_three_noisy: bool = False,
) -> dict[str, Any]:
    """Fit ``(p, r1, r2, q_l, q_r)`` via L-BFGS-B multinomial MLE on 64-bin counts."""
    c = np.asarray(counts, dtype=np.float64)
    bounds = (
        [(0.02, 0.48), (0.0, 0.95), (0.0, 0.999), (0.0, 0.45), (0.0, 0.45)]
        if constrained
        else [(0.02, 0.48), (-0.5, 0.95), (0.0, 0.999), (0.0, 0.45), (0.0, 0.45)]
    )

    def nll(th: np.ndarray) -> float:
        p, r1, r2, ql, qr = th
        f1 = r1
        f2 = r2 - r1 * r1
        tau = 1.0 - f1 - f2
        if constrained and (f2 < -1e-9 or tau <= 1e-6 or (1.0 - p * (3.0 - 2.0 * f1 - f2)) <= 1e-9):
            return 1e12 + 1e8 * (max(0.0, -f2) + max(0.0, 1e-6 - tau))
        pi = exact_64bin_probs(p, r1, r2, ql, qr, all_three_noisy=all_three_noisy)
        if np.any(pi < -1e-12):
            return 1e12
        return -float(np.sum(c * np.log(np.maximum(pi, 1e-15))))

    res = minimize(nll, np.array(init_theta, dtype=float), method="L-BFGS-B", bounds=bounds)
    th = res.x
    return {
        "theta": [float(v) for v in th],
        "p": float(th[0]),
        "r1": float(th[1]),
        "r2": float(th[2]),
        "q_l": float(th[3]),
        "q_r": float(th[4]),
        "G_y": all_zero_logical_margin(*th),
        "nll": float(res.fun),
        "success": bool(res.success),
    }


# =============================================================================
# Variable-Horizon Exact Repetition-Code Likelihoods & Logical-Coset Weights
# =============================================================================


def single_site_word_probs_from_hmm(local: EdgeHMM, rounds: int) -> np.ndarray:
    """Exact single-site fault-word probabilities ``P(z_0, ..., z_{T-1})`` of length ``2^T``.

    Bit convention: MSB (bit ``T - 1``) is round ``0``, LSB (bit ``0``) is round ``T - 1``.
    Matches ``exact_64bin_probs`` and ``stationary_words``.
    """
    if rounds < 1:
        raise ValueError(f"rounds must be >= 1, got {rounds}")
    # alpha has shape (2^t, k)
    alpha = local.initial[None, :].astype(np.float64)
    t0 = local.transitions[0].astype(np.float64)
    t1 = local.transitions[1].astype(np.float64)
    for _ in range(rounds):
        a0 = alpha @ t0
        a1 = alpha @ t1
        # Interleave so appending bit 0/1 places earlier rounds in more-significant bits
        alpha = np.stack([a0, a1], axis=1).reshape(-1, local.k)
    probs = alpha.sum(axis=1)
    probs = np.clip(probs, 0.0, None)
    return probs / probs.sum()


def single_site_word_probs_from_gap_law(gap_law: dict[int, Any], rounds: int) -> np.ndarray:
    """Convert exact rational ``stationary_words(gap_law, rounds)`` to a float64 length-``2^T`` array."""
    from renewal_qec.exact import stationary_words

    words = stationary_words(gap_law, rounds)
    out = np.zeros(1 << rounds, dtype=np.float64)
    for bits_tuple, mass in words.items():
        idx = 0
        for b in bits_tuple:
            idx = (idx << 1) | int(b)
        out[idx] = float(mass)
    return out / out.sum()


def _bit_flip_kernel(rounds: int, q: float, noisy_terminal: bool = False) -> np.ndarray:
    """Exact ``2^T x 2^T`` channel matrix ``K[obs, ideal]`` for independent bit flips of rate ``q``."""
    n = 1 << rounds
    if q <= 0.0:
        return np.eye(n, dtype=np.float64)
    obs = np.arange(n, dtype=np.int32)[:, None]
    idl = np.arange(n, dtype=np.int32)[None, :]
    diff = obs ^ idl
    if not noisy_terminal:
        # Terminal bit (LSB, bit 0) must match exactly
        same_term = (diff & 1) == 0
        # Popcount on intermediate bits (bits 1 .. T-1)
        flips = np.zeros_like(diff)
        for bit in range(1, rounds):
            flips += (diff >> bit) & 1
        n_noisy = rounds - 1
        pows = np.array([(q ** k) * ((1.0 - q) ** (n_noisy - k)) for k in range(n_noisy + 1)], dtype=np.float64)
        return np.where(same_term, pows[flips], 0.0)
    flips = np.zeros_like(diff)
    for bit in range(rounds):
        flips += (diff >> bit) & 1
    pows = np.array([(q ** k) * ((1.0 - q) ** (rounds - k)) for k in range(rounds + 1)], dtype=np.float64)
    return pows[flips]


def _interleave_lr_indices(rounds: int) -> np.ndarray:
    """Map ``(L, R)`` grid indices to round-interleaved index ``(L_0, R_0, ..., L_{T-1}, R_{T-1})``."""
    n = 1 << rounds
    l_idx = np.arange(n, dtype=np.int32)[:, None]
    r_idx = np.arange(n, dtype=np.int32)[None, :]
    out = np.zeros((n, n), dtype=np.int32)
    for t in range(rounds):
        shift_in = rounds - 1 - t
        shift_out = 2 * shift_in
        out |= (((l_idx >> shift_in) & 1) << (shift_out + 1)) | (((r_idx >> shift_in) & 1) << shift_out)
    return out


def exact_repetition3_cosets(
    word_probs: np.ndarray,
    rounds: int,
    q_l: float = 0.0,
    q_r: float = 0.0,
    noisy_terminal: bool = False,
) -> tuple[np.ndarray, np.ndarray]:
    """Exact ``(W_0(y), W_1(y))`` over all ``4^T`` syndromes of the 3-qubit repetition code.

    Uses exact cumulative-frame convolution and separable Kronecker readout noise.
    Syndrome index ``y`` follows the exact round-interleaved convention
    ``(L_0, R_0, ..., L_{T-1}, R_{T-1})`` matching ``exact_64bin_probs`` at ``T = 3``.
    Logical class ``ell = maj(F_{T-1}^{(1)}, F_{T-1}^{(2)}, F_{T-1}^{(3)}) in {0, 1}``.
    """
    n = 1 << rounds
    pw = np.asarray(word_probs, dtype=np.float64)
    if pw.shape != (n,):
        raise ValueError(f"Expected word_probs of shape ({n},), got {pw.shape}")

    # Convert fault-word probabilities to cumulative-frame probabilities via Gray/prefix inverse:
    # word(f) = f ^ (f >> 1) since MSB is round 0 (z_0 = F_0, z_t = F_t ^ F_{t-1})
    f_idx = np.arange(n, dtype=np.int32)
    w_of_f = f_idx ^ (f_idx >> 1)
    p_cum = pw[w_of_f]  # shape (2^T,)

    # Group by middle qubit's terminal bit b2 = g & 1
    g_even = f_idx[(f_idx & 1) == 0]
    g_odd = f_idx[(f_idx & 1) == 1]

    # For each g, accumulate p_cum[g] * p_cum[g ^ L] * p_cum[g ^ R] over (L, R) in (2^T, 2^T)
    lr = f_idx[None, :]  # (1, n)
    p_even_lr = p_cum[g_even[:, None] ^ lr]  # (n/2, n)
    p_odd_lr = p_cum[g_odd[:, None] ^ lr]  # (n/2, n)
    w_g_even = p_cum[g_even]  # (n/2,)
    w_g_odd = p_cum[g_odd]  # (n/2,)

    p0_mat = (p_even_lr * w_g_even[:, None]).T @ p_even_lr  # (n, n) indexed by (L, R)
    p1_mat = (p_odd_lr * w_g_odd[:, None]).T @ p_odd_lr  # (n, n) indexed by (L, R)

    # Majority bit flips iff (L & 1) == 1 and (R & 1) == 1
    both_odd = ((f_idx[:, None] & 1) == 1) & ((f_idx[None, :] & 1) == 1)
    w0_mat = np.where(both_odd, p1_mat, p0_mat)
    w1_mat = np.where(both_odd, p0_mat, p1_mat)

    if q_l > 0.0 or q_r > 0.0:
        kl = _bit_flip_kernel(rounds, q_l, noisy_terminal=noisy_terminal)
        kr = _bit_flip_kernel(rounds, q_r, noisy_terminal=noisy_terminal)
        w0_mat = kl @ w0_mat @ kr.T
        w1_mat = kl @ w1_mat @ kr.T

    # Reorder (L, R) -> round-interleaved flat syndrome index 0 .. 4^T - 1
    inter = _interleave_lr_indices(rounds).ravel()
    w0 = np.empty(n * n, dtype=np.float64)
    w1 = np.empty(n * n, dtype=np.float64)
    w0[inter] = w0_mat.ravel()
    w1[inter] = w1_mat.ravel()
    return np.clip(w0, 0.0, 1.0), np.clip(w1, 0.0, 1.0)


def exact_repetition3_syndrome_probs(
    word_probs: np.ndarray,
    rounds: int,
    q_l: float = 0.0,
    q_r: float = 0.0,
    noisy_terminal: bool = False,
) -> np.ndarray:
    """Exact marginal syndrome probability distribution over ``4^T`` records."""
    w0, w1 = exact_repetition3_cosets(
        word_probs, rounds=rounds, q_l=q_l, q_r=q_r, noisy_terminal=noisy_terminal
    )
    p = w0 + w1
    return p / p.sum()


