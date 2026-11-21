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
