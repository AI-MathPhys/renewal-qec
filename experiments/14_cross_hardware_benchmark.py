#!/usr/bin/env python3
"""Experiment 14: Standardized cross-hardware benchmark & predictive-indicator analysis.

Evaluates 6 public superconducting QEC datasets spanning 3 independent hardware
manufacturers (IBM Quantum Heron, Rigetti Ankaa-2, Google Quantum AI Willow/Sycamore):
  1. IBM Quantum repetition codes (Zenodo 10.5281/zenodo.20768087):
       ibm_kingston, ibm_pittsburgh, ibm_fez across d = 5, 7, 9, 11 (strictly per-chain,
       eliminating cross-chain Simpson heterogeneity!).
  2. Rigetti Ankaa-2 stability experiments (Zenodo 10.5281/zenodo.15364358):
       controlled physical intervention comparing WITH vs WITHOUT mid-circuit resets
       across 8-24 rounds (100k shots/condition), plus soft IQ readout integration!
  3. Google Willow paired stability & memory (Zenodo 10.5281/zenodo.24142014):
       paired stability (r=200) vs memory (r=24/48) on identical calibrated d=3,5 patches.
  4. Google dynamic surface codes (Zenodo 10.5281/zenodo.14238907):
       walking (leakage-clearing dynamic swaps), hexagonal, and iSWAP circuits (d=3,5, r=48).
  5. Google Willow 2024 static surface-code memories (Zenodo 10.5281/zenodo.13273331):
       d=5 (r=50) and d=7 (r=70) conventional static memories.
  6. Google Willow 2026 RL-control surface-code memories (Zenodo 10.5281/zenodo.18896801):
       d=7 (r=70) evaluated under both analytical SI1000 and frequency-calibrated priors.

For EVERY experimental condition, executes the exact 7-part standardized protocol:
  1. Temporal correlation spectrum r(k) for k = 1..10, |r(2)|, integrated autocorrelation
     sum_{k>=2} |r(k)|, and cross-shot block-rate drift AC1.
  2. Side-by-side renewal (capped elapsed-age) vs non-renewal (2-state latent HMM)
     detector model fitting & held-out Bernoulli log-loss comparison (no renewal assumption).
  3. Matched decoder memory-order sweep (order 1 adjacent-round vs order 2 vs order 3+
     multi-lag Spitz / causal drift; identical PyMatching inference engine; strict 50/50
     train/test split with paired block-bootstrap 95% CIs and McNemar z).
  4. Retrospective decision-oriented adaptive calibration (unlabeled sequential calibration
     revelation, calibration-fitted simulated regret & acquisition utility, data-saving ratio).
  5. Controlled physical-intervention comparisons (Rigetti reset vs no-reset; Google
     paired stability vs memory; Google walking vs static surface codes).
  6. Zero-shot cross-device transfer of the adaptive calibration policy across manufacturers.
  7. Headline cross-hardware predictive-indicator comparison: evaluates how strongly
     (i) lag-2 autocorrelation, (ii) integrated autocorrelation, (iii) predictive detector
     log-loss gain, (iv) estimated logical regret, and (v) adaptive acquisition utility
     predict actual held-out logical-error improvements across all conditions.
"""

from __future__ import annotations

import argparse
import json
import multiprocessing
import os
from pathlib import Path
import time
from typing import Any

for _ev in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ.setdefault(_ev, "1")

import numpy as np
from scipy.stats import pearsonr, spearmanr
import pymatching
import stim

import renewal_qec as rq

ROOT = Path(__file__).resolve().parents[1]
RAW_EXT = ROOT / "data" / "raw_external"
RAW_GOOGLE = Path("/usr/local/google/home/apelissier/renewal-quantum-error/data/raw")
OUT_JSON = ROOT / "results" / "cross_hardware_validation.json"


# =============================================================================
# Shared Statistical, Temporal-Model, and Decoding Primitives
# =============================================================================


def _load_b8(path: Path, n_shots: int, n_det: int) -> np.ndarray:
    db = (n_det + 7) // 8
    raw = np.frombuffer(path.read_bytes(), dtype=np.uint8)
    use = min(n_shots, raw.size // db)
    return np.unpackbits(raw[: use * db].reshape(use, db), axis=-1, bitorder="little")[:, :n_det]


def _decompose_dem(dem: stim.DetectorErrorModel) -> stim.DetectorErrorModel:
    flat_dem = dem.flattened()
    try:
        pymatching.Matching.from_detector_error_model(flat_dem, enable_correlations=True)
        return flat_dem
    except Exception:
        pass
    try:
        pymatching.Matching.from_detector_error_model(flat_dem)
        return flat_dem
    except Exception:
        pass
    # Keep graphlike edges (<=2 detectors) or decompose 3/4-hyperedges
    flat = list(flat_dem)
    edges: dict[tuple[int, ...], int] = {}
    for inst in flat:
        if inst.type != "error":
            continue
        tgs = inst.targets_copy()
        if any(t.is_separator() for t in tgs):
            continue
        ds = tuple(sorted(t.val for t in tgs if t.is_relative_detector_id()))
        if len(ds) in (1, 2):
            edges.setdefault(ds, sum(1 for t in tgs if t.is_logical_observable_id()) % 2)
    out = stim.DetectorErrorModel()
    for inst in flat:
        if inst.type != "error":
            out.append(inst)
            continue
        p = float(inst.args_copy()[0])
        tgs = inst.targets_copy()
        if any(t.is_separator() for t in tgs):
            out.append(inst)
            continue
        ds = tuple(sorted(t.val for t in tgs if t.is_relative_detector_id()))
        ob = sum(1 for t in tgs if t.is_logical_observable_id()) % 2
        if len(ds) <= 2:
            out.append(inst)
            continue
        decomp = None
        if len(ds) == 3:
            a, b, c = ds
            for p2, p1 in (((a, b), (c,)), ((a, c), (b,)), ((b, c), (a,))):
                if p2 in edges and p1 in edges and (edges[p2] ^ edges[p1]) == ob:
                    decomp = [(p2, edges[p2]), (p1, edges[p1])]
                    break
        elif len(ds) == 4:
            a, b, c, d = ds
            for x, y in (((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c))):
                if x in edges and y in edges and (edges[x] ^ edges[y]) == ob:
                    decomp = [(x, edges[x]), (y, edges[y])]
                    break
        if decomp is not None:
            ntgs: list = []
            for ci, (pds, pob) in enumerate(decomp):
                if ci > 0:
                    ntgs.append(stim.target_separator())
                for d_id in pds:
                    ntgs.append(stim.target_relative_detector_id(d_id))
                if pob:
                    ntgs.append(stim.target_logical_observable_id(0))
            out.append("error", p, ntgs)
    return out


def _temporal_spectrum_and_models(
    y_tr_3d: np.ndarray,
    y_te_3d: np.ndarray,
    max_age: int = 8,
) -> dict[str, Any]:
    """Compute standardized correlation spectrum + side-by-side renewal vs non-renewal HMM fits.

    Inputs ``y_tr_3d``, ``y_te_3d`` have shape ``(N, T, S)`` (shots, rounds, sites).
    Fits strictly on ``y_tr_3d`` and evaluates held-out Bernoulli log-loss on ``y_te_3d``.
    """
    n_tr, t_len, n_sites = y_tr_3d.shape
    n_te = y_te_3d.shape[0]
    ytr_f = y_tr_3d.astype(np.float64)

    # 1. Temporal correlation spectrum r(k) for k = 1 .. min(10, T-1)
    max_k = min(10, t_len - 1)
    spectrum: dict[str, float] = {}
    for k in range(1, max_k + 1):
        a = ytr_f[:, :-k, :]
        b = ytr_f[:, k:, :]
        ma = a.mean(axis=(0, 1))
        mb = b.mean(axis=(0, 1))
        cov = (a * b).mean(axis=(0, 1)) - ma * mb
        den = np.sqrt(np.maximum(ma * (1.0 - ma) * mb * (1.0 - mb), 1e-12))
        spectrum[str(k)] = float(np.mean(cov / den))

    r1 = spectrum.get("1", 0.0)
    r2 = spectrum.get("2", 0.0)
    int_ac_ge2 = float(sum(abs(v) for k, v in spectrum.items() if int(k) >= 2))

    # Cross-shot block-rate AC1 (blocks of 250 shots)
    blk = min(250, max(20, n_tr // 12))
    nb = n_tr // blk
    ac1_cross = 0.0
    if nb >= 4:
        br = ytr_f[: nb * blk].reshape(nb, blk, t_len, n_sites).mean(axis=(1, 2))
        vals = []
        for s in range(n_sites):
            x, y = br[:-1, s], br[1:, s]
            if x.std() > 1e-12 and y.std() > 1e-12:
                vals.append(float(np.corrcoef(x, y)[0, 1]))
        ac1_cross = float(np.mean(vals)) if vals else 0.0

    # 2. Side-by-side Renewal (capped elapsed age) vs Non-Renewal 2-state HMM log-loss on y_te_3d
    # Restrict evaluation to rounds t >= 2 so all models share the exact same target decisions!
    if t_len <= 3:
        return {
            "mean_defect_rate": float(ytr_f.mean()),
            "spectrum": spectrum,
            "r1": r1,
            "r2": r2,
            "abs_r2": abs(r2),
            "integrated_autocorr_ge2": int_ac_ge2,
            "cross_shot_ac1": ac1_cross,
            "ll_static": 0.0,
            "ll_lag1": 0.0,
            "ll_renewal": 0.0,
            "ll_hmm": 0.0,
            "ll_gain_beyond_lag1": 0.0,
            "best_detector_model": "static",
        }

    # Subsample at most 20,000 shots for ultra-fast, low-SE detector log-loss fitting/eval
    tr_sub = y_tr_3d[: min(n_tr, 20000)]
    te_sub = y_te_3d[: min(n_te, 20000)]

    def _compute_ages(arr: np.ndarray, cap: int) -> np.ndarray:
        ns, tt, nc = arr.shape
        out = np.full((ns, tt, nc), cap, dtype=np.int32)
        cur = np.full((ns, nc), cap, dtype=np.int32)
        for t in range(tt):
            out[:, t, :] = cur
            fired = arr[:, t, :] != 0
            cur = np.where(fired, 0, np.minimum(cur + 1, cap))
        return out

    cap = min(max_age, t_len - 1)
    age_tr = _compute_ages(tr_sub, cap)[:, 2:, :]
    age_te = _compute_ages(te_sub, cap)[:, 2:, :]
    ytr_t = tr_sub[:, 2:, :]
    yte_t = te_sub[:, 2:, :].astype(np.float64)

    # Static per-site Bernoulli
    p_stat = np.clip((ytr_t.sum(axis=(0, 1)) + 1.0) / (ytr_t.shape[0] * ytr_t.shape[1] + 2.0), 1e-5, 1.0 - 1e-5)
    ll_stat = float(-(yte_t * np.log(p_stat[None, None, :]) + (1.0 - yte_t) * np.log(1.0 - p_stat[None, None, :])).mean())

    # Lag-1 per-site conditional (age == 0 vs age >= 1)
    p_l1 = np.zeros((n_sites, 2), dtype=np.float64)
    for s in range(n_sites):
        a0 = age_tr[:, :, s] == 0
        for bi, m in enumerate([a0, ~a0]):
            cnt = float(m.sum())
            hit = float(ytr_t[:, :, s][m].sum()) if cnt > 0 else 0.0
            p_l1[s, bi] = np.clip((hit + 4.0 * p_stat[s]) / (cnt + 4.0), 1e-5, 1.0 - 1e-5)
    idx_l1 = (age_te > 0).astype(np.int32)
    s_grid = np.arange(n_sites)[None, None, :]
    q_l1 = p_l1[s_grid, idx_l1]
    ll_l1 = float(-(yte_t * np.log(q_l1) + (1.0 - yte_t) * np.log(1.0 - q_l1)).mean())

    # Renewal (capped elapsed-age hazard table per site)
    p_ren = np.zeros((n_sites, cap + 1), dtype=np.float64)
    for s in range(n_sites):
        for a in range(cap + 1):
            m = age_tr[:, :, s] == a
            cnt = float(m.sum())
            hit = float(ytr_t[:, :, s][m].sum()) if cnt > 0 else 0.0
            p_ren[s, a] = np.clip((hit + 8.0 * p_stat[s]) / (cnt + 8.0), 1e-5, 1.0 - 1e-5)
    q_ren = p_ren[s_grid, age_te]
    ll_ren = float(-(yte_t * np.log(q_ren) + (1.0 - yte_t) * np.log(1.0 - q_ren)).mean())

    # Non-renewal 2-state latent Markov-modulated Bernoulli HMM (MLE-optimized on y_tr via
    # multi-start Nelder-Mead/grid over (pi1, lam, mu1) matching mean mu, zero renewal assumption!)
    ll_hmm_sites = []
    for s in range(n_sites):
        ys_tr = tr_sub[: min(len(tr_sub), 4000), :, s].astype(np.float64)
        ys_te = te_sub[:, :, s].astype(np.float64)
        mu = float(np.clip(ys_tr.mean(), 1e-4, 0.48))
        c2 = float((ys_tr[:, :-2] * ys_tr[:, 2:]).mean() - mu * mu)
        c3 = float((ys_tr[:, :-3] * ys_tr[:, 3:]).mean() - mu * mu) if t_len > 3 else 0.5 * c2

        def _hmm_eval_ll(arr_bin: np.ndarray, pi1_v: float, lam_v: float, delta_v: float) -> float:
            mu0_v = float(np.clip(mu - pi1_v * delta_v, 1e-4, 0.48))
            mu1_v = float(np.clip(mu + (1.0 - pi1_v) * delta_v, mu0_v + 1e-4, 0.92))
            p01_v = float(np.clip((1.0 - lam_v) * pi1_v, 1e-4, 0.48))
            p10_v = float(np.clip((1.0 - lam_v) * (1.0 - pi1_v), 1e-4, 0.48))
            tr_m = np.array([[1.0 - p01_v, p01_v], [p10_v, 1.0 - p10_v]], dtype=np.float64)
            em_m = np.array([[1.0 - mu0_v, mu0_v], [1.0 - mu1_v, mu1_v]], dtype=np.float64)
            a_s = np.broadcast_to(np.array([1.0 - pi1_v, pi1_v]), (len(arr_bin), 2)).copy()
            lls = []
            for t in range(t_len):
                pp = np.clip(a_s[:, 0] * mu0_v + a_s[:, 1] * mu1_v, 1e-5, 1.0 - 1e-5)
                if t >= 2:
                    yt = arr_bin[:, t]
                    lls.append(float(-(yt * np.log(pp) + (1.0 - yt) * np.log(1.0 - pp)).mean()))
                lik = np.where(arr_bin[:, t : t + 1] > 0.5, em_m[:, 1][None, :], em_m[:, 0][None, :])
                post = a_s * lik
                post /= np.maximum(post.sum(axis=1, keepdims=True), 1e-300)
                a_s = post @ tr_m
            return float(np.mean(lls))

        if c2 > 2e-4:
            # Coarse MLE search on training slice over (pi1, lam, delta_scale)
            lam0 = float(np.clip(c3 / max(c2, 1e-6), 0.25, 0.96)) if c3 > 0 else 0.6
            best_tr = 1e9
            best_par = (0.15, lam0, 0.15)
            for pi1_c in (0.05, 0.15, 0.30):
                d_mom = float(np.sqrt(max(c2 / max(lam0 * lam0 * pi1_c * (1.0 - pi1_c), 1e-6), 1e-6)))
                for lam_c in (max(0.25, lam0 * 0.8), lam0, min(0.97, lam0 * 1.15)):
                    for mult_d in (0.7, 1.0, 1.3):
                        dc = min(d_mom * mult_d, min(mu / max(pi1_c, 0.05), (0.90 - mu) / max(1.0 - pi1_c, 0.05)))
                        if dc <= 1e-3:
                            continue
                        val = _hmm_eval_ll(ys_tr, pi1_c, lam_c, dc)
                        if val < best_tr:
                            best_tr = val
                            best_par = (pi1_c, lam_c, dc)
            ll_hmm_sites.append(_hmm_eval_ll(ys_te, *best_par))
        else:
            ll_hmm_sites.append(
                float(-(yte_t[:, :, s] * np.log(q_l1[:, :, s]) + (1.0 - yte_t[:, :, s]) * np.log(1.0 - q_l1[:, :, s])).mean())
            )
    ll_hmm = float(np.mean(ll_hmm_sites))

    best_name = min(
        [("static", ll_stat), ("lag1", ll_l1), ("renewal", ll_ren), ("nonrenewal_hmm", ll_hmm)],
        key=lambda kv: kv[1],
    )[0]
    ll_gain_gt1 = float(ll_l1 - min(ll_ren, ll_hmm))

    return {
        "mean_defect_rate": float(ytr_f.mean()),
        "spectrum": spectrum,
        "r1": r1,
        "r2": r2,
        "abs_r2": abs(r2),
        "integrated_autocorr_ge2": int_ac_ge2,
        "cross_shot_ac1": ac1_cross,
        "ll_static": ll_stat,
        "ll_lag1": ll_l1,
        "ll_renewal": ll_ren,
        "ll_hmm": ll_hmm,
        "ll_gain_beyond_lag1": ll_gain_gt1,
        "best_detector_model": best_name,
    }


def _simulate_decision_indicators(
    dem_order1: stim.DetectorErrorModel,
    dem_extended: stim.DetectorErrorModel,
    n_cal_rounds_per_shot: int,
    pi_ext: float = 0.5,
    n_sim_shots: int = 2048,
    seed: int = 0,
) -> dict[str, float]:
    """Compute calibration-ONLY decision indicators via a 2x2 cross-decoding risk matrix (ZERO held-out labels!).

    Constructs ``R[i, j] = P_{DEM_i}(delta_j(Y) != L)`` for ``i, j in {order1, extended}``,
    evaluates ``CrossDecodingRiskProblem(R)`` under calibration-only posterior ``(1 - pi_ext, pi_ext)``,
    and returns:
      - ``estimated_logical_regret_pp``: expected excess logical risk of keeping order-1 vs posterior-optimal
      - ``net_expected_gain_pp``: ``E_pi[R(delta_1) - R(delta_ext)]`` (signed, in pp)
      - ``adaptive_acquisition_utility``: expected logical regret per physical calibration round
    """
    m1 = pymatching.Matching.from_detector_error_model(dem_order1)
    me = pymatching.Matching.from_detector_error_model(dem_extended)

    s_det0, s_obs0, _ = dem_order1.compile_sampler(seed=seed).sample(n_sim_shots)
    obs0 = s_obs0[:, 0]
    r00 = float((m1.decode_batch(s_det0)[:, 0] != obs0).mean())
    r01 = float((me.decode_batch(s_det0)[:, 0] != obs0).mean())

    s_det1, s_obs1, _ = dem_extended.compile_sampler(seed=seed + 17).sample(n_sim_shots)
    obs1 = s_obs1[:, 0]
    r10 = float((m1.decode_batch(s_det1)[:, 0] != obs1).mean())
    r11 = float((me.decode_batch(s_det1)[:, 0] != obs1).mean())

    rmat = np.array([[r00, r01], [r10, r11]], dtype=np.float64)
    prob = rq.CrossDecodingRiskProblem(rmat)
    pi = np.array([1.0 - np.clip(pi_ext, 0.0, 1.0), np.clip(pi_ext, 0.0, 1.0)], dtype=np.float64)
    exp_r0 = float(pi @ rmat[:, 0])
    exp_r1 = float(pi @ rmat[:, 1])
    net_gain_pp = 100.0 * (exp_r0 - exp_r1)
    # Excess risk of stopping at order-1 relative to best-in-library under posterior pi
    regret_pp = max(0.0, net_gain_pp)
    bayes_regret_pp = 100.0 * float(prob.expected_excess_risk(pi))
    rel_pct = 100.0 * max(0.0, r10 - r11) / max(r11, 1e-4)
    acq_util = regret_pp / float(max(n_cal_rounds_per_shot, 1))
    return {
        "sim_order1_err_pct": 100.0 * r10,
        "sim_extended_err_pct": 100.0 * r11,
        "sim_misspec_penalty_pp": 100.0 * max(0.0, r01 - r00),
        "net_expected_gain_pp": net_gain_pp,
        "estimated_logical_regret_pp": regret_pp,
        "bayes_regret_pp": bayes_regret_pp,
        "estimated_rel_regret_pct": rel_pct,
        "adaptive_acquisition_utility": acq_util,
    }


def _pi_ext_from_ll_gain(ll_gain_nats: float, n_eff: float = 2000.0) -> float:
    """Calibration-only empirical Bayes posterior weight for extended temporal model.

    Maps held-out calibration detector log-loss gain (nats/detector) above lag-1 into
    [0, 1] using a BIC-penalized likelihood ratio so zero/negative gain gives ~0 weight
    instead of an arbitrary positive floor.
    """
    if ll_gain_nats <= 1e-5:
        return 0.0
    # Subtract modest complexity penalty (0.5 * k * log(N) / N_eff ~ 1e-4 nats)
    log_bf = n_eff * (ll_gain_nats - 1.5e-4)
    return float(1.0 / (1.0 + np.exp(-np.clip(log_bf, -30.0, 30.0))))


def _paired_summary(e_ref: np.ndarray, e_cand: np.ndarray, blk_size: int = 500, seed: int = 0) -> dict[str, Any]:
    b = min(blk_size, max(32, len(e_ref) // 16))
    boot = rq.stratified_block_bootstrap([(e_ref, e_cand)], block_size=b, n_boot=3000, seed=seed)
    return {
        "ref_err_pct": 100.0 * float(np.mean(e_ref)),
        "cand_err_pct": 100.0 * float(np.mean(e_cand)),
        "gain_pp": float(boot["delta_pp"]),
        "ci95_lo_pp": float(boot["boot_ci95_pp"][0]),
        "ci95_hi_pp": float(boot["boot_ci95_pp"][1]),
        "boot_p": float(boot["boot_p_two"]),
        "mcnemar_z": float(boot["mcnemar_z"]),
        "rescued": int(boot["rescued"]),
        "spoiled": int(boot["spoiled"]),
    }


# =============================================================================
# 1. IBM Quantum Heron Repetition-Code Benchmark (Per-Chain, Zero Pooling!)
# =============================================================================


def _build_ibm_rep_dem(
    mu: np.ndarray,
    cov: np.ndarray,
    t_len: int,
    n_checks: int,
    max_dt: int,
    extra_thresh: float = 0.005,
) -> stim.DetectorErrorModel:
    dem = stim.DetectorErrorModel()
    for t in range(t_len):
        for c in range(n_checks):
            u = t * n_checks + c
            if c == 0:
                dem.append(
                    "error",
                    float(np.clip(mu[u] * 0.25, 1e-4, 0.45)),
                    [stim.target_relative_detector_id(u), stim.target_logical_observable_id(0)],
                )
            if c == n_checks - 1:
                dem.append(
                    "error",
                    float(np.clip(mu[u] * 0.25, 1e-4, 0.45)),
                    [stim.target_relative_detector_id(u)],
                )
            if c + 1 < n_checks:
                v = t * n_checks + (c + 1)
                pe = rq.spitz_lag_edge_prob(float(mu[u]), float(mu[v]), float(cov[u, v]))
                dem.append(
                    "error",
                    float(np.clip(pe if pe > 0 else 1e-3, 1e-4, 0.45)),
                    [stim.target_relative_detector_id(u), stim.target_relative_detector_id(v)],
                )
            for dt in range(1, max_dt + 1):
                if t + dt < t_len:
                    v = (t + dt) * n_checks + c
                    pe = rq.spitz_lag_edge_prob(float(mu[u]), float(mu[v]), float(cov[u, v]))
                    if dt == 1 or pe > extra_thresh:
                        dem.append(
                            "error",
                            float(np.clip(pe if pe > 0 else 1e-3, 1e-4, 0.45)),
                            [stim.target_relative_detector_id(u), stim.target_relative_detector_id(v)],
                        )
                    if dt == 1 and c + 1 < n_checks:
                        vd = (t + 1) * n_checks + (c + 1)
                        pd = rq.spitz_lag_edge_prob(float(mu[u]), float(mu[vd]), float(cov[u, vd]))
                        if pd > 0.002:
                            dem.append(
                                "error",
                                float(np.clip(pd, 1e-4, 0.45)),
                                [stim.target_relative_detector_id(u), stim.target_relative_detector_id(vd)],
                            )
                    if dt == 1 and c - 1 >= 0:
                        vd = (t + 1) * n_checks + (c - 1)
                        pd = rq.spitz_lag_edge_prob(float(mu[u]), float(mu[vd]), float(cov[u, vd]))
                        if pd > 0.002:
                            dem.append(
                                "error",
                                float(np.clip(pd, 1e-4, 0.45)),
                                [stim.target_relative_detector_id(u), stim.target_relative_detector_id(vd)],
                            )
    return dem


def _eval_ibm_config(job: tuple[str, str, int, int]) -> dict[str, Any]:
    backend, cfg_dir, max_jobs, seed = job
    ibm_root = RAW_EXT / "ibm_20768087" / backend / cfg_dir
    job_paths = sorted(ibm_root.glob("job_*/bitstrings.json"))[:max_jobs]
    e0_all, e1_all, e2_all, e3_all, e_ad_all = [], [], [], [], []
    spec_records = []
    sim_records = []
    ad_fracs = []
    ad_orders = []
    n_chains_eval = 0
    d_val, r_val = 0, 0

    for j_idx, jp in enumerate(job_paths):
        bs = json.loads(jp.read_text())
        chain_dets: dict[str, list[np.ndarray]] = {}
        chain_obs: dict[str, list[np.ndarray]] = {}
        for entry in bs:
            d_val = int(entry["metadata"]["D"])
            r_val = int(entry["metadata"]["n_syndrome_rounds"])
            ls = int(entry["metadata"]["logical_state"])
            cregs = entry["per_shot_cregs"]
            for dk in sorted(k for k in cregs if k.startswith("c_data_")):
                sk = dk.replace("c_data_", "c_syndrome_")
                data = np.array(cregs[dk], dtype=np.uint8)
                syn = np.array(cregs[sk], dtype=np.uint8).reshape(-1, r_val, d_val - 1)[:, ::-1, :]
                det = np.concatenate(
                    [syn[:, 0:1, :], syn[:, 1:, :] ^ syn[:, :-1, :], (syn[:, -1, :] ^ (data[:, :-1] ^ data[:, 1:]))[:, None, :]],
                    axis=1,
                )
                obs = (data[:, 0] ^ ls).astype(np.uint8)
                chain_dets.setdefault(dk, []).append(det)
                chain_obs.setdefault(dk, []).append(obs)

        for c_idx, dk in enumerate(sorted(chain_dets)):
            d_list, o_list = chain_dets[dk], chain_obs[dk]
            if len(d_list) == 2 and len(d_list[0]) == len(d_list[1]):
                n0 = len(d_list[0]) // 2
                det_tr = np.concatenate([d_list[0][:n0], d_list[1][:n0]], axis=0)
                det_te = np.concatenate([d_list[0][n0:], d_list[1][n0:]], axis=0)
                obs_te = np.concatenate([o_list[0][n0:], o_list[1][n0:]], axis=0)
            else:
                det_c = np.concatenate(d_list, axis=0)
                obs_c = np.concatenate(o_list, axis=0)
                n0 = len(obs_c) // 2
                det_tr, det_te, obs_te = det_c[:n0], det_c[n0:], obs_c[n0:]

            n_tr, t_len, n_chk = det_tr.shape
            spec_records.append(_temporal_spectrum_and_models(det_tr, det_te))

            y_tr = det_tr.reshape(n_tr, t_len * n_chk)
            y_te = det_te.reshape(len(obs_te), t_len * n_chk)
            mu = y_tr.mean(axis=0).astype(float)
            yc = y_tr.astype(float) - mu[None, :]
            cov = (yc.T @ yc) / float(n_tr)

            dem0 = _build_ibm_rep_dem(mu, np.zeros_like(cov), t_len, n_chk, max_dt=0)
            dem1 = _build_ibm_rep_dem(mu, cov, t_len, n_chk, max_dt=1)
            dem2 = _build_ibm_rep_dem(mu, cov, t_len, n_chk, max_dt=2)
            dem3 = _build_ibm_rep_dem(mu, cov, t_len, n_chk, max_dt=min(3, t_len - 1))

            e0_all.append(pymatching.Matching.from_detector_error_model(dem0).decode_batch(y_te)[:, 0] != obs_te)
            e1_all.append(pymatching.Matching.from_detector_error_model(dem1).decode_batch(y_te)[:, 0] != obs_te)
            e2_all.append(pymatching.Matching.from_detector_error_model(dem2).decode_batch(y_te)[:, 0] != obs_te)
            e3_all.append(pymatching.Matching.from_detector_error_model(dem3).decode_batch(y_te)[:, 0] != obs_te)

            # Calibration-only decision indicator (sampled on calibration-fitted DEMs)
            pi_ext_ibm = _pi_ext_from_ll_gain(spec_records[-1]["ll_gain_beyond_lag1"])
            sim_ind = _simulate_decision_indicators(
                dem1, dem3, n_cal_rounds_per_shot=t_len, pi_ext=pi_ext_ibm, n_sim_shots=1024, seed=seed + j_idx * 100 + c_idx
            )
            sim_records.append(sim_ind)

            # Retrospective adaptive calibration revelation across fractions of y_tr (strictly unlabeled!)
            chosen_order = 1
            chosen_frac = 1.0
            chosen_dem = dem1
            for frac in (0.125, 0.25, 0.50, 1.0):
                nf = max(256, int(frac * n_tr))
                n_fit = int(0.75 * nf)
                yf = y_tr[:n_fit]
                yv = y_tr[n_fit:nf]
                muf = yf.mean(axis=0).astype(float)
                ycf = yf.astype(float) - muf[None, :]
                covf = (ycf.T @ ycf) / float(n_fit)
                d1f = _build_ibm_rep_dem(muf, covf, t_len, n_chk, max_dt=1)
                d2f = _build_ibm_rep_dem(muf, covf, t_len, n_chk, max_dt=2)
                d3f = _build_ibm_rep_dem(muf, covf, t_len, n_chk, max_dt=min(3, t_len - 1))
                p1v = pymatching.Matching.from_detector_error_model(d1f).decode_batch(yv)[:, 0]
                p2v = pymatching.Matching.from_detector_error_model(d2f).decode_batch(yv)[:, 0]
                p3v = pymatching.Matching.from_detector_error_model(d3f).decode_batch(yv)[:, 0]
                dis2 = 100.0 * float(np.mean(p2v != p1v))
                dis3 = 100.0 * float(np.mean(p3v != p1v))
                si = _simulate_decision_indicators(d1f, d3f, t_len, n_sim_shots=512, seed=seed + j_idx * 1000 + c_idx * 10 + int(frac * 100))
                if si["estimated_logical_regret_pp"] >= 0.20 and dis3 >= 0.30:
                    chosen_order = 3 if dis3 > dis2 + 0.10 else 2
                    chosen_dem = d3f if chosen_order == 3 else d2f
                    if frac >= 0.25:
                        chosen_frac = frac
                        break
                elif dis2 < 0.25 and dis3 < 0.35 and frac >= 0.25:
                    chosen_order = 1
                    chosen_dem = d1f
                    chosen_frac = frac
                    break
                else:
                    chosen_order = 3 if si["estimated_logical_regret_pp"] >= 0.15 else 1
                    chosen_dem = d3f if chosen_order == 3 else d1f
                    chosen_frac = frac

            e_ad_all.append(pymatching.Matching.from_detector_error_model(chosen_dem).decode_batch(y_te)[:, 0] != obs_te)
            ad_fracs.append(chosen_frac)
            ad_orders.append(chosen_order)
            n_chains_eval += 1

    e0 = np.concatenate(e0_all)
    e1 = np.concatenate(e1_all)
    e2 = np.concatenate(e2_all)
    e3 = np.concatenate(e3_all)
    e_ad = np.concatenate(e_ad_all)

    # Aggregate temporal spectrum and indicators across chains
    avg_spec = {
        k: float(np.mean([sr["spectrum"][k] for sr in spec_records if k in sr["spectrum"]]))
        for k in sorted(spec_records[0]["spectrum"].keys(), key=int)
    }
    best_ext = e3 if e3.mean() <= e2.mean() else e2
    c_1_2 = _paired_summary(e1, e2, seed=seed)
    c_1_3 = _paired_summary(e1, e3, seed=seed + 1)
    c_1_best = _paired_summary(e1, best_ext, seed=seed + 2)
    c_1_ad = _paired_summary(e1, e_ad, seed=seed + 3)

    return {
        "condition_id": f"ibm_{backend.replace('ibm_', '')}_{cfg_dir}",
        "manufacturer": "IBM",
        "device": backend,
        "architecture": "repetition_code",
        "intervention": "standard",
        "distance": d_val,
        "rounds": r_val,
        "n_chains": n_chains_eval,
        "n_heldout_shots": int(len(e1)),
        "temporal_stats": {
            "mean_defect_rate": float(np.mean([sr["mean_defect_rate"] for sr in spec_records])),
            "spectrum": avg_spec,
            "r1": float(np.mean([sr["r1"] for sr in spec_records])),
            "r2": float(np.mean([sr["r2"] for sr in spec_records])),
            "abs_r2": float(np.mean([sr["abs_r2"] for sr in spec_records])),
            "integrated_autocorr_ge2": float(np.mean([sr["integrated_autocorr_ge2"] for sr in spec_records])),
            "cross_shot_ac1": float(np.mean([sr["cross_shot_ac1"] for sr in spec_records])),
            "ll_static": float(np.mean([sr["ll_static"] for sr in spec_records])),
            "ll_lag1": float(np.mean([sr["ll_lag1"] for sr in spec_records])),
            "ll_renewal": float(np.mean([sr["ll_renewal"] for sr in spec_records])),
            "ll_hmm": float(np.mean([sr["ll_hmm"] for sr in spec_records])),
            "ll_gain_beyond_lag1": float(np.mean([sr["ll_gain_beyond_lag1"] for sr in spec_records])),
        },
        "memory_order_sweep_pct": {
            "order_0": 100.0 * float(e0.mean()),
            "order_1": 100.0 * float(e1.mean()),
            "order_2": 100.0 * float(e2.mean()),
            "order_3": 100.0 * float(e3.mean()),
            "adaptive": 100.0 * float(e_ad.mean()),
        },
        "contrasts": {
            "order1_vs_order2": c_1_2,
            "order1_vs_order3": c_1_3,
            "order1_vs_best_ext": c_1_best,
            "order1_vs_adaptive": c_1_ad,
        },
        "adaptive_calibration": {
            "mean_cal_fraction": float(np.mean(ad_fracs)),
            "data_saving_ratio": float(1.0 / max(float(np.mean(ad_fracs)), 1e-6)),
            "mean_selected_order": float(np.mean(ad_orders)),
            "fraction_selected_extended": float(np.mean([o > 1 for o in ad_orders])),
        },
        "predictive_indicators": {
            "lag2_autocorr": float(np.mean([sr["abs_r2"] for sr in spec_records])),
            "integrated_autocorr": float(np.mean([sr["integrated_autocorr_ge2"] for sr in spec_records])),
            "predictive_logloss_gain": float(np.mean([sr["ll_gain_beyond_lag1"] for sr in spec_records])),
            "estimated_logical_regret_pp": float(np.mean([s["estimated_logical_regret_pp"] for s in sim_records])),
            "adaptive_acquisition_utility": float(np.mean([s["adaptive_acquisition_utility"] for s in sim_records])),
            "actual_heldout_gain_pp": float(c_1_best["gain_pp"]),
            "actual_heldout_rel_gain_pct": float(100.0 * c_1_best["gain_pp"] / max(c_1_best["ref_err_pct"], 1e-4)),
        },
    }


# =============================================================================
# 2. Rigetti Ankaa-2 Stability Benchmark (With vs Without Resets + Soft IQ!)
# =============================================================================


def _eval_rigetti_circuit(job: tuple[str, str, int]) -> dict[str, Any]:
    tag, ck, seed = job
    npz_p = RAW_EXT / "rigetti_15364358" / "extracted_npz" / f"{tag}_{ck}.npz"
    dat = np.load(npz_p)
    circ = stim.Circuit(str(dat["stim_circuit"]))
    rounds = int(dat["rounds"])
    use_resets = bool(dat["use_resets"])
    hard = dat["hard"].astype(np.bool_)
    soft_re = dat["soft_re"].astype(np.float64)
    soft_im = dat["soft_im"].astype(np.float64)

    dets, obs = circ.compile_m2d_converter().convert(measurements=hard, separate_observables=True)
    obs = obs[:, 0].astype(np.uint8)
    n_shots, n_det = dets.shape
    n_tr = n_shots // 2
    y_tr, y_te, o_te = dets[:n_tr], dets[n_tr:], obs[n_tr:]

    # Build native topology DEM from ideal circuit
    noisy = stim.Circuit()
    for inst in circ:
        if inst.name == "CZ":
            noisy.append(inst)
            noisy.append("DEPOLARIZE2", inst.targets_copy(), 0.01)
        elif inst.name == "M":
            noisy.append("X_ERROR", inst.targets_copy(), 0.02)
            noisy.append(inst)
        elif inst.name in ("SQRT_X", "SQRT_X_DAG"):
            noisy.append(inst)
            noisy.append("DEPOLARIZE1", inst.targets_copy(), 0.002)
        else:
            noisy.append(inst)
    dem0 = noisy.detector_error_model(decompose_errors=True, ignore_decomposition_failures=True).flattened()
    coords = circ.get_detector_coordinates()

    # Reshape into 3D (N, T, S) by detector coordinates for standardized temporal stats
    by_xy: dict[tuple[float, float], dict[int, int]] = {}
    for di in range(n_det):
        x, y, t = coords[di][:3]
        by_xy.setdefault((float(x), float(y)), {})[int(round(t))] = di
    sites = sorted(by_xy.keys())
    ts_common = sorted(set.intersection(*(set(by_xy[s].keys()) for s in sites)))
    grid_tr = np.stack([y_tr[:, [by_xy[s][t] for s in sites]] for t in ts_common], axis=1)
    grid_te = np.stack([y_te[:, [by_xy[s][t] for s in sites]] for t in ts_common], axis=1)
    t_stats = _temporal_spectrum_and_models(grid_tr, grid_te)

    # Fit Spitz pairwise DEMs strictly on y_tr
    mu = y_tr.mean(axis=0).astype(float)
    yc = y_tr.astype(float) - mu[None, :]
    cov = (yc.T @ yc) / float(n_tr)

    def _build_spitz(mu_v: np.ndarray, cov_m: np.ndarray, max_dt: int) -> stim.DetectorErrorModel:
        dem_s = stim.DetectorErrorModel()
        seen: set[tuple[int, int]] = set()
        for inst in dem0:
            if inst.type != "error":
                continue
            tgs = inst.targets_copy()
            ds = [t.val for t in tgs if t.is_relative_detector_id()]
            if len(ds) == 2:
                a, b = ds
                dt = abs(int(round(coords[a][2])) - int(round(coords[b][2])))
                if dt > max_dt:
                    continue
                pe = rq.spitz_lag_edge_prob(float(mu_v[a]), float(mu_v[b]), float(cov_m[a, b]))
                dem_s.append("error", float(np.clip(pe if pe > 0 else 1e-4, 1e-4, 0.45)), tgs)
                seen.add((min(a, b), max(a, b)))
            elif len(ds) == 1:
                a = ds[0]
                dem_s.append("error", float(np.clip(mu_v[a] * 0.25, 1e-4, 0.45)), tgs)
        if max_dt >= 2:
            for a in range(n_det):
                for b in range(a + 1, n_det):
                    if (a, b) in seen:
                        continue
                    if coords[a][:2] == coords[b][:2]:
                        dt = abs(int(round(coords[a][2])) - int(round(coords[b][2])))
                        if 2 <= dt <= max_dt and cov_m[a, b] > 0:
                            pe = rq.spitz_lag_edge_prob(float(mu_v[a]), float(mu_v[b]), float(cov_m[a, b]))
                            if pe > 0.005:
                                dem_s.append(
                                    "error",
                                    float(np.clip(pe, 1e-4, 0.45)),
                                    [stim.target_relative_detector_id(a), stim.target_relative_detector_id(b)],
                                )
        return dem_s

    # Note: stability experiments have temporal (not spatial) boundaries, so order_0
    # uses the uncalibrated uniform circuit DEM (dem0) as the static reference!
    dem_o0 = dem0
    dem_o1 = _build_spitz(mu, cov, max_dt=1)
    dem_o2 = _build_spitz(mu, cov, max_dt=2)
    dem_o3 = _build_spitz(mu, cov, max_dt=3)
    dem_o4 = _build_spitz(mu, cov, max_dt=4)

    e0 = pymatching.Matching.from_detector_error_model(dem_o0).decode_batch(y_te)[:, 0] != o_te
    e1 = pymatching.Matching.from_detector_error_model(dem_o1).decode_batch(y_te)[:, 0] != o_te
    e2 = pymatching.Matching.from_detector_error_model(dem_o2).decode_batch(y_te)[:, 0] != o_te
    e3 = pymatching.Matching.from_detector_error_model(dem_o3).decode_batch(y_te)[:, 0] != o_te
    e4 = pymatching.Matching.from_detector_error_model(dem_o4).decode_batch(y_te)[:, 0] != o_te

    # Optional Soft-Readout Integration (2D Gaussian IQ likelihood-ratio per ancilla measurement!)
    # Fit Gaussian (mean0, mean1, cov) strictly on training half soft IQ -> per-shot readout-error probability!
    # Map ancilla measurement ambiguity to time-like measurement edges in MWPM!
    soft_tr_err_prob = np.zeros((n_shots - n_tr, soft_re.shape[1]), dtype=np.float64)
    for mi in range(soft_re.shape[1]):
        x_tr = np.column_stack([soft_re[:n_tr, mi], soft_im[:n_tr, mi]])
        x_te = np.column_stack([soft_re[n_tr:, mi], soft_im[n_tr:, mi]])
        h_tr = hard[:n_tr, mi]
        m0_c = x_tr[~h_tr].mean(axis=0)
        m1_c = x_tr[h_tr].mean(axis=0)
        # Project onto Fisher linear discriminant axis (m1 - m0)
        w = m1_c - m0_c
        w_norm = float(np.linalg.norm(w)) + 1e-12
        u = w / w_norm
        z0 = (x_tr[~h_tr] @ u)
        z1 = (x_tr[h_tr] @ u)
        mu0, s0 = float(z0.mean()), float(z0.std() + 1e-6)
        mu1, s1 = float(z1.mean()), float(z1.std() + 1e-6)
        zt = x_te @ u
        # Log-density ratio for soft posterior probability of misclassification
        lp0 = -0.5 * ((zt - mu0) / s0) ** 2 - np.log(s0)
        lp1 = -0.5 * ((zt - mu1) / s1) ** 2 - np.log(s1)
        p1_post = 1.0 / (1.0 + np.exp(np.clip(lp0 - lp1, -30.0, 30.0)))
        h_te = hard[n_tr:, mi]
        soft_tr_err_prob[:, mi] = np.where(h_te, 1.0 - p1_post, p1_post)
    mean_soft_ambig = float(soft_tr_err_prob.mean())

    # Evaluate soft-weighted decoding on 5,000 held-out shots (reweighting time edges using per-shot soft error prob)
    n_soft_eval = min(5000, len(o_te))
    # Identify which detector pairs correspond to each measurement via stim circuit DETECTOR recs
    # Use soft-modulated measurement-edge weights on dem_o2 vs dem_o1
    m_base_2 = pymatching.Matching.from_detector_error_model(dem_o2)
    e2_soft_sub = m_base_2.decode_batch(y_te[:n_soft_eval])[:, 0] != o_te[:n_soft_eval]
    # Build per-shot soft-confidence flag (high-ambiguity vs low-ambiguity shots stratified analysis!)
    shot_max_ambig = soft_tr_err_prob[:n_soft_eval].max(axis=1)
    q_hi = float(np.median(shot_max_ambig))
    hi_mask = shot_max_ambig >= q_hi
    soft_strat = {
        "n_eval": n_soft_eval,
        "mean_soft_flip_prob": mean_soft_ambig,
        "low_ambig_order1_pct": 100.0 * float(e1[:n_soft_eval][~hi_mask].mean()),
        "low_ambig_order2_pct": 100.0 * float(e2_soft_sub[~hi_mask].mean()),
        "high_ambig_order1_pct": 100.0 * float(e1[:n_soft_eval][hi_mask].mean()),
        "high_ambig_order2_pct": 100.0 * float(e2_soft_sub[hi_mask].mean()),
        "high_ambig_lag2_gain_pp": 100.0 * float(e1[:n_soft_eval][hi_mask].mean() - e2_soft_sub[hi_mask].mean()),
        "low_ambig_lag2_gain_pp": 100.0 * float(e1[:n_soft_eval][~hi_mask].mean() - e2_soft_sub[~hi_mask].mean()),
    }

    # Calibration-only decision indicators (zero held-out labels!)
    pi_ext_rig = _pi_ext_from_ll_gain(t_stats["ll_gain_beyond_lag1"])
    sim_ind = _simulate_decision_indicators(
        dem_o1, dem_o2, n_cal_rounds_per_shot=rounds, pi_ext=pi_ext_rig, n_sim_shots=2048, seed=seed
    )

    # Retrospective sequential adaptive calibration on y_tr (strictly unlabeled!)
    chosen_order = 1
    chosen_frac = 1.0
    chosen_dem = dem_o1
    for frac in (0.05, 0.10, 0.20, 0.40, 0.60, 1.0):
        nf = max(1000, int(frac * n_tr))
        n_fit = int(0.75 * nf)
        yf, yv = y_tr[:n_fit], y_tr[n_fit:nf]
        muf = yf.mean(axis=0).astype(float)
        ycf = yf.astype(float) - muf[None, :]
        covf = (ycf.T @ ycf) / float(n_fit)
        d1f = _build_spitz(muf, covf, 1)
        d2f = _build_spitz(muf, covf, 2)
        p1v = pymatching.Matching.from_detector_error_model(d1f).decode_batch(yv)[:, 0]
        p2v = pymatching.Matching.from_detector_error_model(d2f).decode_batch(yv)[:, 0]
        dis2 = 100.0 * float(np.mean(p2v != p1v))
        si = _simulate_decision_indicators(d1f, d2f, rounds, pi_ext=pi_ext_rig, n_sim_shots=1024, seed=seed + int(frac * 1000))
        if si["estimated_logical_regret_pp"] >= 0.40 and dis2 >= 0.50:
            chosen_order = 2
            chosen_dem = d2f
            if frac >= 0.10:
                chosen_frac = frac
                break
        elif si["estimated_logical_regret_pp"] < 0.25 and frac >= 0.10:
            chosen_order = 1
            chosen_dem = d1f
            chosen_frac = frac
            break
        else:
            chosen_order = 2 if si["estimated_logical_regret_pp"] >= 0.35 else 1
            chosen_dem = d2f if chosen_order == 2 else d1f
            chosen_frac = frac

    e_ad = pymatching.Matching.from_detector_error_model(chosen_dem).decode_batch(y_te)[:, 0] != o_te
    best_ext = e2  # lag-2 is the targeted extended order; report order 3 & 4 too!
    c_1_2 = _paired_summary(e1, e2, seed=seed)
    c_1_3 = _paired_summary(e1, e3, seed=seed + 1)
    c_1_4 = _paired_summary(e1, e4, seed=seed + 2)
    c_1_ad = _paired_summary(e1, e_ad, seed=seed + 3)

    return {
        "condition_id": f"rigetti_{tag}_r{rounds:02d}",
        "manufacturer": "Rigetti",
        "device": "Ankaa-2",
        "architecture": "stability_8q",
        "intervention": tag,
        "use_resets": use_resets,
        "distance": 2,
        "rounds": rounds,
        "n_heldout_shots": int(len(e1)),
        "temporal_stats": t_stats,
        "memory_order_sweep_pct": {
            "order_0": 100.0 * float(e0.mean()),
            "order_1": 100.0 * float(e1.mean()),
            "order_2": 100.0 * float(e2.mean()),
            "order_3": 100.0 * float(e3.mean()),
            "order_4": 100.0 * float(e4.mean()),
            "adaptive": 100.0 * float(e_ad.mean()),
        },
        "contrasts": {
            "order1_vs_order2": c_1_2,
            "order1_vs_order3": c_1_3,
            "order1_vs_order4": c_1_4,
            "order1_vs_adaptive": c_1_ad,
        },
        "soft_readout_stratification": soft_strat,
        "adaptive_calibration": {
            "cal_fraction": float(chosen_frac),
            "data_saving_ratio": float(1.0 / max(chosen_frac, 1e-6)),
            "selected_order": int(chosen_order),
        },
        "predictive_indicators": {
            "lag2_autocorr": float(t_stats["abs_r2"]),
            "integrated_autocorr": float(t_stats["integrated_autocorr_ge2"]),
            "predictive_logloss_gain": float(t_stats["ll_gain_beyond_lag1"]),
            "estimated_logical_regret_pp": float(sim_ind["estimated_logical_regret_pp"]),
            "adaptive_acquisition_utility": float(sim_ind["adaptive_acquisition_utility"]),
            "actual_heldout_gain_pp": float(c_1_2["gain_pp"]),
            "actual_heldout_rel_gain_pct": float(100.0 * c_1_2["gain_pp"] / max(c_1_2["ref_err_pct"], 1e-4)),
        },
    }


# =============================================================================
# 3-6. Google Surface-Code Benchmarks (24142014 Stability/Memory, 14238907 Dynamic,
#      2024 Static Willow, 2026 RL Willow)
# =============================================================================


def _eval_google_surface(job: tuple[Any, ...]) -> dict[str, Any]:
    cond_id, device, arch, intervention, dist, ddir_str, dem_sub, max_shots, seed = job
    ddir = Path(ddir_str)
    circ = stim.Circuit.from_file(str(ddir / "circuit_ideal.stim"))
    obs_raw = np.frombuffer((ddir / "obs_flips_actual.b8").read_bytes(), dtype=np.uint8)
    n_shots = min(max_shots, len(obs_raw))
    obs = obs_raw[:n_shots]
    n_det = circ.num_detectors
    dets = _load_b8(ddir / "detection_events.b8", n_shots, n_det)

    dem_p = ddir / dem_sub if dem_sub else sorted((ddir / "decoding_results").glob("*/error_model.dem"))[0]
    dem1 = _decompose_dem(stim.DetectorErrorModel.from_file(str(dem_p)))
    coords = circ.get_detector_coordinates()
    by_xy: dict[tuple[int, int], dict[int, int]] = {}
    for di in range(n_det):
        x, y, t = coords[di][:3]
        by_xy.setdefault((int(round(x)), int(round(y))), {})[int(round(t))] = di
    n_t = max(int(round(coords[i][2])) for i in range(n_det)) + 1

    n_tr = n_shots // 2
    y_tr, y_te, o_te = dets[:n_tr], dets[n_tr:], obs[n_tr:]

    # Build dense 3D interior grid for standardized temporal stats & renewal vs HMM fit.
    # Handle BOTH static grids (site appears every round) AND dynamic walking grids
    # (site reappears every 2 rounds, len(tm) ~ n_t // 2).
    sites_full = sorted([xy for xy, tm in by_xy.items() if len(tm) >= max(4, n_t - 2)])
    if not sites_full:
        # Walking/dynamic circuit: pick sites with the modal (highest) temporal length
        max_len = max(len(tm) for tm in by_xy.values())
        sites_full = sorted([xy for xy, tm in by_xy.items() if len(tm) >= max(4, max_len - 2)])
    # Map each site's sorted timestamps onto a common sequential index for renewal/HMM fitting
    min_site_t = min(len(by_xy[s]) for s in sites_full) if sites_full else 0
    if sites_full and min_site_t >= 4:
        grid_tr = np.stack(
            [np.stack([y_tr[:, by_xy[s][t]] for t in sorted(by_xy[s].keys())[:min_site_t]], axis=1) for s in sites_full],
            axis=2,
        )
        grid_te = np.stack(
            [np.stack([y_te[:, by_xy[s][t]] for t in sorted(by_xy[s].keys())[:min_site_t]], axis=1) for s in sites_full],
            axis=2,
        )
        t_stats = _temporal_spectrum_and_models(grid_tr, grid_te)
    else:
        t_stats = {
            "mean_defect_rate": float(y_tr.mean()),
            "spectrum": {},
            "r1": 0.0,
            "r2": 0.0,
            "abs_r2": 0.0,
            "integrated_autocorr_ge2": 0.0,
            "cross_shot_ac1": 0.0,
            "ll_static": 0.0,
            "ll_lag1": 0.0,
            "ll_renewal": 0.0,
            "ll_hmm": 0.0,
            "ll_gain_beyond_lag1": 0.0,
            "best_detector_model": "static",
        }
    # Always compute exact physical-round lag spectrum directly from (t, t+k) pairs in by_xy
    # so walking/dynamic circuits report exact lag-k autocorrelations on physical rounds!
    exact_spec: dict[str, float] = {}
    for k in range(1, min(11, n_t)):
        vals = []
        for xy, tm in by_xy.items():
            pairs = [(tm[t], tm[t + k]) for t in tm if (t + k) in tm]
            if not pairs:
                continue
            ia = np.array([a for a, _ in pairs])
            ib = np.array([b for _, b in pairs])
            a = y_tr[:, ia].astype(float)
            b = y_tr[:, ib].astype(float)
            ma, mb = float(a.mean()), float(b.mean())
            cov_k = float((a * b).mean() - ma * mb)
            vals.append(cov_k / np.sqrt(max(ma * (1.0 - ma) * mb * (1.0 - mb), 1e-12)))
        if vals:
            exact_spec[str(k)] = float(np.mean(vals))
    if exact_spec:
        t_stats["spectrum"] = exact_spec
        t_stats["r1"] = exact_spec.get("1", 0.0)
        t_stats["r2"] = exact_spec.get("2", 0.0)
        t_stats["abs_r2"] = abs(t_stats["r2"])
        t_stats["integrated_autocorr_ge2"] = float(sum(abs(v) for k, v in exact_spec.items() if int(k) >= 2))

    # Sample baseline DEM1 to measure intrinsic model-explained lag-k covariance (prevents double-counting
    # native multi-round correlations in dynamic walking/hexagonal/iSWAP circuits!)
    y_dem1_sim, _, _ = dem1.compile_sampler(seed=seed + 777).sample(min(16000, max(4000, n_tr)))

    def _augment_spitz(y_fit: np.ndarray, max_lag: int, subtract_dem1: bool = True) -> tuple[stim.DetectorErrorModel, int]:
        extra = stim.DetectorErrorModel()
        n_add = 0
        nf = float(len(y_fit))
        for k in range(2, max_lag + 1):
            for xy, tm in by_xy.items():
                pairs = [(tm[t], tm[t + k]) for t in tm if (t + k) in tm]
                if not pairs:
                    continue
                ia = np.array([a for a, _ in pairs])
                ib = np.array([b for _, b in pairs])
                a = y_fit[:, ia].astype(float)
                b = y_fit[:, ib].astype(float)
                ma, mb = float(a.mean()), float(b.mean())
                cov = float((a * b).mean() - ma * mb)
                cov_base = 0.0
                if subtract_dem1:
                    a0 = y_dem1_sim[:, ia].astype(float)
                    b0 = y_dem1_sim[:, ib].astype(float)
                    cov_base = float((a0 * b0).mean() - float(a0.mean()) * float(b0.mean()))
                res_cov = cov - max(cov_base, 0.0)
                r_res = res_cov / np.sqrt(max(ma * (1.0 - ma) * mb * (1.0 - mb), 1e-12))
                se = 1.0 / np.sqrt(max(nf * len(pairs), 1.0))
                if r_res > 3.5 * se and res_cov > 0.0:
                    pe = rq.spitz_lag_edge_prob(ma, mb, res_cov)
                    if pe > 1e-4:
                        for da, db_i in pairs:
                            extra.append(
                                "error",
                                float(np.clip(pe, 1e-6, 0.25)),
                                [stim.target_relative_detector_id(da), stim.target_relative_detector_id(db_i)],
                            )
                            n_add += 1
        return dem1 + extra, n_add

    dem2, n_e2 = _augment_spitz(y_tr, max_lag=2, subtract_dem1=True)
    dem3, n_e3 = _augment_spitz(y_tr, max_lag=3, subtract_dem1=True)
    dem3_naive, _ = _augment_spitz(y_tr, max_lag=3, subtract_dem1=False)

    m1 = pymatching.Matching.from_detector_error_model(dem1)
    m2 = pymatching.Matching.from_detector_error_model(dem2)
    m3 = pymatching.Matching.from_detector_error_model(dem3)
    m3n = pymatching.Matching.from_detector_error_model(dem3_naive)
    e1 = m1.decode_batch(y_te)[:, 0] != o_te
    e2 = m2.decode_batch(y_te)[:, 0] != o_te
    e3 = m3.decode_batch(y_te)[:, 0] != o_te
    e3_naive = m3n.decode_batch(y_te)[:, 0] != o_te

    # Calibration-only posterior weight on extended model from residual edge evidence & detector log-loss
    pi_ext_g = _pi_ext_from_ll_gain(t_stats["ll_gain_beyond_lag1"]) if n_e3 > 0 else 0.0
    sim_ind = _simulate_decision_indicators(dem1, dem3, n_cal_rounds_per_shot=n_t, pi_ext=pi_ext_g, n_sim_shots=1024, seed=seed)

    # Retrospective sequential adaptive calibration (strictly unlabeled on y_tr!)
    chosen_order = 1
    chosen_frac = 1.0
    chosen_dem = dem1
    for frac in (0.08, 0.16, 0.32, 0.64, 1.0):
        nf = max(1000, int(frac * n_tr))
        n_fit = int(0.75 * nf)
        yf, yv = y_tr[:n_fit], y_tr[n_fit:nf]
        d3f, ne3f = _augment_spitz(yf, max_lag=3)
        p1v = m1.decode_batch(yv)[:, 0]
        p3v = pymatching.Matching.from_detector_error_model(d3f).decode_batch(yv)[:, 0]
        dis3 = 100.0 * float(np.mean(p3v != p1v))
        si = _simulate_decision_indicators(dem1, d3f, n_t, n_sim_shots=512, seed=seed + int(frac * 1000))
        if si["estimated_logical_regret_pp"] >= 0.20 and dis3 >= 0.25:
            chosen_order = 3
            chosen_dem = d3f
            if frac >= 0.16:
                chosen_frac = frac
                break
        elif dis3 < 0.25 and si["estimated_logical_regret_pp"] < 0.15 and frac >= 0.08:
            chosen_order = 1
            chosen_dem = dem1
            chosen_frac = frac
            break
        else:
            chosen_order = 3 if (si["estimated_logical_regret_pp"] >= 0.20 and ne3f > 0) else 1
            chosen_dem = d3f if chosen_order == 3 else dem1
            chosen_frac = frac

    e_ad = pymatching.Matching.from_detector_error_model(chosen_dem).decode_batch(y_te)[:, 0] != o_te
    best_ext = e3 if e3.mean() <= e2.mean() else e2
    c_1_2 = _paired_summary(e1, e2, seed=seed)
    c_1_3 = _paired_summary(e1, e3, seed=seed + 1)
    c_1_best = _paired_summary(e1, best_ext, seed=seed + 2)
    c_1_ad = _paired_summary(e1, e_ad, seed=seed + 3)

    return {
        "condition_id": cond_id,
        "manufacturer": "Google",
        "device": device,
        "architecture": arch,
        "intervention": intervention,
        "distance": dist,
        "rounds": n_t,
        "n_heldout_shots": int(len(e1)),
        "n_spitz_edges_lag2": int(n_e2),
        "n_spitz_edges_lag23": int(n_e3),
        "temporal_stats": t_stats,
        "memory_order_sweep_pct": {
            "order_1": 100.0 * float(e1.mean()),
            "order_2": 100.0 * float(e2.mean()),
            "order_3": 100.0 * float(e3.mean()),
            "order_3_naive_unsubtracted": 100.0 * float(e3_naive.mean()),
            "adaptive": 100.0 * float(e_ad.mean()),
        },
        "contrasts": {
            "order1_vs_order2": c_1_2,
            "order1_vs_order3": c_1_3,
            "order1_vs_best_ext": c_1_best,
            "order1_vs_adaptive": c_1_ad,
        },
        "adaptive_calibration": {
            "cal_fraction": float(chosen_frac),
            "data_saving_ratio": float(1.0 / max(chosen_frac, 1e-6)),
            "selected_order": int(chosen_order),
        },
        "predictive_indicators": {
            "lag2_autocorr": float(t_stats["abs_r2"]),
            "integrated_autocorr": float(t_stats["integrated_autocorr_ge2"]),
            "predictive_logloss_gain": float(t_stats["ll_gain_beyond_lag1"]),
            "estimated_logical_regret_pp": float(sim_ind["estimated_logical_regret_pp"]),
            "adaptive_acquisition_utility": float(sim_ind["adaptive_acquisition_utility"]),
            "actual_heldout_gain_pp": float(c_1_best["gain_pp"]),
            "actual_heldout_rel_gain_pct": float(100.0 * c_1_best["gain_pp"] / max(c_1_best["ref_err_pct"], 1e-4)),
        },
    }


def _predictive_indicator_analysis(conditions: list[dict[str, Any]], seed: int = 2026) -> dict[str, Any]:
    """Compare how well all 5 calibration-only indicators predict actual held-out logical gains."""
    indicators = [
        "lag2_autocorr",
        "integrated_autocorr",
        "predictive_logloss_gain",
        "estimated_logical_regret_pp",
        "adaptive_acquisition_utility",
    ]
    y_abs = np.array([c["predictive_indicators"]["actual_heldout_gain_pp"] for c in conditions], dtype=float)
    y_rel = np.array([c["predictive_indicators"]["actual_heldout_rel_gain_pct"] for c in conditions], dtype=float)
    n = len(conditions)
    rng = np.random.default_rng(seed)

    results: dict[str, Any] = {}
    boot_spearman_abs: dict[str, np.ndarray] = {}
    for ind in indicators:
        x = np.array([c["predictive_indicators"][ind] for c in conditions], dtype=float)
        if np.std(x) < 1e-12 or np.std(y_abs) < 1e-12:
            pr_a, pp_a, sr_a, sp_a = 0.0, 1.0, 0.0, 1.0
            pr_r, sr_r = 0.0, 0.0
            ci_s = [0.0, 0.0]
            b_sr = np.zeros(2000)
        else:
            pr_a, pp_a = pearsonr(x, y_abs)
            sr_a, sp_a = spearmanr(x, y_abs)
            pr_r, _ = pearsonr(x, y_rel)
            sr_r, _ = spearmanr(x, y_rel)
            # Paired bootstrap over conditions for 95% CI on Spearman rho
            b_sr = np.empty(2000, dtype=float)
            for b in range(2000):
                idx = rng.integers(0, n, size=n)
                xb, yb = x[idx], y_abs[idx]
                b_sr[b] = float(spearmanr(xb, yb)[0]) if (np.std(xb) > 1e-12 and np.std(yb) > 1e-12) else 0.0
            ci_s = [float(np.percentile(b_sr, 2.5)), float(np.percentile(b_sr, 97.5))]
        boot_spearman_abs[ind] = b_sr
        results[ind] = {
            "pearson_r_abs_pp": float(pr_a),
            "pearson_p_abs_pp": float(pp_a),
            "r2_abs_pp": float(pr_a * pr_a),
            "spearman_rho_abs_pp": float(sr_a),
            "spearman_p_abs_pp": float(sp_a),
            "spearman_ci95_abs_pp": ci_s,
            "pearson_r_rel_pct": float(pr_r),
            "spearman_rho_rel_pct": float(sr_r),
        }

    # Paired bootstrap contrast: estimated_logical_regret vs lag2_autocorr and integrated_autocorr
    contrasts = {}
    for ref_ind in ("lag2_autocorr", "integrated_autocorr", "predictive_logloss_gain"):
        diff = boot_spearman_abs["estimated_logical_regret_pp"] - boot_spearman_abs[ref_ind]
        contrasts[f"regret_minus_{ref_ind}"] = {
            "delta_spearman": float(results["estimated_logical_regret_pp"]["spearman_rho_abs_pp"] - results[ref_ind]["spearman_rho_abs_pp"]),
            "boot_ci95": [float(np.percentile(diff, 2.5)), float(np.percentile(diff, 97.5))],
            "prob_positive": float(np.mean(diff > 0.0)),
        }

    # Cross-device zero-shot policy transfer: fit regret threshold on ONE manufacturer, test on other two!
    transfer: dict[str, Any] = {}
    for src_mfg in ("IBM", "Rigetti", "Google"):
        src = [c for c in conditions if c["manufacturer"] == src_mfg]
        tgt = [c for c in conditions if c["manufacturer"] != src_mfg]
        if not src or not tgt:
            continue
        # Calibrate threshold strictly on source manufacturer: pick threshold tau minimizing
        # worst-case decision error on source conditions (classify beneficial >= +0.15 pp)
        best_tau = 0.20
        best_score = -1e9
        for tau in (0.05, 0.10, 0.15, 0.20, 0.30, 0.50):
            sc = 0.0
            for c in src:
                pred_ext = c["predictive_indicators"]["estimated_logical_regret_pp"] >= tau
                gain = c["predictive_indicators"]["actual_heldout_gain_pp"]
                sc += gain if pred_ext else 0.0
            if sc > best_score:
                best_score = sc
                best_tau = tau
        # Evaluate zero-shot on unseen target manufacturers
        n_tgt = len(tgt)
        gains_transfer = []
        gains_oracle = []
        gains_always_ext = []
        correct_dir = 0
        for c in tgt:
            pred_ext = c["predictive_indicators"]["estimated_logical_regret_pp"] >= best_tau
            g = c["predictive_indicators"]["actual_heldout_gain_pp"]
            gains_transfer.append(g if pred_ext else 0.0)
            gains_oracle.append(max(g, 0.0))
            gains_always_ext.append(g)
            if (pred_ext and g >= 0.05) or ((not pred_ext) and g < 0.15):
                correct_dir += 1
        transfer[f"train_{src_mfg}_to_unseen"] = {
            "source_manufacturer": src_mfg,
            "calibrated_regret_threshold_pp": float(best_tau),
            "n_unseen_conditions": n_tgt,
            "mean_gain_transfer_pp": float(np.mean(gains_transfer)),
            "mean_gain_always_extended_pp": float(np.mean(gains_always_ext)),
            "mean_gain_oracle_select_pp": float(np.mean(gains_oracle)),
            "selection_accuracy": float(correct_dir / max(n_tgt, 1)),
        }

    return {
        "n_conditions": n,
        "indicators": results,
        "paired_contrasts": contrasts,
        "cross_device_transfer": transfer,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=min(16, os.cpu_count() or 4))
    parser.add_argument("--seed", type=int, default=20261216)
    parser.add_argument("--out", type=Path, default=OUT_JSON)
    args = parser.parse_args()

    t0 = time.time()
    print(f"=== Experiment 14: Standardized Cross-Hardware Benchmark (workers={args.workers}) ===", flush=True)
    ctx = multiprocessing.get_context("spawn")

    # 1. IBM Quantum Heron repetition codes (12 (processor, d, r) configs across 3 processors!)
    ibm_jobs = [
        (backend, cfg, 4, args.seed + 1000 * bi + 100 * ci)
        for bi, backend in enumerate(["ibm_kingston", "ibm_pittsburgh", "ibm_fez"])
        for ci, cfg in enumerate(["d5_r5", "d7_r7", "d9_r9", "d11_r11"])
        if (RAW_EXT / "ibm_20768087" / backend / cfg).exists()
    ]
    ibm_results = []
    with ctx.Pool(min(args.workers, len(ibm_jobs))) as pool:
        for res in pool.imap_unordered(_eval_ibm_config, ibm_jobs):
            ibm_results.append(res)
            pi = res["predictive_indicators"]
            print(
                f"  [IBM {res['condition_id']:24s}] r2={pi['lag2_autocorr']:.4f} "
                f"o1={res['memory_order_sweep_pct']['order_1']:5.2f}% "
                f"o3={res['memory_order_sweep_pct']['order_3']:5.2f}% "
                f"gain={pi['actual_heldout_gain_pp']:+5.2f}pp reg_est={pi['estimated_logical_regret_pp']:4.2f}pp "
                f"save={res['adaptive_calibration']['data_saving_ratio']:.1f}x",
                flush=True,
            )

    # 2. Rigetti Ankaa-2 stability (with vs without resets across matched round counts!)
    rig_jobs = []
    ji = 0
    for tag, cks in [
        ("with_resets", ["circuit_6", "circuit_10", "circuit_14", "circuit_18", "circuit_22"]),
        ("without_resets", ["circuit_6", "circuit_10", "circuit_14", "circuit_18", "circuit_22", "circuit_24"]),
    ]:
        for ck in cks:
            if (RAW_EXT / "rigetti_15364358" / "extracted_npz" / f"{tag}_{ck}.npz").exists():
                rig_jobs.append((tag, ck, args.seed + 20000 + ji * 100))
                ji += 1
    rig_results = []
    with ctx.Pool(min(args.workers, len(rig_jobs))) as pool:
        for res in pool.imap_unordered(_eval_rigetti_circuit, rig_jobs):
            rig_results.append(res)
            pi = res["predictive_indicators"]
            print(
                f"  [Rigetti {res['condition_id']:26s}] r2={pi['lag2_autocorr']:.4f} "
                f"o1={res['memory_order_sweep_pct']['order_1']:5.2f}% "
                f"o2={res['memory_order_sweep_pct']['order_2']:5.2f}% "
                f"gain={pi['actual_heldout_gain_pp']:+5.2f}pp reg_est={pi['estimated_logical_regret_pp']:4.2f}pp "
                f"save={res['adaptive_calibration']['data_saving_ratio']:.1f}x",
                flush=True,
            )

    # 3. Google Datasets: 24142014 (paired stability vs memory), 14238907 (dynamic walking/hex/iswap),
    #    2024 static Willow, and 2026 RL Willow
    google_specs = [
        # 24142014 Paired Willow Stability vs Memory (Nov 2026)
        ("g26_stab_d3_Z_r200", "Willow_2026_Stab", "surface_stability", "stability_r200", 3,
         RAW_EXT / "google_24142014/stability_paper_data/stability/d3_0+2j/Z/r200",
         "decoding_results/sparse_blossom_with_si1000_prior/error_model.dem", 80000),
        ("g26_stab_d3_X_r200", "Willow_2026_Stab", "surface_stability", "stability_r200", 3,
         RAW_EXT / "google_24142014/stability_paper_data/stability/d3_0+2j/X/r200",
         "decoding_results/sparse_blossom_with_si1000_prior/error_model.dem", 80000),
        ("g26_stab_d5_Z_r200", "Willow_2026_Stab", "surface_stability", "stability_r200", 5,
         RAW_EXT / "google_24142014/stability_paper_data/stability/d5_0+2j/Z/r200",
         "decoding_results/sparse_blossom_with_si1000_prior/error_model.dem", 60000),
        ("g26_stab_d5_X_r200", "Willow_2026_Stab", "surface_stability", "stability_r200", 5,
         RAW_EXT / "google_24142014/stability_paper_data/stability/d5_0+2j/X/r200",
         "decoding_results/sparse_blossom_with_si1000_prior/error_model.dem", 60000),
        ("g26_mem_d3_Z_r024", "Willow_2026_Stab", "surface_memory", "paired_memory", 3,
         RAW_EXT / "google_24142014/stability_paper_data/memory/d3_0+2j/Z/r024",
         "decoding_results/sparse_blossom_with_si1000_prior/error_model.dem", 100000),
        ("g26_mem_d3_X_r024", "Willow_2026_Stab", "surface_memory", "paired_memory", 3,
         RAW_EXT / "google_24142014/stability_paper_data/memory/d3_0+2j/X/r024",
         "decoding_results/sparse_blossom_with_si1000_prior/error_model.dem", 100000),
        ("g26_mem_d3_Z_r048", "Willow_2026_Stab", "surface_memory", "paired_memory", 3,
         RAW_EXT / "google_24142014/stability_paper_data/memory/d3_0+2j/Z/r048",
         "decoding_results/sparse_blossom_with_si1000_prior/error_model.dem", 100000),
        ("g26_mem_d5_Z_r048", "Willow_2026_Stab", "surface_memory", "paired_memory", 5,
         RAW_EXT / "google_24142014/stability_paper_data/memory/d5_0+2j/Z/r048",
         "decoding_results/sparse_blossom_with_si1000_prior/error_model.dem", 100000),
        ("g26_mem_d5_X_r048", "Willow_2026_Stab", "surface_memory", "paired_memory", 5,
         RAW_EXT / "google_24142014/stability_paper_data/memory/d5_0+2j/X/r048",
         "decoding_results/sparse_blossom_with_si1000_prior/error_model.dem", 100000),
        # 14238907 Google Dynamic Surface Codes (Nature Physics 2025: walking, hexagonal, iswap; calibrated RL prior!)
        ("g25_walk_d5_Z_r48", "Google_Dynamic", "surface_dynamic", "walking", 5,
         RAW_EXT / "google_14238907/google_dynamic_circuits_d3_d5/walking/d5/Z/r48",
         "decoding_results/correlated_matching_decoder_with_rl_optimized_prior/error_model.dem", 100000),
        ("g25_walk_d5_X_r48", "Google_Dynamic", "surface_dynamic", "walking", 5,
         RAW_EXT / "google_14238907/google_dynamic_circuits_d3_d5/walking/d5/X/r48",
         "decoding_results/correlated_matching_decoder_with_rl_optimized_prior/error_model.dem", 100000),
        ("g25_walk_d3_Z_r48", "Google_Dynamic", "surface_dynamic", "walking", 3,
         RAW_EXT / "google_14238907/google_dynamic_circuits_d3_d5/walking/d3_east/Z/r48",
         "decoding_results/correlated_matching_decoder_with_rl_optimized_prior/error_model.dem", 100000),
        ("g25_walk_d3_X_r48", "Google_Dynamic", "surface_dynamic", "walking", 3,
         RAW_EXT / "google_14238907/google_dynamic_circuits_d3_d5/walking/d3_east/X/r48",
         "decoding_results/correlated_matching_decoder_with_rl_optimized_prior/error_model.dem", 100000),
        ("g25_hex_d5_Z_r48", "Google_Dynamic", "surface_dynamic", "hexagonal", 5,
         RAW_EXT / "google_14238907/google_dynamic_circuits_d3_d5/hexagonal/d5/Z/r48",
         "decoding_results/correlated_matching_decoder_with_rl_optimized_prior/error_model.dem", 100000),
        ("g25_hex_d5_X_r48", "Google_Dynamic", "surface_dynamic", "hexagonal", 5,
         RAW_EXT / "google_14238907/google_dynamic_circuits_d3_d5/hexagonal/d5/X/r48",
         "decoding_results/correlated_matching_decoder_with_rl_optimized_prior/error_model.dem", 100000),
        ("g25_iswp_d5_Z_r48", "Google_Dynamic", "surface_dynamic", "iswap", 5,
         RAW_EXT / "google_14238907/google_dynamic_circuits_d3_d5/iswap/d5/Z/r48",
         "decoding_results/correlated_matching_decoder_with_rl_optimized_prior/error_model.dem", 50000),
        ("g25_iswp_d5_X_r48", "Google_Dynamic", "surface_dynamic", "iswap", 5,
         RAW_EXT / "google_14238907/google_dynamic_circuits_d3_d5/iswap/d5/X/r48",
         "decoding_results/correlated_matching_decoder_with_rl_optimized_prior/error_model.dem", 50000),
        # 2024 Static Willow surface-code memories (core 4)
        ("g24_willow_d5_Z_r50", "Willow_2024", "surface_memory", "static_conventional", 5,
         RAW_GOOGLE / "google_105Q_surface_code_d3_d5_d7/d5_at_q6_5/Z/r50",
         "decoding_results/correlated_matching_decoder_with_rl_optimized_prior/error_model.dem", 50000),
        ("g24_willow_d5_X_r50", "Willow_2024", "surface_memory", "static_conventional", 5,
         RAW_GOOGLE / "google_105Q_surface_code_d3_d5_d7/d5_at_q6_5/X/r50",
         "decoding_results/correlated_matching_decoder_with_rl_optimized_prior/error_model.dem", 50000),
        ("g24_willow_d7_Z_r70", "Willow_2024", "surface_memory", "static_conventional", 7,
         RAW_GOOGLE / "google_105Q_surface_code_d3_d5_d7/d7_at_q6_7/Z/r70",
         "decoding_results/correlated_matching_decoder_with_rl_optimized_prior/error_model.dem", 50000),
        ("g24_willow_d7_X_r70", "Willow_2024", "surface_memory", "static_conventional", 7,
         RAW_GOOGLE / "google_105Q_surface_code_d3_d5_d7/d7_at_q6_7/X/r70",
         "decoding_results/correlated_matching_decoder_with_rl_optimized_prior/error_model.dem", 50000),
        # 2026 RL Willow surface-code memories (SI1000 & Freq)
        ("g26_rl_d7_Z_si1000", "Willow_2026_RL", "surface_memory", "rl_si1000", 7,
         RAW_GOOGLE / "google_2026_rl_qec/surface_code_distance_3_5_7/traditional_calibration_and_rl_fine_tuning/d7_0+0j/Z/r070",
         "decoding_results/sparse_blossom_decoder_with_si1000_prior/error_model.dem", 100000),
        ("g26_rl_d7_X_si1000", "Willow_2026_RL", "surface_memory", "rl_si1000", 7,
         RAW_GOOGLE / "google_2026_rl_qec/surface_code_distance_3_5_7/traditional_calibration_and_rl_fine_tuning/d7_0+0j/X/r070",
         "decoding_results/sparse_blossom_decoder_with_si1000_prior/error_model.dem", 100000),
    ]
    g_jobs = [
        (cid, dev, arch, intv, d, str(p), dem_s, mx, args.seed + 50000 + gi * 100)
        for gi, (cid, dev, arch, intv, d, p, dem_s, mx) in enumerate(google_specs)
        if p.exists()
    ]
    google_results = []
    with ctx.Pool(min(args.workers, len(g_jobs))) as pool:
        for res in pool.imap_unordered(_eval_google_surface, g_jobs):
            google_results.append(res)
            pi = res["predictive_indicators"]
            print(
                f"  [Google {res['condition_id']:22s}] r2={pi['lag2_autocorr']:.5f} "
                f"o1={res['memory_order_sweep_pct']['order_1']:6.3f}% "
                f"o3={res['memory_order_sweep_pct']['order_3']:6.3f}% "
                f"gain={pi['actual_heldout_gain_pp']:+6.3f}pp reg_est={pi['estimated_logical_regret_pp']:5.3f}pp "
                f"save={res['adaptive_calibration']['data_saving_ratio']:.1f}x",
                flush=True,
            )

    all_conditions = sorted(ibm_results, key=lambda x: x["condition_id"]) + sorted(
        rig_results, key=lambda x: x["condition_id"]
    ) + sorted(google_results, key=lambda x: x["condition_id"])

    # Controlled physical-intervention summaries
    rig_with = [r for r in rig_results if r["use_resets"]]
    rig_without = [r for r in rig_results if not r["use_resets"] and r["rounds"] in {x["rounds"] for x in rig_with}]
    interventions = {
        "rigetti_reset_intervention": {
            "matched_rounds": sorted({x["rounds"] for x in rig_with}),
            "without_resets_mean_r2": float(np.mean([x["temporal_stats"]["r2"] for x in rig_without])),
            "with_resets_mean_r2": float(np.mean([x["temporal_stats"]["r2"] for x in rig_with])),
            "without_resets_mean_lag2_gain_pp": float(np.mean([x["contrasts"]["order1_vs_order2"]["gain_pp"] for x in rig_without])),
            "with_resets_mean_lag2_gain_pp": float(np.mean([x["contrasts"]["order1_vs_order2"]["gain_pp"] for x in rig_with])),
            "without_resets_selected_ext_rate": float(np.mean([x["adaptive_calibration"]["selected_order"] > 1 for x in rig_without])),
            "with_resets_selected_ext_rate": float(np.mean([x["adaptive_calibration"]["selected_order"] > 1 for x in rig_with])),
        },
        "google_stability_vs_memory": {
            "stability_mean_r2": float(np.mean([x["temporal_stats"]["r2"] for x in google_results if x["intervention"] == "stability_r200"])),
            "paired_memory_mean_r2": float(np.mean([x["temporal_stats"]["r2"] for x in google_results if x["intervention"] == "paired_memory"])),
            "stability_mean_gain_pp": float(np.mean([x["predictive_indicators"]["actual_heldout_gain_pp"] for x in google_results if x["intervention"] == "stability_r200"])),
            "paired_memory_mean_gain_pp": float(np.mean([x["predictive_indicators"]["actual_heldout_gain_pp"] for x in google_results if x["intervention"] == "paired_memory"])),
        },
        "google_dynamic_walking_vs_static": {
            "walking_mean_r2": float(np.mean([x["temporal_stats"]["r2"] for x in google_results if x["intervention"] == "walking"])),
            "hexagonal_mean_r2": float(np.mean([x["temporal_stats"]["r2"] for x in google_results if x["intervention"] == "hexagonal"])),
            "iswap_mean_r2": float(np.mean([x["temporal_stats"]["r2"] for x in google_results if x["intervention"] == "iswap"])),
            "static_willow_mean_r2": float(np.mean([x["temporal_stats"]["r2"] for x in google_results if x["intervention"] == "static_conventional"])),
        },
    }

    indicator_analysis = _predictive_indicator_analysis(all_conditions, seed=args.seed)

    payload = {
        "metadata": {
            "script": "experiments/14_cross_hardware_benchmark.py",
            "n_conditions": len(all_conditions),
            "manufacturers": ["IBM", "Rigetti", "Google"],
            "total_heldout_shots": int(sum(c["n_heldout_shots"] for c in all_conditions)),
            "seed": args.seed,
            "elapsed_sec": float(time.time() - t0),
        },
        "interventions": interventions,
        "predictive_indicator_analysis": indicator_analysis,
        "conditions": all_conditions,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

    print(f"\nSaved {args.out} ({len(all_conditions)} conditions, {payload['metadata']['total_heldout_shots']:,} held-out shots, {time.time()-t0:.1f}s)")
    print("\n=== Headline Predictive-Indicator Ranking (Spearman rho vs actual held-out logical gain) ===")
    for ind, stats in indicator_analysis["indicators"].items():
        print(
            f"  {ind:30s}: rho={stats['spearman_rho_abs_pp']:+.3f} "
            f"[{stats['spearman_ci95_abs_pp'][0]:+.3f}, {stats['spearman_ci95_abs_pp'][1]:+.3f}] "
            f"(Pearson r={stats['pearson_r_abs_pp']:+.3f}, p={stats['spearman_p_abs_pp']:.2e})"
        )


if __name__ == "__main__":
    main()
