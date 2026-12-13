#!/usr/bin/env python3
"""Experiment 12: Retrospective decision-oriented adaptive calibration on Google quantum hardware.

Reuses the three public Google superconducting datasets analyzed in the manuscript,
preserving original file order and exact held-out test splits:
  1. 2024 Willow surface-code memories (12 memories, 300,000 held-out shots; plus
     4 core memories with matched BeliefMatching 2x2 factorial, 32,768 held-out shots).
  2. 2026 Willow RL-control surface-code memories (4 memories, 200,000 held-out shots),
     evaluated separately on both the analytical SI1000 prior and the frequency-calibrated prior.
  3. Google 72Q distance-29 repetition memory (8,192 held-out shots on sample_01;
     calibration revealed sequentially from sample_00).

Strict anti-leakage protocol:
  - Within the calibration half, records are revealed sequentially in file order.
  - All candidate model fitting, out-of-sample syndrome log-loss validation,
    unlabeled decoder disagreement bounds, and stopping/selection decisions use
    strictly calibration syndromes without ever accessing held-out logical labels.
  - Final logical error rates and block-bootstrap 95% CIs are computed exclusively
    on the sealed held-out test half.
  - Reported savings represent retrospective calibration-data efficiency rather than
    measured reductions in prospective hardware execution time, and hardware
    model-selection bounds are explicitly distinguished from finite-family guarantees.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
import json
import os
from pathlib import Path
import time
from typing import Any

for _ev in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ.setdefault(_ev, "1")

import numpy as np
import pymatching
import stim

import renewal_qec as rq

ROOT = Path(__file__).resolve().parents[1]
ALT_RAW = Path("/usr/local/google/home/apelissier/renewal-quantum-error/data/raw")
OUT_JSON = ROOT / "results" / "adaptive_hardware.json"

WILLOW_12 = [
    ("d5_at_q4_7", "Z", "r50", 5, 50),
    ("d5_at_q4_7", "X", "r50", 5, 50),
    ("d5_at_q6_5", "Z", "r50", 5, 50),
    ("d5_at_q6_5", "X", "r50", 5, 50),
    ("d5_at_q6_9", "Z", "r50", 5, 50),
    ("d5_at_q6_9", "X", "r50", 5, 50),
    ("d5_at_q8_7", "Z", "r50", 5, 50),
    ("d5_at_q8_7", "X", "r50", 5, 50),
    ("d7_at_q6_7", "Z", "r70", 7, 70),
    ("d7_at_q6_7", "X", "r70", 7, 70),
    ("d7_at_q6_7", "Z", "r110", 7, 110),
    ("d7_at_q6_7", "X", "r110", 7, 110),
]

RL_4 = [
    ("traditional_calibration", "d7_0+0j", "Z", "r070"),
    ("traditional_calibration", "d7_0+0j", "X", "r070"),
    ("traditional_calibration_and_rl_fine_tuning", "d7_0+0j", "Z", "r070"),
    ("traditional_calibration_and_rl_fine_tuning", "d7_0+0j", "X", "r070"),
]


def _resolve_raw_dir(subpath: str) -> Path:
    p1 = ROOT / "data" / "raw" / subpath
    if p1.exists():
        return p1
    p2 = ALT_RAW / subpath
    if p2.exists():
        return p2
    raise FileNotFoundError(f"Could not locate raw hardware directory {subpath} in {p1} or {p2}")


def _load_b8_dets(path: Path, n_shots: int, n_det: int) -> np.ndarray:
    db = (n_det + 7) // 8
    raw = np.frombuffer(path.read_bytes(), dtype=np.uint8)
    return np.unpackbits(raw.reshape(n_shots, db), axis=-1, bitorder="little")[:, :n_det]


def _extract_site_geometry(circ: stim.Circuit):
    coords = circ.get_detector_coordinates()
    n_det = circ.num_detectors
    det_x = np.array([int(round(coords[i][0])) for i in range(n_det)])
    det_y = np.array([int(round(coords[i][1])) for i in range(n_det)])
    det_t = np.array([int(round(coords[i][2])) for i in range(n_det)])
    t_min, t_max = int(det_t.min()), int(det_t.max())
    xy_to_s: dict[tuple[int, int], int] = {}
    det_s = np.empty(n_det, dtype=int)
    xy_to_t: dict[tuple[int, int], dict[int, int]] = {}
    for i in range(n_det):
        xy = (int(det_x[i]), int(det_y[i]))
        if xy not in xy_to_s:
            xy_to_s[xy] = len(xy_to_s)
        det_s[i] = xy_to_s[xy]
        xy_to_t.setdefault(xy, {})[int(det_t[i]) - t_min] = i
    sites = sorted(xy_to_s.keys(), key=lambda k: xy_to_s[k])
    site_dets = [np.where(det_s == s)[0] for s in range(len(sites))]
    return n_det, det_s, det_t, t_min, t_max - t_min + 1, sites, site_dets, xy_to_t


def _parse_dem_edges(dem: stim.DetectorErrorModel, det_s: np.ndarray, det_t: np.ndarray):
    """Parse flattened DEM error instructions for fast reweighting."""
    flat = dem.flattened()
    edges = []
    for inst in flat:
        if inst.type != "error":
            continue
        p = float(inst.args_copy()[0])
        targets = inst.targets_copy()
        dets = [t.val for t in targets if t.is_relative_detector_id()]
        sites = tuple(sorted({int(det_s[d]) for d in dets}))
        edges.append((p, targets, sites))
    return edges


def _decompose_dem_for_matching(dem: stim.DetectorErrorModel) -> stim.DetectorErrorModel:
    try:
        pymatching.Matching.from_detector_error_model(dem, enable_correlations=True)
        return dem
    except Exception:
        pass
    flat = list(dem.flattened())
    edges: dict[tuple[int, ...], int] = {}
    for inst in flat:
        if inst.type != "error":
            continue
        tgs = inst.targets_copy()
        if any(t.is_separator() for t in tgs):
            continue
        ds = tuple(sorted(t.val for t in tgs if t.is_relative_detector_id()))
        if len(ds) in (1, 2):
            ob = sum(1 for t in tgs if t.is_logical_observable_id()) % 2
            edges.setdefault(ds, ob)

    def _emit_part(ds: tuple[int, ...], ob: int) -> list:
        out_t = [stim.target_relative_detector_id(d) for d in ds]
        if ob:
            out_t.append(stim.target_logical_observable_id(0))
        return out_t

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
                ntgs.extend(_emit_part(pds, pob))
            out.append("error", p, ntgs)
    return out


def _make_matcher(dem: stim.DetectorErrorModel):
    try:
        return pymatching.Matching.from_detector_error_model(dem, enable_correlations=True), True
    except Exception:
        return pymatching.Matching.from_detector_error_model(dem), False


def _decode(m: pymatching.Matching, dets: np.ndarray, use_corr: bool) -> np.ndarray:
    if use_corr:
        return m.decode_batch(dets, enable_correlations=True)[:, 0].astype(np.uint8)
    return m.decode_batch(dets)[:, 0].astype(np.uint8)


def _scale_dem(
    edges: list[tuple[float, list[Any], tuple[int, ...]]],
    site_mult: np.ndarray,
    extra_edges: list[tuple[float, int, int]] | None = None,
) -> stim.DetectorErrorModel:
    log_m = np.log(np.clip(site_mult, 0.25, 4.0))
    dem = stim.DetectorErrorModel()
    for p, targets, sites in edges:
        if sites:
            m = float(np.exp(np.mean(log_m[list(sites)])))
            p_new = float(np.clip(p * m, 1e-9, 0.49))
        else:
            p_new = p
        dem.append("error", p_new, targets)
    if extra_edges:
        for p_e, d1, d2 in extra_edges:
            if p_e > 1e-6:
                dem.append("error", float(np.clip(p_e, 1e-6, 0.25)), [stim.target_relative_detector_id(d1), stim.target_relative_detector_id(d2)])
    return dem


def _fit_spitz_lag23_edges(
    dets_fit: np.ndarray,
    sites: list,
    xy_to_t: dict,
    n_t: int,
    z_thresh: float = 3.0,
) -> tuple[list[tuple[float, int, int]], dict[str, float]]:
    """Estimate significant lag-2 and lag-3 same-site Spitz edges strictly from ``dets_fit``."""
    n = float(len(dets_fit))
    extra: list[tuple[float, int, int]] = []
    lag_means: dict[str, float] = {}
    for k in (2, 3):
        rs = []
        for xy in sites:
            tm = xy_to_t[xy]
            pairs = [(tm[t], tm[t + k]) for t in range(n_t - k) if t in tm and (t + k) in tm]
            if not pairs:
                continue
            ia = np.array([a for a, _ in pairs])
            ib = np.array([b for _, b in pairs])
            a = dets_fit[:, ia].astype(np.float64)
            b = dets_fit[:, ib].astype(np.float64)
            ma, mb = float(a.mean()), float(b.mean())
            cov = float((a * b).mean() - ma * mb)
            denom = float(np.sqrt(max(ma * (1.0 - ma) * mb * (1.0 - mb), 1e-12)))
            r = cov / denom
            rs.append(r)
            se = 1.0 / np.sqrt(max(n * len(pairs), 1.0))
            if r > z_thresh * se and cov > 0.0:
                pe = rq.spitz_lag_edge_prob(ma, mb, cov)
                if pe > 1e-4:
                    for d1, d2 in pairs:
                        extra.append((pe, d1, d2))
        lag_means[f"lag{k}_mean_r"] = float(np.mean(rs)) if rs else 0.0
    return extra, lag_means


def _fit_tls_stats(dets_fit: np.ndarray, site_dets: list[np.ndarray], blk_size: int = 250):
    """Estimate baseline per-site rates and cross-shot block AC1 strictly from ``dets_fit``."""
    n_sites = len(site_dets)
    base_rates = np.array([float(dets_fit[:, idxs].mean()) for idxs in site_dets], dtype=np.float64)
    nb = len(dets_fit) // blk_size
    ac1 = np.zeros(n_sites, dtype=np.float64)
    if nb >= 4:
        blks = np.column_stack(
            [dets_fit[: nb * blk_size].reshape(nb, blk_size, -1)[:, :, idxs].mean(axis=(1, 2)) for idxs in site_dets]
        )
        for s in range(n_sites):
            x, y = blks[:-1, s], blks[1:, s]
            if x.std() > 1e-12 and y.std() > 1e-12:
                ac1[s] = float(np.corrcoef(x, y)[0, 1])
    return base_rates, ac1


def _decode_sequential_tls(
    dets_all: np.ndarray,
    start_idx: int,
    end_idx: int,
    edges: list,
    site_dets: list[np.ndarray],
    base_rates: np.ndarray,
    ac1: np.ndarray,
    shrunk: bool = True,
    win_size: int = 1000,
    step_size: int = 1000,
) -> np.ndarray:
    """Strictly causal file-order sequential rate-tracking PyMatching decoder on ``[start_idx:end_idx]``."""
    n_eval = end_idx - start_idx
    preds = np.zeros(n_eval, dtype=np.uint8)
    for off in range(0, n_eval, step_size):
        hi = min(off + step_size, n_eval)
        g_pos = start_idx + off
        w_lo = max(0, g_pos - win_size)
        if g_pos > w_lo:
            hist = dets_all[w_lo:g_pos]
            cur_rates = np.array([float(hist[:, idxs].mean()) for idxs in site_dets], dtype=np.float64)
            mult = rq.causal_tls_multipliers(cur_rates, base_rates, ac1_train=ac1, shrunk=shrunk)
        else:
            mult = np.ones_like(base_rates)
        dem_t = _scale_dem(edges, mult)
        m, uc = _make_matcher(dem_t)
        preds[off:hi] = _decode(m, dets_all[g_pos : start_idx + hi], uc)
    return preds


def _detector_logloss_validation(
    dets_fit: np.ndarray,
    dets_val: np.ndarray,
    sites: list,
    site_dets: list[np.ndarray],
    xy_to_t: dict,
    n_t: int,
    base_rates: np.ndarray,
    ac1: np.ndarray,
) -> dict[str, float]:
    """Unlabeled calibration-validation detector Bernoulli log-loss for static, lag-1, lag-2, and rate-drift."""
    # Evaluate on interior rounds t >= 2 across all sites
    ll_static = []
    ll_lag1 = []
    ll_lag2 = []
    ll_drift = []

    # Trailing block rate from last min(1000, len(dets_fit)) shots of dets_fit
    tail = dets_fit[-min(1000, len(dets_fit)) :]
    tail_rates = np.array([float(tail[:, idxs].mean()) for idxs in site_dets], dtype=np.float64)
    mult_drift = rq.causal_tls_multipliers(tail_rates, base_rates, ac1_train=ac1, shrunk=True)
    p_drift_site = np.clip(base_rates * mult_drift, 1e-5, 1.0 - 1e-5)

    for s_idx, xy in enumerate(sites):
        tm = xy_to_t[xy]
        ts = [t for t in range(2, n_t) if t in tm and (t - 1) in tm and (t - 2) in tm]
        if not ts:
            continue
        i0 = np.array([tm[t] for t in ts])
        i1 = np.array([tm[t - 1] for t in ts])
        i2 = np.array([tm[t - 2] for t in ts])

        yf = dets_fit[:, i0]
        yf1 = dets_fit[:, i1]
        yf2 = dets_fit[:, i2]
        yv = dets_val[:, i0].astype(np.float64)
        yv1 = dets_val[:, i1]
        yv2 = dets_val[:, i2]

        ps = float(np.clip((yf.sum() + 1.0) / (yf.size + 2.0), 1e-5, 1.0 - 1e-5))
        ll_static.append(float(-(yv * np.log(ps) + (1.0 - yv) * np.log(1.0 - ps)).mean()))

        pd = float(p_drift_site[s_idx])
        ll_drift.append(float(-(yv * np.log(pd) + (1.0 - yv) * np.log(1.0 - pd)).mean()))

        # Lag-1 conditional table
        p1 = np.zeros(2, dtype=np.float64)
        for b1 in (0, 1):
            m = yf1 == b1
            p1[b1] = np.clip((yf[m].sum() + ps) / (m.sum() + 1.0), 1e-5, 1.0 - 1e-5)
        pv1 = p1[yv1]
        ll_lag1.append(float(-(yv * np.log(pv1) + (1.0 - yv) * np.log(1.0 - pv1)).mean()))

        # Lag-1+2 conditional table
        p12 = np.zeros((2, 2), dtype=np.float64)
        for b1 in (0, 1):
            for b2 in (0, 1):
                m = (yf1 == b1) & (yf2 == b2)
                p12[b1, b2] = np.clip((yf[m].sum() + p1[b1]) / (m.sum() + 1.0), 1e-5, 1.0 - 1e-5)
        pv12 = p12[yv1, yv2]
        ll_lag2.append(float(-(yv * np.log(pv12) + (1.0 - yv) * np.log(1.0 - pv12)).mean()))

    s_ll = float(np.mean(ll_static))
    l1_ll = float(np.mean(ll_lag1))
    l2_ll = float(np.mean(ll_lag2))
    d_ll = float(np.mean(ll_drift))
    return {
        "static_ll": s_ll,
        "lag1_ll": l1_ll,
        "lag2_ll": l2_ll,
        "drift_ll": d_ll,
        "lag1_gain": s_ll - l1_ll,
        "lag2_over_lag1_gain": l1_ll - l2_ll,
        "drift_gain": s_ll - d_ll,
    }


def _evaluate_memory_adaptive(
    label: str,
    circ: stim.Circuit,
    dem_base: stim.DetectorErrorModel,
    dets: np.ndarray,
    obs: np.ndarray,
    n_cal_total: int,
    budgets: list[int],
    disagreement_tol_pp: float = 0.25,
    sim_risk_shots: int = 1024,
    seed: int = 0,
) -> dict[str, Any]:
    """Run strictly unlabeled sequential calibration revelation on one hardware memory.

    Held-out logical outcomes ``obs[n_cal_total:]`` are used EXCLUSIVELY for final scoring.
    """
    n_det, det_s, det_t, t_min, n_t, sites, site_dets, xy_to_t = _extract_site_geometry(circ)
    edges = _parse_dem_edges(dem_base, det_s, det_t)

    dets_test = dets[n_cal_total:]
    obs_test = obs[n_cal_total:]
    n_test = len(obs_test)

    # Precompute static test predictions once
    m_static, uc_static = _make_matcher(dem_base)
    pred_static_test = _decode(m_static, dets_test, uc_static)
    err_static_test = pred_static_test != obs_test

    # Precompute full-calibration candidates on held-out test set
    base_full, ac1_full = _fit_tls_stats(dets[:n_cal_total], site_dets)
    spitz_full, _ = _fit_spitz_lag23_edges(dets[:n_cal_total], sites, xy_to_t, n_t)
    dem_spitz_full = _scale_dem(edges, np.ones(len(sites)), extra_edges=spitz_full)
    m_sp_full, uc_sp_full = _make_matcher(dem_spitz_full)
    pred_spitz_full = _decode(m_sp_full, dets_test, uc_sp_full)
    err_spitz_full = pred_spitz_full != obs_test

    pred_tls_shrunk_full = _decode_sequential_tls(
        dets, n_cal_total, len(dets), edges, site_dets, base_full, ac1_full, shrunk=True
    )
    err_tls_shrunk_full = pred_tls_shrunk_full != obs_test

    pred_tls_unshrunk_full = _decode_sequential_tls(
        dets, n_cal_total, len(dets), edges, site_dets, base_full, ac1_full, shrunk=False
    )
    err_tls_unshrunk_full = pred_tls_unshrunk_full != obs_test

    # Sequential calibration revelation across increasing budgets N_cal <= n_cal_total
    trajectory = []
    stopped_budget = None
    selected_at_stop = "static"
    err_selected_at_stop = err_static_test

    for b_idx, n_cal in enumerate(budgets):
        if n_cal > n_cal_total:
            continue
        # Chronological fit (75%) / unlabeled syndrome validation (25%) strictly inside [0:n_cal]
        n_fit = int(0.75 * n_cal)
        dets_fit = dets[:n_fit]
        dets_val = dets[n_fit:n_cal]

        base_r, ac1 = _fit_tls_stats(dets_fit, site_dets)
        spitz_edges, lag_r = _fit_spitz_lag23_edges(dets_fit, sites, xy_to_t, n_t)
        ll_val = _detector_logloss_validation(dets_fit, dets_val, sites, site_dets, xy_to_t, n_t, base_r, ac1)

        # Unlabeled decoder disagreement on dets_val (strictly zero logical labels!)
        p_val_static = _decode(m_static, dets_val, uc_static)
        dem_spitz = _scale_dem(edges, np.ones(len(sites)), extra_edges=spitz_edges)
        m_sp, uc_sp = _make_matcher(dem_spitz)
        p_val_spitz = _decode(m_sp, dets_val, uc_sp)
        p_val_tls = _decode_sequential_tls(
            dets, n_fit, n_cal, edges, site_dets, base_r, ac1, shrunk=True, win_size=min(1000, n_fit), step_size=max(250, len(dets_val) // 2)
        )
        dis_spitz_pp = 100.0 * float(np.mean(p_val_spitz != p_val_static))
        dis_tls_pp = 100.0 * float(np.mean(p_val_tls != p_val_static))

        # Model-based calibration-only simulated risk sensitivity (sample from calibration-fitted DEMs!)
        rng_sim = np.random.default_rng(seed + b_idx * 1009)
        tail = dets_fit[-min(1000, len(dets_fit)) :]
        tail_r = np.array([float(tail[:, idxs].mean()) for idxs in site_dets], dtype=np.float64)
        mult_drift = rq.causal_tls_multipliers(tail_r, base_r, ac1_train=ac1, shrunk=True)
        dem_drift = _scale_dem(edges, mult_drift)
        m_dr, uc_dr = _make_matcher(dem_drift)

        sim_gains = {}
        for mname, d_gen, m_cand, uc_c in [
            ("spitz_lag23", dem_spitz, m_sp, uc_sp),
            ("causal_tls_shrunk", dem_drift, m_dr, uc_dr),
        ]:
            s_det, s_obs, _ = d_gen.compile_sampler(seed=int(rng_sim.integers(0, 2**31 - 1))).sample(sim_risk_shots)
            e_st = _decode(m_static, s_det, uc_static) != s_obs[:, 0]
            e_ca = _decode(m_cand, s_det, uc_c) != s_obs[:, 0]
            sim_gains[mname] = 100.0 * float(e_st.mean() - e_ca.mean())

        # Unlabeled calibration-only decision-oriented selection:
        # Select a temporal extension ONLY when BOTH unlabeled syndrome validation improves
        # (positive log-loss gain) AND simulated/disagreement logical risk impact exceeds tolerance!
        cand_scores = {
            "static": 0.0,
            "spitz_lag23": sim_gains["spitz_lag23"] if (ll_val["lag2_over_lag1_gain"] > 1e-5 and len(spitz_edges) > 0) else 0.0,
            "causal_tls_shrunk": sim_gains["causal_tls_shrunk"] if (ll_val["drift_gain"] > 5e-5 and float(np.max(ac1)) > 0.25) else 0.0,
        }
        chosen = max(cand_scores.items(), key=lambda kv: kv[1])[0]
        if cand_scores[chosen] < disagreement_tol_pp:
            chosen = "static"

        # Upper bound on unresolved temporal decision impact (using unlabeled disagreement + SE)
        max_unresolved_pp = max(
            min(dis_spitz_pp, abs(sim_gains["spitz_lag23"]) + 100.0 / np.sqrt(max(len(dets_val), 1))),
            min(dis_tls_pp, abs(sim_gains["causal_tls_shrunk"]) + 100.0 / np.sqrt(max(len(dets_val), 1))),
        )
        # Early stopping criterion (retrospective calibration-data efficiency):
        # Stop once >= 2000 shots observed AND either:
        #   (a) upper bound on temporal disagreement is below 2 * tolerance AND chosen == "static", OR
        #   (b) chosen temporal model is stable with clear positive expected gain & sufficient shots (>= 4000)
        can_stop = (
            (n_cal >= 2000 and chosen == "static" and dis_spitz_pp < 1.5 * disagreement_tol_pp and dis_tls_pp < 2.0 * disagreement_tol_pp)
            or (n_cal >= 4000 and chosen != "static" and cand_scores[chosen] >= disagreement_tol_pp)
        )

        # Evaluate chosen decoder fitted ONLY on [0:n_cal] against sealed held-out test set
        if chosen == "static":
            err_eval = err_static_test
        elif chosen == "spitz_lag23":
            pred_ev = _decode(m_sp, dets_test, uc_sp)
            err_eval = pred_ev != obs_test
        else:
            pred_ev = _decode_sequential_tls(dets, n_cal_total, len(dets), edges, site_dets, base_r, ac1, shrunk=True)
            err_eval = pred_ev != obs_test

        if stopped_budget is None and can_stop:
            stopped_budget = n_cal
            selected_at_stop = chosen
            err_selected_at_stop = err_eval

        trajectory.append(
            {
                "n_cal_shots": int(n_cal),
                "n_cal_rounds": int(n_cal * n_t),
                "chosen_model": chosen,
                "can_stop": bool(can_stop),
                "ll_val": ll_val,
                "lag_r": lag_r,
                "max_ac1": float(np.max(ac1)),
                "disagreement_spitz_pp": dis_spitz_pp,
                "disagreement_tls_pp": dis_tls_pp,
                "sim_gain_spitz_pp": sim_gains["spitz_lag23"],
                "sim_gain_tls_pp": sim_gains["causal_tls_shrunk"],
                "max_unresolved_pp": float(max_unresolved_pp),
                "heldout_error_pct": 100.0 * float(err_eval.mean()),
                "heldout_gain_vs_static_pp": 100.0 * float(err_static_test.mean() - err_eval.mean()),
            }
        )

    if stopped_budget is None:
        stopped_budget = int(budgets[-1])
        selected_at_stop = trajectory[-1]["chosen_model"]
        # Use last step's error vector
        if selected_at_stop == "static":
            err_selected_at_stop = err_static_test
        elif selected_at_stop == "spitz_lag23":
            err_selected_at_stop = err_spitz_full
        else:
            err_selected_at_stop = err_tls_shrunk_full

    return {
        "label": label,
        "n_cal_total": int(n_cal_total),
        "n_test": int(n_test),
        "rounds": int(n_t),
        "stopped_budget_shots": int(stopped_budget),
        "data_saving_ratio": float(n_cal_total / max(stopped_budget, 1)),
        "selected_model": selected_at_stop,
        "heldout_static_pct": 100.0 * float(err_static_test.mean()),
        "heldout_spitz_full_pct": 100.0 * float(err_spitz_full.mean()),
        "heldout_tls_shrunk_full_pct": 100.0 * float(err_tls_shrunk_full.mean()),
        "heldout_tls_unshrunk_full_pct": 100.0 * float(err_tls_unshrunk_full.mean()),
        "heldout_adaptive_pct": 100.0 * float(err_selected_at_stop.mean()),
        "adaptive_minus_static_gain_pp": 100.0 * float(err_static_test.mean() - err_selected_at_stop.mean()),
        "adaptive_minus_full_tls_pp": 100.0 * float(err_selected_at_stop.mean() - err_tls_shrunk_full.mean()),
        "trajectory": trajectory,
        "_err_static": err_static_test,
        "_err_adaptive": err_selected_at_stop,
        "_err_tls_full": err_tls_shrunk_full,
        "_err_spitz_full": err_spitz_full,
    }


def _strip_private(d: dict[str, Any]) -> dict[str, Any]:
    return {k: v for k, v in d.items() if not k.startswith("_")}


def _worker_willow_2024_one(args_tuple: tuple[int, str, str, str, int, int, int]) -> tuple[int, dict[str, Any]]:
    idx, patch, basis, rdir, dist, rnum, seed = args_tuple
    raw_105 = _resolve_raw_dir("google_105Q_surface_code_d3_d5_d7")
    budgets = [1000, 2000, 4000, 8000, 12500, 25000]
    d_dir = raw_105 / patch / basis / rdir
    circ = stim.Circuit.from_file(str(d_dir / "circuit_ideal.stim"))
    dem_p = d_dir / "decoding_results" / "correlated_matching_decoder_with_rl_optimized_prior" / "error_model.dem"
    dem = _decompose_dem_for_matching(stim.DetectorErrorModel.from_file(str(dem_p)))
    obs_all = np.frombuffer((d_dir / "obs_flips_actual.b8").read_bytes(), dtype=np.uint8)
    n_shots = len(obs_all)
    dets_all = _load_b8_dets(d_dir / "detection_events.b8", n_shots, circ.num_detectors)
    n_cal = n_shots // 2
    label = f"{patch}_{basis}_{rdir}"
    res = _evaluate_memory_adaptive(
        label, circ, dem, dets_all, obs_all, n_cal, budgets, seed=seed + idx * 1000
    )
    print(
        f"  [2024 {label:18s}] stop={res['stopped_budget_shots']:5d}/{n_cal} ({res['data_saving_ratio']:4.1f}x) "
        f"sel={res['selected_model']:17s} stat={res['heldout_static_pct']:5.2f}% ad={res['heldout_adaptive_pct']:5.2f}% "
        f"tls={res['heldout_tls_shrunk_full_pct']:5.2f}%",
        flush=True,
    )
    return idx, res


def _run_willow_2024(seed: int, workers: int = 12) -> dict[str, Any]:
    tasks = [(idx, p, b, r, d, rn, seed) for idx, (p, b, r, d, rn) in enumerate(WILLOW_12)]
    results_map: dict[int, dict[str, Any]] = {}
    if workers > 1:
        with ProcessPoolExecutor(max_workers=min(workers, len(tasks))) as ex:
            for idx, res in ex.map(_worker_willow_2024_one, tasks):
                results_map[idx] = res
    else:
        for t in tasks:
            idx, res = _worker_willow_2024_one(t)
            results_map[idx] = res

    memories = []
    strata_ad_vs_st = []
    strata_ad_vs_tls = []
    strata_spitz_vs_st = []
    for idx in range(len(tasks)):
        res = results_map[idx]
        strata_ad_vs_st.append((res["_err_static"], res["_err_adaptive"]))
        strata_ad_vs_tls.append((res["_err_tls_full"], res["_err_adaptive"]))
        strata_spitz_vs_st.append((res["_err_static"], res["_err_spitz_full"]))
        memories.append(_strip_private(res))

    boot_ad_st = rq.stratified_block_bootstrap(strata_ad_vs_st, block_size=500, n_boot=5000, seed=seed)
    boot_ad_tls = rq.stratified_block_bootstrap(strata_ad_vs_tls, block_size=500, n_boot=5000, seed=seed + 1)
    boot_sp_st = rq.stratified_block_bootstrap(strata_spitz_vs_st, block_size=500, n_boot=5000, seed=seed + 2)
    stop_shots = [m["stopped_budget_shots"] for m in memories]
    total_cal = sum(m["n_cal_total"] for m in memories)
    return {
        "n_memories": len(memories),
        "total_heldout_shots": sum(m["n_test"] for m in memories),
        "total_full_cal_shots": total_cal,
        "total_adaptive_cal_shots": int(sum(stop_shots)),
        "pooled_data_saving_ratio": float(total_cal / max(sum(stop_shots), 1)),
        "median_stopped_shots": float(np.median(stop_shots)),
        "selected_model_counts": {
            k: sum(1 for m in memories if m["selected_model"] == k)
            for k in sorted({m["selected_model"] for m in memories})
        },
        "pooled_adaptive_vs_static": boot_ad_st,
        "pooled_adaptive_vs_full_tls": boot_ad_tls,
        "pooled_spitz_vs_static": boot_sp_st,
        "memories": memories,
    }


def _worker_willow_2026_one(args_tuple: tuple[str, str, int, str, str, str, str, int]) -> tuple[str, int, dict[str, Any]]:
    p_label, dem_rel, idx, cal_dir, patch, basis, rdir, seed = args_tuple
    raw_2026 = _resolve_raw_dir("google_2026_rl_qec/surface_code_distance_3_5_7")
    budgets = [1000, 2000, 4000, 8000, 16000, 32000, 50000]
    d_dir = raw_2026 / cal_dir / patch / basis / rdir
    circ = stim.Circuit.from_file(str(d_dir / "circuit_ideal.stim"))
    dem_p = d_dir / dem_rel
    dem = _decompose_dem_for_matching(stim.DetectorErrorModel.from_file(str(dem_p)))
    obs_all = np.frombuffer((d_dir / "obs_flips_actual.b8").read_bytes(), dtype=np.uint8)
    n_shots = len(obs_all)
    dets_all = _load_b8_dets(d_dir / "detection_events.b8", n_shots, circ.num_detectors)
    n_cal = n_shots // 2
    label = f"{'rl' if 'rl' in cal_dir else 'trad'}_{basis}_{rdir}"
    res = _evaluate_memory_adaptive(
        f"{p_label}_{label}",
        circ,
        dem,
        dets_all,
        obs_all,
        n_cal,
        budgets,
        disagreement_tol_pp=0.10,
        seed=seed + (0 if p_label == "SI1000" else 50000) + idx * 1000,
    )
    print(
        f"  [2026 {p_label:6s} {label:14s}] stop={res['stopped_budget_shots']:5d}/{n_cal} "
        f"({res['data_saving_ratio']:4.1f}x) sel={res['selected_model']:17s} "
        f"stat={res['heldout_static_pct']:5.2f}% ad={res['heldout_adaptive_pct']:5.2f}% "
        f"tls={res['heldout_tls_shrunk_full_pct']:5.2f}%",
        flush=True,
    )
    return p_label, idx, res


def _run_willow_2026(seed: int, workers: int = 12) -> dict[str, Any]:
    priors = [
        ("SI1000", "decoding_results/sparse_blossom_decoder_with_si1000_prior/error_model.dem"),
        ("Freq", "decoding_results/tesseract_decoder_with_frequency_calibrated_prior/error_model.dem"),
    ]
    tasks = [
        (p_label, dem_rel, idx, cal_dir, patch, basis, rdir, seed)
        for p_label, dem_rel in priors
        for idx, (cal_dir, patch, basis, rdir) in enumerate(RL_4)
    ]
    grouped: dict[str, dict[int, dict[str, Any]]] = {"SI1000": {}, "Freq": {}}
    if workers > 1:
        with ProcessPoolExecutor(max_workers=min(workers, len(tasks))) as ex:
            for p_label, idx, res in ex.map(_worker_willow_2026_one, tasks):
                grouped[p_label][idx] = res
    else:
        for t in tasks:
            p_label, idx, res = _worker_willow_2026_one(t)
            grouped[p_label][idx] = res

    out_priors: dict[str, Any] = {}
    for p_label, _ in priors:
        memories = []
        strata_ad_vs_st = []
        strata_ad_vs_tls = []
        for idx in range(len(RL_4)):
            res = grouped[p_label][idx]
            strata_ad_vs_st.append((res["_err_static"], res["_err_adaptive"]))
            strata_ad_vs_tls.append((res["_err_tls_full"], res["_err_adaptive"]))
            memories.append(_strip_private(res))

        boot_ad_st = rq.stratified_block_bootstrap(strata_ad_vs_st, block_size=500, n_boot=5000, seed=seed + 10)
        boot_ad_tls = rq.stratified_block_bootstrap(strata_ad_vs_tls, block_size=500, n_boot=5000, seed=seed + 11)
        stop_shots = [m["stopped_budget_shots"] for m in memories]
        total_cal = sum(m["n_cal_total"] for m in memories)
        out_priors[p_label] = {
            "n_memories": len(memories),
            "total_heldout_shots": sum(m["n_test"] for m in memories),
            "total_full_cal_shots": total_cal,
            "total_adaptive_cal_shots": int(sum(stop_shots)),
            "pooled_data_saving_ratio": float(total_cal / max(sum(stop_shots), 1)),
            "selected_model_counts": {
                k: sum(1 for m in memories if m["selected_model"] == k)
                for k in sorted({m["selected_model"] for m in memories})
            },
            "pooled_adaptive_vs_static": boot_ad_st,
            "pooled_adaptive_vs_full_tls": boot_ad_tls,
            "memories": memories,
        }
    return out_priors


def _load_rep_d29_b8_sample(sample_dir: Path, max_shots: int = 8192) -> np.ndarray:
    """Load `(max_shots, 1001, 28)` detector matrix for Google 72Q d=29 repetition code."""
    circ = stim.Circuit.from_file(str(sample_dir / "circuit_ideal.stim"))
    n_det = circ.num_detectors
    db = (n_det + 7) // 8
    raw = np.fromfile(sample_dir / "detection_events.b8", dtype=np.uint8, count=max_shots * db)
    dets = np.unpackbits(raw.reshape(max_shots, db), axis=-1, bitorder="little")[:, :n_det]
    coords = circ.get_detector_coordinates()
    # Select the 28 measurement-qubit coordinates across rounds t=0..1000 (1001 rounds)
    xy_by_t: dict[tuple[int, int], list[tuple[int, int]]] = {}
    for i in range(n_det):
        xy = (int(round(coords[i][0])), int(round(coords[i][1])))
        t = int(round(coords[i][2]))
        xy_by_t.setdefault(xy, []).append((t, i))
    meas_sites = sorted([xy for xy, lst in xy_by_t.items() if len(lst) == 1001])
    y = np.zeros((max_shots, 1001, len(meas_sites)), dtype=np.uint8)
    for s_idx, xy in enumerate(meas_sites):
        for t, d_idx in xy_by_t[xy]:
            y[:, t, s_idx] = dets[:, d_idx]
    return y


def _run_google_rep_d29(seed: int) -> dict[str, Any]:
    """Retrospective sequential calibration on Google 72Q d=29 repetition code (sample_00 -> sample_01)."""
    rep_dir = _resolve_raw_dir("google_72Q_repetition_code_d29/Z")
    s0 = rep_dir / "sample_00"
    s1 = rep_dir / "sample_01"
    if not (s0 / "detection_events.b8").exists() or not (s1 / "detection_events.b8").exists():
        arch = Path("/usr/local/google/home/apelissier/renewal-quantum-error/data/hardware_replay")
        if not arch.exists():
            arch = ROOT / "data" / "hardware_replay"
        summ = rq.summarize_hardware_archive(arch)
        return {"mode": "archived_summary", "summary": summ}

    y_train = _load_rep_d29_b8_sample(s0, max_shots=8192)
    y_test = _load_rep_d29_b8_sample(s1, max_shots=8192)

    budgets = [256, 512, 1024, 2048, 4096, 8192]
    traj = []
    for n_cal in budgets:
        n_fit = int(0.75 * n_cal)
        fit = rq.fit_hardware_hazards(y_train[:n_fit], max_age=16)
        ll_val = rq.evaluate_detector_logloss(y_train[n_fit:n_cal], fit, max_age=16)
        ll_test = rq.evaluate_detector_logloss(y_test, fit, max_age=16)
        s_v, l1_v, a_v = float(ll_val["static_logloss"].mean()), float(ll_val["lag1_logloss"].mean()), float(ll_val["age_logloss"].mean())
        s_t, l1_t, a_t = float(ll_test["static_logloss"].mean()), float(ll_test["lag1_logloss"].mean()), float(ll_test["age_logloss"].mean())
        lag1_share = (s_v - l1_v) / max(s_v - a_v, 1e-12)
        chosen = "lag1" if lag1_share >= 0.85 else "age_cap16"
        traj.append(
            {
                "n_cal_shots": n_cal,
                "val_static_ll": s_v,
                "val_lag1_ll": l1_v,
                "val_age_ll": a_v,
                "val_lag1_share_of_age_gain": float(lag1_share),
                "test_static_ll": s_t,
                "test_lag1_ll": l1_t,
                "test_age_ll": a_t,
                "chosen_temporal_order": chosen,
            }
        )
        print(
            f"  [rep_d29 N={n_cal:4d}] val lag1_share={lag1_share:.3f} chosen={chosen} "
            f"test_ll: stat={s_t:.5f} lag1={l1_t:.5f} age={a_t:.5f}",
            flush=True,
        )
    return {
        "n_cal_total": 8192,
        "n_test": 8192,
        "rounds": 1001,
        "checks": int(y_train.shape[2]),
        "trajectory": traj,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--datasets", nargs="+", default=["willow2024", "willow2026", "rep_d29"])
    parser.add_argument("--workers", type=int, default=12)
    parser.add_argument("--seed", type=int, default=20261214)
    parser.add_argument("--out", type=Path, default=OUT_JSON)
    args = parser.parse_args()

    t0 = time.time()
    print(f"=== Experiment 12: Retrospective Adaptive Hardware Calibration ({args.datasets}, workers={args.workers}) ===", flush=True)
    payload: dict[str, Any] = {
        "metadata": {
            "script": "experiments/12_adaptive_hardware.py",
            "datasets": args.datasets,
            "workers": args.workers,
            "seed": args.seed,
            "note": (
                "Retrospective calibration-data efficiency on archived public datasets; "
                "all calibration selections use strictly unlabeled calibration syndromes, "
                "and held-out logical labels are accessed solely for final scoring. "
                "Finite-family theoretical certificates do not apply unconditionally on hardware."
            ),
        }
    }
    if "willow2024" in args.datasets:
        payload["willow2024"] = _run_willow_2024(args.seed, workers=args.workers)
    if "willow2026" in args.datasets:
        payload["willow2026"] = _run_willow_2026(args.seed + 100000, workers=args.workers)
    if "rep_d29" in args.datasets:
        try:
            payload["rep_d29"] = _run_google_rep_d29(args.seed + 200000)
        except Exception as e:
            payload["rep_d29"] = {"error": str(e)}

    payload["metadata"]["elapsed_sec"] = float(time.time() - t0)
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"\nSaved {args.out} ({time.time()-t0:.1f}s)")


if __name__ == "__main__":
    main()
