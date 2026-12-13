#!/usr/bin/env python3
"""Experiment 09: End-to-end raw Willow superconducting hardware evaluation from
public Google Quantum AI `.b8` archives (Zenodo 10.5281/zenodo.13273331 and
10.5281/zenodo.18896801).

Evaluates sequential file-order out-of-sample splits (first half train -> second half
test; zero access to held-out logical labels during calibration or adaptation; physical
acquisition chronology is not independently established in the public archives):

  - Part A: All 12 full-code 2024 Willow surface-code memories (300,000 held-out shots):
      static uncorrelated/correlated MWPM, Spitz lag-2..3 augmented DEMs, and
      sequential rate tracking using preceding records in file order (shrunk and unshrunk).
  - Part B: All 4 2026 RL-control Willow d=7 memories (200,000 held-out shots):
      sequential rate tracking on SI1000 and frequency-calibrated priors.
  - Part C: Matched 2x2 factorial & joint within-shot 2-state HMM + BeliefMatching
      on the 4 core 2024 Willow memories (32,768 paired shots).
  - Optional ``--forecast``: Held-out interior detector Bernoulli log-loss
      decomposition (static vs. lag-1 vs. lag-2 vs. full elapsed age).

Uses ``renewal_qec.hardware`` (`spitz_lag_edge_prob`, `causal_tls_multipliers`)
and saves outputs to ``data/hardware_joint_temporal/`` and
``results/hardware_joint_temporal.json``.
"""

from __future__ import annotations

import argparse
import json
import multiprocessing
import os
from pathlib import Path
import time

for _ev in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ.setdefault(_ev, "1")

import numpy as np
from scipy.stats import norm, t as student_t
import pymatching
import stim

import renewal_qec as rq

ROOT = Path(__file__).resolve().parents[1]
RAW_105 = ROOT / "data" / "raw" / "google_105Q_surface_code_d3_d5_d7"
RAW_2026 = ROOT / "data" / "raw" / "google_2026_rl_qec" / "surface_code_distance_3_5_7"
OUT_JSON = ROOT / "results" / "hardware_joint_temporal.json"
CACHE_DIR = ROOT / "data" / "hardware_joint_temporal"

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

CORE_4 = [
    ("d5_at_q6_5", "Z", "r50", 5, 50),
    ("d5_at_q6_5", "X", "r50", 5, 50),
    ("d7_at_q6_7", "Z", "r70", 7, 70),
    ("d7_at_q6_7", "X", "r70", 7, 70),
]

RL_4 = [
    ("traditional_calibration", "d7_0+0j", "Z", "r070"),
    ("traditional_calibration", "d7_0+0j", "X", "r070"),
    ("traditional_calibration_and_rl_fine_tuning", "d7_0+0j", "Z", "r070"),
    ("traditional_calibration_and_rl_fine_tuning", "d7_0+0j", "X", "r070"),
]

BLK_SIZE = 500
WIN_SIZE = 1000
BM_SHOTS = 8192
BM_ITERS = 20


def _load_b8_dets(path: Path, n_shots: int, n_det: int) -> np.ndarray:
    db = (n_det + 7) // 8
    raw = np.frombuffer(path.read_bytes(), dtype=np.uint8)
    return np.unpackbits(raw.reshape(n_shots, db), axis=-1, bitorder="little")[:, :n_det]


def _dem_dt_stats(dem: stim.DetectorErrorModel, det_t: np.ndarray) -> dict:
    n_err = 0
    dt_counts: dict[int, int] = {}
    for inst in dem.flattened():
        if inst.type != "error":
            continue
        n_err += 1
        ts = [int(det_t[t.val]) for t in inst.targets_copy() if t.is_relative_detector_id()]
        span = (max(ts) - min(ts)) if ts else 0
        dt_counts[span] = dt_counts.get(span, 0) + 1
    max_dt = max(dt_counts) if dt_counts else 0
    n_ge2 = sum(v for k, v in dt_counts.items() if k >= 2)
    return {"n_error_insts": n_err, "max_dt": max_dt, "n_dt_ge2": n_ge2, "dt_counts": {str(k): v for k, v in sorted(dt_counts.items())}}


def _paired_stats(e_ref: np.ndarray, e_cand: np.ndarray, blk_size: int = BLK_SIZE) -> dict:
    n = len(e_ref)
    rescued = int((e_ref & ~e_cand).sum())
    spoiled = int((~e_ref & e_cand).sum())
    diff_pp = 100.0 * (rescued - spoiled) / float(n)
    disc = rescued + spoiled
    z = (rescued - spoiled) / float(np.sqrt(max(disc, 1)))
    p_mcnemar = float(2.0 * norm.sf(abs(z))) if disc > 0 else 1.0
    nb = n // blk_size
    if nb >= 2:
        bdiff = (
            e_ref[: nb * blk_size].reshape(nb, blk_size).mean(axis=1)
            - e_cand[: nb * blk_size].reshape(nb, blk_size).mean(axis=1)
        )
        hw = float(student_t.ppf(0.975, df=nb - 1) * bdiff.std(ddof=1) / np.sqrt(nb))
        ci_lo = 100.0 * (float(bdiff.mean()) - hw)
        ci_hi = 100.0 * (float(bdiff.mean()) + hw)
    else:
        se = float(np.sqrt(max(disc - (rescued - spoiled) ** 2 / n, 0.0)) / n)
        ci_lo = diff_pp - 196.0 * se
        ci_hi = diff_pp + 196.0 * se
    return {
        "delta_pp": diff_pp,
        "rescued": rescued,
        "spoiled": spoiled,
        "mcnemar_z": z,
        "mcnemar_p": p_mcnemar,
        "block_ci95_lo_pp": ci_lo,
        "block_ci95_hi_pp": ci_hi,
    }


def _rate_dict(err: np.ndarray) -> dict:
    n = len(err)
    k = int(err.sum())
    r = k / float(n)
    se = float(np.sqrt(max(r * (1.0 - r), 1e-12) / n))
    return {"errors": k, "shots": n, "rate": r, "rate_pct": 100.0 * r, "se_pct": 100.0 * se}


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
    return n_det, det_x, det_y, det_t, det_s, t_min, t_max, sites, site_dets, xy_to_t


def _correlation_audit(dets: np.ndarray, n_train: int, sites: list, site_dets: list, xy_to_t: dict, n_t: int, lags=(2, 3, 4, 5, 10)) -> dict:
    within_full: dict[str, dict] = {}
    for k in lags:
        vals = []
        for xy in sites:
            tm = xy_to_t[xy]
            pairs = [(tm[t], tm[t + k]) for t in range(n_t - k) if t in tm and (t + k) in tm]
            if not pairs:
                continue
            ia = np.array([a for a, _ in pairs])
            ib = np.array([b for _, b in pairs])
            a = dets[:, ia].astype(np.float64)
            b = dets[:, ib].astype(np.float64)
            ma, mb = a.mean(), b.mean()
            cov = (a * b).mean() - ma * mb
            denom = np.sqrt(max(ma * (1.0 - ma) * mb * (1.0 - mb), 1e-12))
            vals.append(float(cov / denom))
        within_full[str(k)] = {
            "mean_r": float(np.mean(vals)),
            "median_r": float(np.median(vals)),
            "max_r": float(np.max(vals)),
            "min_r": float(np.min(vals)),
        }

    n_blk_full = len(dets) // BLK_SIZE
    n_blk_tr = n_train // BLK_SIZE
    blk_full = np.column_stack([
        dets[: n_blk_full * BLK_SIZE].reshape(n_blk_full, BLK_SIZE, -1)[:, :, idxs].mean(axis=(1, 2))
        for idxs in site_dets
    ])
    blk_tr = blk_full[:n_blk_tr]

    def _ac1_vec(mat: np.ndarray) -> np.ndarray:
        out = np.zeros(mat.shape[1], dtype=float)
        for s in range(mat.shape[1]):
            x, y = mat[:-1, s], mat[1:, s]
            if x.std() > 1e-12 and y.std() > 1e-12:
                out[s] = float(np.corrcoef(x, y)[0, 1])
        return out

    ac1_tr = _ac1_vec(blk_tr)
    ac1_full = _ac1_vec(blk_full)
    top_s = int(np.argmax(ac1_full))
    return {
        "n_sites": len(sites),
        "within_shot_same_site": within_full,
        "cross_shot_ac1_train": {
            "mean": float(ac1_tr.mean()),
            "median": float(np.median(ac1_tr)),
            "max": float(ac1_tr.max()),
            "n_gt_03": int((ac1_tr > 0.3).sum()),
            "per_site": [float(v) for v in ac1_tr],
        },
        "cross_shot_ac1_full": {
            "mean": float(ac1_full.mean()),
            "median": float(np.median(ac1_full)),
            "max": float(ac1_full.max()),
            "n_gt_03": int((ac1_full > 0.3).sum()),
            "top_site_idx": top_s,
            "top_site_xy": list(sites[top_s]),
            "top_site_block_rates": [float(v) for v in blk_full[:, top_s]],
        },
    }


def _build_spitz_lag_dem(dem: stim.DetectorErrorModel, y_tr: np.ndarray, sites: list, xy_to_t: dict, n_t: int, max_lag: int = 3, min_z: float = 3.0) -> tuple[stim.DetectorErrorModel, int]:
    extra = stim.DetectorErrorModel()
    n_added = 0
    for xy in sites:
        tm = xy_to_t[xy]
        for k in range(2, max_lag + 1):
            pairs = [(tm[t], tm[t + k]) for t in range(n_t - k) if t in tm and (t + k) in tm]
            if not pairs:
                continue
            ia = np.array([a for a, _ in pairs])
            ib = np.array([b for _, b in pairs])
            a = y_tr[:, ia].astype(np.float64)
            b = y_tr[:, ib].astype(np.float64)
            ma, mb = float(a.mean()), float(b.mean())
            cov = float((a * b).mean() - ma * mb)
            se = float(np.sqrt(max(ma * (1.0 - ma) * mb * (1.0 - mb), 1e-12) / a.size))
            if cov / se < min_z:
                continue
            p_est = float(np.clip(rq.spitz_lag_edge_prob(ma, mb, cov), 1e-6, 0.25))
            for da, db_id in pairs:
                extra.append("error", p_est, [stim.target_relative_detector_id(da), stim.target_relative_detector_id(db_id)])
                n_added += 1
    return dem + extra, n_added


def _parse_dem_insts(dem: stim.DetectorErrorModel, det_s: np.ndarray):
    insts = []
    for inst in dem.flattened():
        if inst.type == "error":
            p = float(inst.args_copy()[0])
            tgs = inst.targets_copy()
            ss = sorted({int(det_s[t.val]) for t in tgs if t.is_relative_detector_id()})
            insts.append((p, tgs, ss))
    return insts


def _reweight_dem_by_site_mult(base_insts: list, mult_s: np.ndarray) -> stim.DetectorErrorModel:
    log_m = np.log(np.clip(mult_s, 0.25, 4.0))
    d_b = stim.DetectorErrorModel()
    for p, tgs, ss in base_insts:
        if ss:
            mult = float(np.exp(np.mean(log_m[ss])))
            pn = min(max(p * mult, 1e-9), 0.49)
        else:
            pn = p
        d_b.append("error", pn, tgs)
    return d_b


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


def _fit_2state_burst_hmm(y_tr: np.ndarray, sites: list, xy_to_t: dict, n_t: int) -> list[dict | None]:
    """Moment-matched 2-state latent burst/leakage HMM per stabilizer strictly from train (mean, Cov_2, Cov_3)."""
    params: list[dict | None] = []
    for xy in sites:
        tm = xy_to_t[xy]
        ts = sorted(tm.keys())
        if len(ts) < 6:
            params.append(None)
            continue
        idxs = np.array([tm[t] for t in ts])
        mu = float(y_tr[:, idxs].mean())
        if mu <= 1e-4 or mu >= 0.45:
            params.append(None)
            continue
        covs, zs = {}, {}
        for k in (2, 3):
            pairs = [(tm[t], tm[t + k]) for t in range(n_t - k) if t in tm and (t + k) in tm]
            ia = np.array([a for a, _ in pairs])
            ib = np.array([b for _, b in pairs])
            a = y_tr[:, ia].astype(np.float64)
            b = y_tr[:, ib].astype(np.float64)
            ma, mb = a.mean(), b.mean()
            c = float((a * b).mean() - ma * mb)
            se = float(np.sqrt(max(ma * (1.0 - ma) * mb * (1.0 - mb), 1e-12) / a.size))
            covs[k], zs[k] = c, c / se
        if zs[2] < 3.0 or covs[2] <= 1e-6:
            params.append(None)
            continue
        lam = float(np.clip(covs[3] / covs[2], 0.15, 0.92)) if covs[3] > 0 else 0.35
        v_s = covs[2] / (lam * lam)
        mu1_min = mu + v_s / max(mu * 0.85, 1e-4)
        mu1 = float(np.clip(max(3.0 * mu, mu1_min + 0.02, 0.25), mu1_min + 1e-4, 0.49))
        d1 = mu1 - mu
        d0 = v_s / d1
        if d0 >= 0.9 * mu:
            params.append(None)
            continue
        mu0 = mu - d0
        pi1 = d0 / (d0 + d1)
        params.append({
            "mu": mu, "mu0": mu0, "mu1": mu1, "pi1": pi1, "lam": lam,
            "alpha": pi1 * (1.0 - lam), "beta": (1.0 - pi1) * (1.0 - lam),
        })
    return params


def _cavity_burst_multipliers(y_batch: np.ndarray, params: list[dict | None], sites: list, xy_to_t: dict, n_t: int) -> np.ndarray:
    """Leave-[t-1, t, t+1]-out 2-state HMM cavity rate multiplier."""
    n_shots, n_det = y_batch.shape
    mult = np.ones((n_shots, n_det), dtype=np.float32)
    for xy, prm in zip(sites, params):
        if prm is None:
            continue
        tm = xy_to_t[xy]
        ts = sorted(tm.keys())
        L = len(ts)
        idxs = np.array([tm[t] for t in ts])
        ys = y_batch[:, idxs]
        mu, mu0, mu1 = prm["mu"], prm["mu0"], prm["mu1"]
        a, b, pi1 = prm["alpha"], prm["beta"], prm["pi1"]
        T = np.array([[1.0 - a, a], [b, 1.0 - b]], dtype=np.float64)
        T2 = T @ T
        em = np.empty((n_shots, L, 2), dtype=np.float64)
        em[:, :, 0] = np.where(ys == 1, mu0, 1.0 - mu0)
        em[:, :, 1] = np.where(ys == 1, mu1, 1.0 - mu1)

        fwd = np.empty((n_shots, L, 2), dtype=np.float64)
        p_cur = np.broadcast_to(np.array([1.0 - pi1, pi1]), (n_shots, 2)).copy()
        for i in range(L):
            if i > 0:
                p_cur = p_cur @ T
            p_cur = p_cur * em[:, i, :]
            p_cur /= np.maximum(p_cur.sum(axis=1, keepdims=True), 1e-300)
            fwd[:, i, :] = p_cur

        bwd = np.empty((n_shots, L, 2), dtype=np.float64)
        q_cur = np.ones((n_shots, 2), dtype=np.float64)
        for i in range(L - 1, -1, -1):
            q_em = q_cur * em[:, i, :]
            q_em /= np.maximum(q_em.sum(axis=1, keepdims=True), 1e-300)
            bwd[:, i, :] = q_em
            q_cur = q_em @ T.T

        prior = np.array([1.0 - pi1, pi1], dtype=np.float64)
        for i in range(L):
            left = (fwd[:, i - 2, :] @ T2) if i >= 2 else np.broadcast_to(prior, (n_shots, 2))
            right = (bwd[:, i + 2, :] @ T2.T) if (i + 2) < L else np.ones((n_shots, 2))
            post = left * right
            p1 = post[:, 1] / np.maximum(post.sum(axis=1), 1e-300)
            rate_hat = (1.0 - p1) * mu0 + p1 * mu1
            mult[:, idxs[i]] = np.clip(rate_hat / mu, 0.6, 3.0).astype(np.float32)
    return mult


def eval_willow_elapsed_age_forecasting(fdir: Path) -> dict:
    """Compute held-out interior detector Bernoulli log-loss (static, lag-1, lag-2, full age)."""
    circ = stim.Circuit.from_file(str(fdir / "circuit_ideal.stim"))
    obs = np.frombuffer((fdir / "obs_flips_actual.b8").read_bytes(), dtype=np.uint8)
    n_shots = len(obs)
    n_det, _, _, det_t, det_s, t_min, t_max, sites, _, _ = _extract_site_geometry(circ)
    n_t = t_max - t_min + 1
    dets = _load_b8_dets(fdir / "detection_events.b8", n_shots, n_det)

    grid_det = np.full((n_t, len(sites)), -1, dtype=int)
    for d_i in range(n_det):
        grid_det[det_t[d_i] - t_min, det_s[d_i]] = d_i
    full_sites = np.where(np.all(grid_det[1:-1] >= 0, axis=0))[0]
    y_grid = np.zeros((n_shots, n_t, len(full_sites)), dtype=np.uint8)
    for si, s in enumerate(full_sites):
        for t in range(n_t):
            di = grid_det[t, s]
            if di >= 0:
                y_grid[:, t, si] = dets[:, di]

    def _age_bins(y: np.ndarray) -> np.ndarray:
        n_s, tt, ns = y.shape
        out = np.full((n_s, tt, ns), 7, dtype=np.uint8)
        age = np.full((n_s, ns), 7, dtype=np.uint8)
        for t in range(tt):
            out[:, t] = age
            fired = y[:, t] != 0
            age = np.where(fired, 0, np.minimum(age + 1, 7)).astype(np.uint8)
        return out

    n_train = n_shots // 2
    y_tr, y_te = y_grid[:n_train], y_grid[n_train:]
    t_int = n_t - 2
    phase_t = np.zeros(n_t, dtype=int)
    phase_t[1:-1] = (np.arange(t_int) * 4 // t_int) * 2 + (np.arange(1, n_t - 1) % 2)
    site_idx = np.arange(len(full_sites))

    hit = np.zeros((8, len(full_sites), 8), dtype=float)
    tot = np.zeros_like(hit)
    for lo in range(0, n_train, 512):
        yb = y_tr[lo : lo + 512]
        ab = _age_bins(yb)[:, 1:-1]
        cells = ((phase_t[None, 1:-1, None] * len(full_sites) + site_idx) * 8 + ab).ravel()
        tot += np.bincount(cells, minlength=hit.size).reshape(hit.shape)
        hit += np.bincount(cells, weights=yb[:, 1:-1].ravel(), minlength=hit.size).reshape(hit.shape)
    base = (hit.sum(axis=-1) + 0.5) / (tot.sum(axis=-1) + 1.0)
    hazard = (hit + 32.0 * base[:, :, None]) / (tot + 32.0)
    hazard_l1 = (np.stack([hit[:, :, 0], hit[:, :, 1:].sum(axis=-1)], axis=-1) + 32.0 * base[:, :, None]) / (
        np.stack([tot[:, :, 0], tot[:, :, 1:].sum(axis=-1)], axis=-1) + 32.0
    )
    hazard_l2 = (np.stack([hit[:, :, 0], hit[:, :, 1], hit[:, :, 2:].sum(axis=-1)], axis=-1) + 32.0 * base[:, :, None]) / (
        np.stack([tot[:, :, 0], tot[:, :, 1], tot[:, :, 2:].sum(axis=-1)], axis=-1) + 32.0
    )

    n_test = len(y_te)
    ll_s, ll_1, ll_2, ll_a = (np.empty(n_test) for _ in range(4))
    q0 = base[phase_t[1:-1, None], site_idx]
    for lo in range(0, n_test, 512):
        hi = min(n_test, lo + 512)
        yb = y_te[lo:hi]
        obs_b = yb[:, 1:-1]
        ab = _age_bins(yb)[:, 1:-1]
        qa = hazard[phase_t[None, 1:-1, None], site_idx, ab]
        q1 = hazard_l1[phase_t[None, 1:-1, None], site_idx, (ab != 0).astype(np.uint8)]
        q2 = hazard_l2[phase_t[None, 1:-1, None], site_idx, np.minimum(ab, 2)]
        ll_s[lo:hi] = -np.where(obs_b, np.log(q0), np.log1p(-q0)).mean(axis=(1, 2))
        ll_1[lo:hi] = -np.where(obs_b, np.log(q1), np.log1p(-q1)).mean(axis=(1, 2))
        ll_2[lo:hi] = -np.where(obs_b, np.log(q2), np.log1p(-q2)).mean(axis=(1, 2))
        ll_a[lo:hi] = -np.where(obs_b, np.log(qa), np.log1p(-qa)).mean(axis=(1, 2))
    tot_gain = float((ll_s - ll_a).mean())
    return {
        "static_logloss": float(ll_s.mean()),
        "lag1_logloss": float(ll_1.mean()),
        "lag2_logloss": float(ll_2.mean()),
        "age_logloss": float(ll_a.mean()),
        "total_gain_nats": tot_gain,
        "lag1_share": float((ll_s - ll_1).mean()) / max(tot_gain, 1e-12),
    }


def _run_willow_105_memory(args_tuple: tuple) -> dict:
    raw_105, patch, basis, rtag, dist, rounds = args_tuple
    key = f"{patch}_{basis}_{rtag}"
    cache_p = CACHE_DIR / f"A_{key}.json"
    if cache_p.exists():
        return json.loads(cache_p.read_text())

    t0 = time.time()
    fdir = Path(raw_105) / patch / basis / rtag
    cm_dir = fdir / "decoding_results" / "correlated_matching_decoder_with_rl_optimized_prior"
    circ = stim.Circuit.from_file(str(fdir / "circuit_ideal.stim"))
    dem = stim.DetectorErrorModel.from_file(str(cm_dir / "error_model.dem"))
    obs = np.frombuffer((fdir / "obs_flips_actual.b8").read_bytes(), dtype=np.uint8)
    pub = np.frombuffer((cm_dir / "obs_flips_predicted.b8").read_bytes(), dtype=np.uint8)
    n_shots = len(obs)
    n_train = n_shots // 2
    n_test = n_shots - n_train
    n_det, _, _, det_t, det_s, t_min, t_max, sites, site_dets, xy_to_t = _extract_site_geometry(circ)
    n_t = t_max - t_min + 1
    dets = _load_b8_dets(fdir / "detection_events.b8", n_shots, n_det)

    y_tr, y_te, o_te, p_te = dets[:n_train], dets[n_train:], obs[n_train:], pub[n_train:]
    dt_stats = _dem_dt_stats(dem, det_t)
    corr = _correlation_audit(dets, n_train, sites, site_dets, xy_to_t, n_t)
    ac1_tr = np.array(corr["cross_shot_ac1_train"]["per_site"], dtype=float)
    base_rate = np.maximum(np.array([y_tr[:, idxs].mean() for idxs in site_dets], dtype=float), 1e-4)
    base_insts = _parse_dem_insts(dem, det_s)

    e_unc = pymatching.Matching.from_detector_error_model(dem).decode_batch(y_te)[:, 0] != o_te
    e_cor = pymatching.Matching.from_detector_error_model(dem, enable_correlations=True).decode_batch(y_te, enable_correlations=True)[:, 0] != o_te
    e_pub = p_te != o_te

    dem_lag, n_lag_edges = _build_spitz_lag_dem(dem, y_tr, sites, xy_to_t, n_t, max_lag=3, min_z=3.0)
    e_lag_u = pymatching.Matching.from_detector_error_model(dem_lag).decode_batch(y_te)[:, 0] != o_te
    e_lag_c = pymatching.Matching.from_detector_error_model(dem_lag, enable_correlations=True).decode_batch(y_te, enable_correlations=True)[:, 0] != o_te

    pr_sh_c = np.empty(n_test, dtype=np.uint8)
    pr_sh_u = np.empty(n_test, dtype=np.uint8)
    pr_un_c = np.empty(n_test, dtype=np.uint8)
    for b in range(0, n_test, BLK_SIZE):
        g_start = n_train + b
        b_end = min(b + BLK_SIZE, n_test)
        hist = dets[g_start - WIN_SIZE : g_start]
        cur_rate = np.array([hist[:, idxs].mean() for idxs in site_dets], dtype=float)
        mult_sh = rq.causal_tls_multipliers(cur_rate, base_rate, ac1_train=ac1_tr, shrunk=True)
        mult_un = rq.causal_tls_multipliers(cur_rate, base_rate, shrunk=False)
        d_sh = _reweight_dem_by_site_mult(base_insts, mult_sh)
        pr_sh_c[b:b_end] = pymatching.Matching.from_detector_error_model(d_sh, enable_correlations=True).decode_batch(y_te[b:b_end], enable_correlations=True)[:, 0]
        pr_sh_u[b:b_end] = pymatching.Matching.from_detector_error_model(d_sh).decode_batch(y_te[b:b_end])[:, 0]
        d_un = _reweight_dem_by_site_mult(base_insts, mult_un)
        pr_un_c[b:b_end] = pymatching.Matching.from_detector_error_model(d_un, enable_correlations=True).decode_batch(y_te[b:b_end], enable_correlations=True)[:, 0]

    e_sh_c, e_sh_u, e_un_c = pr_sh_c != o_te, pr_sh_u != o_te, pr_un_c != o_te
    CACHE_DIR.mkdir(parents=True, exist_ok=True)
    np.savez_compressed(
        CACHE_DIR / f"A_{key}_errs.npz",
        e_unc=e_unc.astype(np.uint8), e_cor=e_cor.astype(np.uint8), e_pub=e_pub.astype(np.uint8),
        e_lag_u=e_lag_u.astype(np.uint8), e_lag_c=e_lag_c.astype(np.uint8),
        e_sh_c=e_sh_c.astype(np.uint8), e_sh_u=e_sh_u.astype(np.uint8), e_un_c=e_un_c.astype(np.uint8),
    )

    corr_out = dict(corr)
    corr_out["cross_shot_ac1_train"] = {k: v for k, v in corr["cross_shot_ac1_train"].items() if k != "per_site"}
    if key != "d7_at_q6_7_X_r70":
        corr_out["cross_shot_ac1_full"] = {k: v for k, v in corr["cross_shot_ac1_full"].items() if k != "top_site_block_rates"}
    rec = {
        "key": key, "patch": patch, "basis": basis, "rtag": rtag, "distance": dist, "rounds": rounds,
        "n_detectors": n_det, "n_shots_total": n_shots, "n_train": n_train, "n_test": n_test,
        "n_heldout_detector_decisions": int(n_test * n_det), "dem_dt_stats": dt_stats,
        "correlations": corr_out, "n_spitz_lag2_3_edges": n_lag_edges,
        "rates": {
            "static_uncorr": _rate_dict(e_unc), "static_corr": _rate_dict(e_cor), "pub_corr_rl": _rate_dict(e_pub),
            "static_lag2_3_uncorr": _rate_dict(e_lag_u), "static_lag2_3_corr": _rate_dict(e_lag_c),
            "causal_tls_shrunk_corr": _rate_dict(e_sh_c), "causal_tls_unshrunk_corr": _rate_dict(e_un_c),
            "causal_tls_shrunk_uncorr": _rate_dict(e_sh_u),
        },
        "contrasts_vs_static_corr": {
            "static_lag2_3_corr": _paired_stats(e_cor, e_lag_c),
            "causal_tls_shrunk_corr": _paired_stats(e_cor, e_sh_c),
            "causal_tls_unshrunk_corr": _paired_stats(e_cor, e_un_c),
            "pub_corr_rl": _paired_stats(e_cor, e_pub),
        },
        "elapsed_s": float(time.time() - t0),
    }
    cache_p.write_text(json.dumps(rec, indent=2) + "\n")
    return rec


def _run_2026_rl_memory(args_tuple: tuple) -> dict:
    raw_2026, cal_mode, patch, basis, rtag = args_tuple
    short = "trad" if cal_mode == "traditional_calibration" else "rl"
    key = f"{short}_{patch}_{basis}_{rtag}"
    cache_p = CACHE_DIR / f"B_{key}.json"
    if cache_p.exists():
        return json.loads(cache_p.read_text())

    t0 = time.time()
    fdir = Path(raw_2026) / cal_mode / patch / basis / rtag
    if not (fdir / "detection_events.b8").exists():
        return {"key": key, "missing": True}
    circ = stim.Circuit.from_file(str(fdir / "circuit_ideal.stim"))
    obs = np.frombuffer((fdir / "obs_flips_actual.b8").read_bytes(), dtype=np.uint8)
    n_shots = len(obs)
    n_train = n_shots // 2
    n_test = n_shots - n_train
    n_det, _, _, det_t, det_s, t_min, t_max, sites, site_dets, xy_to_t = _extract_site_geometry(circ)
    dets = _load_b8_dets(fdir / "detection_events.b8", n_shots, n_det)
    y_tr, y_te, o_te = dets[:n_train], dets[n_train:], obs[n_train:]
    corr = _correlation_audit(dets, n_train, sites, site_dets, xy_to_t, t_max - t_min + 1)
    ac1_tr = np.array(corr["cross_shot_ac1_train"]["per_site"], dtype=float)
    base_rate = np.maximum(np.array([y_tr[:, idxs].mean() for idxs in site_dets], dtype=float), 1e-4)

    dr = fdir / "decoding_results"
    prior_results = {}
    for pname, rel in [
        ("si1000", "sparse_blossom_decoder_with_si1000_prior/error_model.dem"),
        ("freq_cal", "tesseract_decoder_with_frequency_calibrated_prior/error_model.dem"),
    ]:
        dpath = dr / rel
        if not dpath.exists():
            continue
        dem = _decompose_dem_for_matching(stim.DetectorErrorModel.from_file(str(dpath)))
        try:
            m_cor = pymatching.Matching.from_detector_error_model(dem, enable_correlations=True)
            use_corr = True
        except Exception:
            m_cor = pymatching.Matching.from_detector_error_model(dem)
            use_corr = False
        e_cor = (m_cor.decode_batch(y_te, enable_correlations=True)[:, 0] if use_corr else m_cor.decode_batch(y_te)[:, 0]) != o_te
        base_insts = _parse_dem_insts(dem, det_s)
        pr_sh = np.empty(n_test, dtype=np.uint8)
        pr_un = np.empty(n_test, dtype=np.uint8)
        for b in range(0, n_test, BLK_SIZE):
            g_start = n_train + b
            b_end = min(b + BLK_SIZE, n_test)
            cur_rate = np.array([dets[g_start - WIN_SIZE : g_start, idxs].mean() for idxs in site_dets], dtype=float)
            m_sh = pymatching.Matching.from_detector_error_model(
                _reweight_dem_by_site_mult(base_insts, rq.causal_tls_multipliers(cur_rate, base_rate, ac1_train=ac1_tr, shrunk=True)),
                enable_correlations=use_corr,
            )
            m_un = pymatching.Matching.from_detector_error_model(
                _reweight_dem_by_site_mult(base_insts, rq.causal_tls_multipliers(cur_rate, base_rate, shrunk=False)),
                enable_correlations=use_corr,
            )
            pr_sh[b:b_end] = m_sh.decode_batch(y_te[b:b_end], enable_correlations=use_corr)[:, 0] if use_corr else m_sh.decode_batch(y_te[b:b_end])[:, 0]
            pr_un[b:b_end] = m_un.decode_batch(y_te[b:b_end], enable_correlations=use_corr)[:, 0] if use_corr else m_un.decode_batch(y_te[b:b_end])[:, 0]
        e_sh, e_un = pr_sh != o_te, pr_un != o_te
        CACHE_DIR.mkdir(parents=True, exist_ok=True)
        np.savez_compressed(CACHE_DIR / f"B_{key}_{pname}_errs.npz", e_cor=e_cor.astype(np.uint8), e_sh=e_sh.astype(np.uint8), e_un=e_un.astype(np.uint8))
        prior_results[pname] = {
            "static": _rate_dict(e_cor),
            "causal_tls_shrunk": _rate_dict(e_sh),
            "causal_tls_unshrunk": _rate_dict(e_un),
            "shrunk_vs_static": _paired_stats(e_cor, e_sh),
            "unshrunk_vs_static": _paired_stats(e_cor, e_un),
        }

    rec = {"key": key, "cal_mode": cal_mode, "patch": patch, "basis": basis, "rtag": rtag, "n_test": n_test, "priors": prior_results, "elapsed_s": float(time.time() - t0)}
    cache_p.write_text(json.dumps(rec, indent=2) + "\n")
    return rec


def _run_part_c_chunk(job: tuple) -> str:
    from beliefmatching import BeliefMatching

    raw_105, patch, basis, rtag, chunk_idx, blk_start, blk_len = job
    key = f"{patch}_{basis}_{rtag}"
    out_p = CACHE_DIR / f"C_{key}_c{chunk_idx:02d}.npz"
    if out_p.exists():
        return f"skip C {key} c{chunk_idx:02d}"

    fdir = Path(raw_105) / patch / basis / rtag
    cm_dir = fdir / "decoding_results" / "correlated_matching_decoder_with_rl_optimized_prior"
    circ = stim.Circuit.from_file(str(fdir / "circuit_ideal.stim"))
    dem = stim.DetectorErrorModel.from_file(str(cm_dir / "error_model.dem"))
    obs = np.frombuffer((fdir / "obs_flips_actual.b8").read_bytes(), dtype=np.uint8)
    n_shots = len(obs)
    n_train = n_shots // 2
    n_det, _, _, _, det_s, t_min, t_max, sites, site_dets, xy_to_t = _extract_site_geometry(circ)
    n_t = t_max - t_min + 1
    dets = _load_b8_dets(fdir / "detection_events.b8", n_shots, n_det)
    y_tr = dets[:n_train]
    y_sl = dets[n_train + blk_start : n_train + blk_start + blk_len]
    o_sl = obs[n_train + blk_start : n_train + blk_start + blk_len]

    n_blk_tr = n_train // BLK_SIZE
    blk_tr = np.column_stack([y_tr[: n_blk_tr * BLK_SIZE].reshape(n_blk_tr, BLK_SIZE, -1)[:, :, idxs].mean(axis=(1, 2)) for idxs in site_dets])
    ac1_tr = np.array([float(np.corrcoef(blk_tr[:-1, s], blk_tr[1:, s])[0, 1]) if blk_tr[:-1, s].std() > 1e-12 else 0.0 for s in range(len(sites))])
    base_rate = np.maximum(np.array([y_tr[:, idxs].mean() for idxs in site_dets], dtype=float), 1e-4)
    base_insts = _parse_dem_insts(dem, det_s)

    g_start = n_train + blk_start
    cur_rate = np.array([dets[g_start - WIN_SIZE : g_start, idxs].mean() for idxs in site_dets], dtype=float)
    dem_tls = _reweight_dem_by_site_mult(base_insts, rq.causal_tls_multipliers(cur_rate, base_rate, ac1_train=ac1_tr, shrunk=True))

    bm_stat = BeliefMatching(dem, max_bp_iters=BM_ITERS, bp_method="product_sum", schedule="parallel", omp_thread_count=1)
    pr_bm_stat = bm_stat.decode_batch(y_sl)[:, 0].astype(np.uint8)
    e_bm_stat = (pr_bm_stat != o_sl).astype(np.uint8)

    bm_tls = BeliefMatching(dem_tls, max_bp_iters=BM_ITERS, bp_method="product_sum", schedule="parallel", omp_thread_count=1)
    e_bm_tls = (bm_tls.decode_batch(y_sl)[:, 0] != o_sl).astype(np.uint8)

    hmm_params = _fit_2state_burst_hmm(y_tr, sites, xy_to_t, n_t)
    det_mult = _cavity_burst_multipliers(y_sl, hmm_params, sites, xy_to_t, n_t)
    mats = bm_stat._matrices
    col_deg = np.maximum(np.diff(mats.check_matrix.tocsc().indptr), 1).astype(np.float64)
    base_priors = np.asarray(mats.priors, dtype=np.float64)
    cm_t = mats.check_matrix.T.tocsr()
    pr_hmm_bm = pr_bm_stat.copy()
    bpd_hmm = bm_stat._bpd
    active_shots = np.flatnonzero(det_mult.max(axis=1) > 1.25)
    for si in active_shots:
        lm = np.log(det_mult[si].astype(np.float64))
        p_shot = np.clip(base_priors * np.exp((cm_t @ lm) / col_deg), 1e-12, 0.49)
        y_i = np.ascontiguousarray(y_sl[si], dtype=np.uint8)
        bpd_hmm.update_channel_probs(p_shot)
        x_hat = np.asarray(bpd_hmm.decode(y_i), dtype=np.uint8)
        if bpd_hmm.converge:
            pr_hmm_bm[si] = int((mats.observables_matrix @ x_hat)[0] % 2)
        else:
            probs = 1.0 / (1.0 + np.exp(np.clip(np.asarray(bpd_hmm.log_prob_ratios, dtype=np.float64), -40.0, 40.0)))
            ep = np.clip(mats.hyperedge_to_edge_matrix @ probs, 1e-14, 1.0 - 1e-14)
            mg = pymatching.Matching.from_check_matrix(
                mats.edge_check_matrix, weights=-np.log(ep), faults_matrix=mats.edge_observables_matrix, use_virtual_boundary_node=True
            )
            pr_hmm_bm[si] = int(mg.decode(y_i)[0])
    e_hmm = (pr_hmm_bm != o_sl).astype(np.uint8)

    out_p.parent.mkdir(parents=True, exist_ok=True)
    tmp = out_p.with_suffix(".tmp.npz")
    np.savez_compressed(tmp, e_bm_stat=e_bm_stat, e_bm_tls=e_bm_tls, e_hmm=e_hmm, n_active_hmm=np.array([len(active_shots)], dtype=int))
    tmp.replace(out_p)
    return f"done C {key} c{chunk_idx:02d}"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--raw-105", type=Path, default=RAW_105, help="Path to extracted Zenodo 13273331 105Q surface-code dir")
    parser.add_argument("--raw-2026", type=Path, default=RAW_2026, help="Path to extracted Zenodo 18896801 2026 RL Willow dir")
    parser.add_argument("--workers", type=int, default=min(12, os.cpu_count() or 4))
    parser.add_argument("--forecast", action="store_true", help="Also run elapsed-age log-loss forecasting on the 4 core memories")
    args = parser.parse_args()

    if not args.raw_105.is_dir():
        raise SystemExit(
            f"Raw 2024 Willow directory not found at {args.raw_105}.\n"
            "Download google_105Q_surface_code_d3_d5_d7 from https://doi.org/10.5281/zenodo.13273331 "
            "(and optionally https://doi.org/10.5281/zenodo.18896801), or use "
            "`experiments/08_hardware_transfer_and_bursts.py --summarize-only` with the processed Zenodo archive."
        )

    t0 = time.time()
    ctx = multiprocessing.get_context("spawn")
    CACHE_DIR.mkdir(parents=True, exist_ok=True)

    with ctx.Pool(min(args.workers, 12)) as pool:
        part_a_list = pool.map(_run_willow_105_memory, [(str(args.raw_105), *s) for s in WILLOW_12])
    part_a = {r["key"]: r for r in part_a_list}

    part_b = {}
    if args.raw_2026.is_dir():
        with ctx.Pool(min(args.workers, 4)) as pool:
            part_b = {r["key"]: r for r in pool.map(_run_2026_rl_memory, [(str(args.raw_2026), *s) for s in RL_4]) if not r.get("missing")}

    chunk_sz = 512
    c_jobs = [
        (str(args.raw_105), patch, basis, rtag, ci, bs, min(chunk_sz, BM_SHOTS - bs))
        for patch, basis, rtag, _, _ in CORE_4
        for ci, bs in enumerate(range(0, BM_SHOTS, chunk_sz))
    ]
    with ctx.Pool(min(args.workers, len(c_jobs))) as pool:
        for _ in pool.imap_unordered(_run_part_c_chunk, c_jobs, chunksize=1):
            pass

    forecast_out = {}
    if args.forecast:
        for patch, basis, rtag, _, _ in CORE_4:
            forecast_out[f"{patch}_{basis}_{rtag}"] = eval_willow_elapsed_age_forecasting(args.raw_105 / patch / basis / rtag)

    print(f"Experiment 09 completed in {time.time() - t0:.1f}s (Part A: {len(part_a)} memories, Part B: {len(part_b)} memories)")
    if forecast_out:
        print(json.dumps(forecast_out, indent=2))


if __name__ == "__main__":
    main()
