#!/usr/bin/env python3
"""Experiment 18: Rigetti Ankaa-2 physical reset intervention and soft-readout control.

Performs a rigorous causal-intervention analysis of the matched 8-qubit stability
experiments on Rigetti Ankaa-2 (Caune et al. 2026, Zenodo 15364358), executed on the
exact same eight qubits WITH resets vs WITHOUT resets across matched circuit durations
r in {8, 12, 16, 20, 24} (plus r = 26 without resets; 100,000 shots/circuit, 50,000
held-out shots/circuit):

  1. Unpaired-between-arms, paired-within-arm difference-in-differences interaction:
         Delta_reset(r) = (R_lag1 - R_lag2)_{no_reset, r} - (R_lag1 - R_lag2)_{with_reset, r}
     with contiguous block bootstrap (b = 500) preserving exact shot-level pairing of
     decoders within each circuit while resampling reset and no-reset arms independently.
  2. Duration trend slope d(Delta_reset)/dr across r = 8..24 with bootstrap 95% CI.
  3. Calibration-defined IQ-ambiguity stratification (median & top-tertile thresholds
     computed strictly on calibration half [:50000], evaluated on held-out [50000:]).
  4. True per-shot soft-readout MWPM decoder control (fitting 2D complex-IQ Gaussian
     likelihoods per measurement strictly on calibration half and updating exact
     measurement-to-detector graph edge weights per shot) across a 2x2 factorial:
         (A) Hard lag-1, (B) Hard lag-2, (C) Soft lag-1, (D) Soft lag-2
     testing whether lag-2 temporal conditioning still improves logical recovery ON TOP
     of soft readout information.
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
RIG_DIR = ROOT / "data" / "raw_external" / "rigetti_15364358" / "extracted_npz"
OUT_JSON = ROOT / "results" / "rigetti_reset_intervention.json"


def _extract_meas_to_edge(circ: stim.Circuit) -> tuple[dict[int, tuple[tuple[int, ...], int]], int]:
    """Map every measurement index m -> (sorted detector tuple, observable parity)."""
    meas_idx = 0
    det_idx = 0
    m2d: dict[int, list[int]] = {m: [] for m in range(circ.num_measurements)}
    m2o: dict[int, int] = {m: 0 for m in range(circ.num_measurements)}
    for inst in circ.flattened():
        if inst.name in ("M", "MR", "MX", "MY", "MZ"):
            meas_idx += len(inst.targets_copy())
        elif inst.name == "DETECTOR":
            for t in inst.targets_copy():
                if t.is_measurement_record_target:
                    m2d[meas_idx + t.value].append(det_idx)
            det_idx += 1
        elif inst.name == "OBSERVABLE_INCLUDE":
            for t in inst.targets_copy():
                if t.is_measurement_record_target:
                    m2o[meas_idx + t.value] ^= 1
    out = {m: (tuple(sorted(ds)), int(m2o[m])) for m, ds in m2d.items() if len(ds) in (1, 2)}
    return out, det_idx


def _fit_soft_iq_flip_probs(
    soft_re: np.ndarray,
    soft_im: np.ndarray,
    hard: np.ndarray,
    n_tr: int,
) -> tuple[np.ndarray, np.ndarray]:
    """Fit 2D complex-IQ Gaussian class-conditionals strictly on ``[:n_tr]``.

    Returns per-shot soft readout flip probabilities ``(p_soft_tr, p_soft_te)`` of shapes
    ``(n_tr, n_meas)`` and ``(n_total - n_tr, n_meas)``.
    """
    n_tot, n_m = hard.shape
    p_tr = np.zeros((n_tr, n_m), dtype=np.float64)
    p_te = np.zeros((n_tot - n_tr, n_m), dtype=np.float64)

    for mi in range(n_m):
        x_all = np.column_stack([soft_re[:, mi], soft_im[:, mi]])
        x_tr = x_all[:n_tr]
        h_tr = hard[:n_tr, mi]
        n0 = int((~h_tr).sum())
        n1 = int(h_tr.sum())
        if n0 < 20 or n1 < 20:
            continue
        m0 = x_tr[~h_tr].mean(axis=0)
        m1 = x_tr[h_tr].mean(axis=0)
        d0 = x_tr[~h_tr] - m0
        d1 = x_tr[h_tr] - m1
        # Pooled regularized 2x2 covariance (LDA/QDA hybrid for numerical stability)
        cov = (d0.T @ d0 + d1.T @ d1) / float(n_tr - 2) + 1e-6 * np.eye(2)
        inv_c = np.linalg.inv(cov)
        # Exact log-likelihood ratio for class 1 vs class 0 on all shots
        prior1 = float(np.clip(n1 / float(n_tr), 1e-4, 1.0 - 1e-4))
        w_vec = inv_c @ (m1 - m0)
        b_val = -0.5 * float(m1 @ inv_c @ m1 - m0 @ inv_c @ m0) + float(np.log(prior1 / (1.0 - prior1)))
        logit1 = np.clip(x_all @ w_vec + b_val, -30.0, 30.0)
        prob1 = 1.0 / (1.0 + np.exp(-logit1))
        # Flip probability = P(true != hard_decision | IQ)
        p_flip = np.where(hard[:, mi], 1.0 - prob1, prob1)
        p_flip = np.clip(p_flip, 1e-5, 0.49)
        p_tr[:, mi] = p_flip[:n_tr]
        p_te[:, mi] = p_flip[n_tr:]
    return p_tr, p_te


def _build_base_and_spitz_dems(
    circ: stim.Circuit,
    y_tr: np.ndarray,
) -> tuple[stim.DetectorErrorModel, dict[int, stim.DetectorErrorModel]]:
    """Build native topology DEM and Spitz lag-1..4 DEMs fitted strictly on ``y_tr``."""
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
    n_det = circ.num_detectors

    mu = y_tr.mean(axis=0).astype(float)
    yc = y_tr.astype(float) - mu[None, :]
    cov = (yc.T @ yc) / float(len(y_tr))

    dems: dict[int, stim.DetectorErrorModel] = {}
    for max_dt in (1, 2, 3, 4):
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
                pe = rq.spitz_lag_edge_prob(float(mu[a]), float(mu[b]), float(cov[a, b]))
                dem_s.append("error", float(np.clip(pe if pe > 0 else 1e-4, 1e-4, 0.45)), tgs)
                seen.add((min(a, b), max(a, b)))
            elif len(ds) == 1:
                a = ds[0]
                dem_s.append("error", float(np.clip(mu[a] * 0.25, 1e-4, 0.45)), tgs)
        if max_dt >= 2:
            for a in range(n_det):
                for b in range(a + 1, n_det):
                    if (a, b) in seen:
                        continue
                    if coords[a][:2] == coords[b][:2]:
                        dt = abs(int(round(coords[a][2])) - int(round(coords[b][2])))
                        if 2 <= dt <= max_dt and cov[a, b] > 0:
                            pe = rq.spitz_lag_edge_prob(float(mu[a]), float(mu[b]), float(cov[a, b]))
                            if pe > 0.005:
                                dem_s.append(
                                    "error",
                                    float(np.clip(pe, 1e-4, 0.45)),
                                    [stim.target_relative_detector_id(a), stim.target_relative_detector_id(b)],
                                )
        dems[max_dt] = dem_s
    # Also build the circuit-native DEM using classical readout assignment noise M(0.02):
    # with resets, M(0.02) creates dt=1 edges; without resets (d_t = m_t ^ m_{t-2}),
    # M(0.02) natively creates dt=2 detector edges!
    noisy_nat = stim.Circuit()
    for inst in circ:
        if inst.name == "CZ":
            noisy_nat.append(inst)
            noisy_nat.append("DEPOLARIZE2", inst.targets_copy(), 0.01)
        elif inst.name == "M":
            noisy_nat.append("M", inst.targets_copy(), 0.02)
        elif inst.name in ("SQRT_X", "SQRT_X_DAG"):
            noisy_nat.append(inst)
            noisy_nat.append("DEPOLARIZE1", inst.targets_copy(), 0.002)
        else:
            noisy_nat.append(inst)
    dem0_nat = noisy_nat.detector_error_model(decompose_errors=True, ignore_decomposition_failures=True).flattened()

    dem_nat_spitz = stim.DetectorErrorModel()
    for inst in dem0_nat:
        if inst.type != "error":
            continue
        tgs = inst.targets_copy()
        ds = [t.val for t in tgs if t.is_relative_detector_id()]
        if len(ds) == 2:
            a, b = ds
            pe = rq.spitz_lag_edge_prob(float(mu[a]), float(mu[b]), float(cov[a, b]))
            dem_nat_spitz.append("error", float(np.clip(pe if pe > 0 else 1e-4, 1e-4, 0.45)), tgs)
        elif len(ds) == 1:
            a = ds[0]
            dem_nat_spitz.append("error", float(np.clip(mu[a] * 0.25, 1e-4, 0.45)), tgs)
    dems[0] = dem_nat_spitz  # key 0 = circuit-native Spitz (M(p) edges, no extra lags)
    return dem0, dems


def _extract_dem_edge_dict(dem: stim.DetectorErrorModel) -> dict[tuple[tuple[int, ...], int], float]:
    """Aggregate parallel edges in a flattened DEM by ``(sorted_dets, obs_parity)`` via XOR combine."""
    edges: dict[tuple[tuple[int, ...], int], float] = {}
    for inst in dem.flattened():
        if inst.type != "error":
            continue
        p = float(inst.args_copy()[0])
        tgs = inst.targets_copy()
        ds = tuple(sorted(t.val for t in tgs if t.is_relative_detector_id()))
        if len(ds) not in (1, 2):
            continue
        ob = sum(1 for t in tgs if t.is_logical_observable_id()) % 2
        key = (ds, ob)
        if key in edges:
            p0 = edges[key]
            edges[key] = p0 * (1.0 - p) + (1.0 - p0) * p
        else:
            edges[key] = p
    return edges


def _decode_soft_mwpm(
    base_edges: dict[tuple[tuple[int, ...], int], float],
    m2edge: dict[int, tuple[tuple[int, ...], int]],
    mean_soft_tr: np.ndarray,
    p_soft_te: np.ndarray,
    y_te: np.ndarray,
    n_det: int,
    n_soft_eval: int,
) -> np.ndarray:
    """True per-shot soft-readout MWPM decoding by updating exact measurement edge LLRs."""
    # Map each unique measurement-linked graph edge to the measurement(s) that trigger it
    edge_to_meas: dict[tuple[tuple[int, ...], int], list[int]] = {}
    for m, key in m2edge.items():
        edge_to_meas.setdefault(key, []).append(m)

    # Precompute background edge probabilities (removing average readout flip probability
    # so we don't double-count readout noise when inserting shot-specific soft flip prob!)
    bg_edges: dict[tuple[tuple[int, ...], int], float] = {}
    for key, p_tot in base_edges.items():
        if key in edge_to_meas:
            p_m_avg = 0.0
            for m in edge_to_meas[key]:
                pm = float(mean_soft_tr[m])
                p_m_avg = p_m_avg * (1.0 - pm) + (1.0 - p_m_avg) * pm
            # Deconvolve p_tot = p_bg*(1 - p_m_avg) + (1 - p_bg)*p_m_avg
            denom = max(1.0 - 2.0 * p_m_avg, 1e-4)
            p_bg = float(np.clip((p_tot - p_m_avg) / denom, 1e-4, 0.45))
            bg_edges[key] = p_bg
        else:
            bg_edges[key] = float(np.clip(p_tot, 1e-4, 0.45))

    # Include any measurement edges that were absent from base_edges (e.g. boundary/lag-2)
    for key in edge_to_meas:
        if key not in bg_edges:
            bg_edges[key] = 1e-4

    # Split static edges (unchanged across shots) and dynamic soft edges
    static_list = [(ds, ob, float(np.log((1.0 - p) / p))) for (ds, ob), p in bg_edges.items() if (ds, ob) not in edge_to_meas]
    dyn_keys = sorted(edge_to_meas.keys())

    # Build a template PyMatching graph with static edges; clone/add dynamic edges per shot
    # Note: on n_det <= 104, building a Matching object with ~120 edges takes ~0.12 ms/shot!
    preds = np.zeros(n_soft_eval, dtype=np.uint8)
    for s in range(n_soft_eval):
        g = pymatching.Matching()
        for ds, ob, w in static_list:
            fids = {0} if ob else set()
            if len(ds) == 2:
                g.add_edge(ds[0], ds[1], fault_ids=fids, weight=w, merge_strategy="independent")
            else:
                g.add_boundary_edge(ds[0], fault_ids=fids, weight=w, merge_strategy="independent")
        for key in dyn_keys:
            ds, ob = key
            p_eff = bg_edges[key]
            for m in edge_to_meas[key]:
                ps = float(p_soft_te[s, m])
                p_eff = p_eff * (1.0 - ps) + (1.0 - p_eff) * ps
            p_eff = float(np.clip(p_eff, 1e-5, 0.49))
            w = float(np.log((1.0 - p_eff) / p_eff))
            fids = {0} if ob else set()
            if len(ds) == 2:
                g.add_edge(ds[0], ds[1], fault_ids=fids, weight=w, merge_strategy="independent")
            else:
                g.add_boundary_edge(ds[0], fault_ids=fids, weight=w, merge_strategy="independent")
        preds[s] = int(g.decode(y_te[s])[0])
    return preds


def _process_one_circuit(job: tuple[str, int, int]) -> dict[str, Any]:
    fp_str, n_soft_eval, seed = job
    fp = Path(fp_str)
    dat = np.load(fp)
    circ = stim.Circuit(str(dat["stim_circuit"]))
    rnum = int(dat["rounds"])
    use_resets = bool(dat["use_resets"])
    arm = "with_resets" if use_resets else "without_resets"
    hard = dat["hard"].astype(np.bool_)
    soft_re = dat["soft_re"].astype(np.float64)
    soft_im = dat["soft_im"].astype(np.float64)

    dets, obs = circ.compile_m2d_converter().convert(measurements=hard, separate_observables=True)
    obs = obs[:, 0].astype(np.uint8)
    n_shots, n_det = dets.shape
    n_tr = n_shots // 2
    y_tr, y_te, o_te = dets[:n_tr], dets[n_tr:], obs[n_tr:]

    _, dems = _build_base_and_spitz_dems(circ, y_tr)
    errs: dict[int, np.ndarray] = {}
    for k in (0, 1, 2, 3, 4):  # 0 = circuit-native Spitz (includes native dt=2 readout edges without resets)
        pred = pymatching.Matching.from_detector_error_model(dems[k]).decode_batch(y_te)[:, 0].astype(np.uint8)
        errs[k] = (pred != o_te).astype(np.uint8)

    # Fit soft IQ flip probabilities strictly on calibration half [:n_tr]
    p_soft_tr, p_soft_te = _fit_soft_iq_flip_probs(soft_re, soft_im, hard, n_tr)
    mean_soft_tr = p_soft_tr.mean(axis=0)

    # Calibration-defined ambiguity thresholds (strictly on [:n_tr], evaluated on [n_tr:]!)
    ambig_tr = p_soft_tr.mean(axis=1)
    ambig_te = p_soft_te.mean(axis=1)
    cal_med_thresh = float(np.median(ambig_tr))
    cal_q67_thresh = float(np.quantile(ambig_tr, 2.0 / 3.0))
    lo_mask = ambig_te <= cal_med_thresh
    hi_mask = ambig_te > cal_med_thresh
    top33_mask = ambig_te > cal_q67_thresh

    def _strat_gain(mask: np.ndarray) -> dict[str, Any]:
        e1_s, e2_s = errs[1][mask], errs[2][mask]
        boot = rq.stratified_block_bootstrap([(e1_s, e2_s)], block_size=min(250, max(25, len(e1_s) // 40)), n_boot=2000, seed=seed + 17)
        return {
            "n_shots": int(mask.sum()),
            "lag1_err_pct": 100.0 * float(e1_s.mean()),
            "lag2_err_pct": 100.0 * float(e2_s.mean()),
            "gain_pp": float(boot["delta_pp"]),
            "ci95_pp": boot["boot_ci95_pp"],
            "boot_p": float(boot["boot_p_two"]),
        }

    # True per-shot soft-readout MWPM control on first n_soft_eval held-out shots
    m2edge, _ = _extract_meas_to_edge(circ)
    e1_edges = _extract_dem_edge_dict(dems[1])
    e2_edges = _extract_dem_edge_dict(dems[2])
    n_se = min(n_soft_eval, len(o_te))
    pred_soft1 = _decode_soft_mwpm(e1_edges, m2edge, mean_soft_tr, p_soft_te, y_te, n_det, n_se)
    pred_soft2 = _decode_soft_mwpm(e2_edges, m2edge, mean_soft_tr, p_soft_te, y_te, n_det, n_se)
    e_soft1 = (pred_soft1 != o_te[:n_se]).astype(np.uint8)
    e_soft2 = (pred_soft2 != o_te[:n_se]).astype(np.uint8)
    e_hard1_sub = errs[1][:n_se]
    e_hard2_sub = errs[2][:n_se]

    b_h1_h2 = rq.stratified_block_bootstrap([(e_hard1_sub, e_hard2_sub)], block_size=250, n_boot=3000, seed=seed + 1)
    b_h1_s1 = rq.stratified_block_bootstrap([(e_hard1_sub, e_soft1)], block_size=250, n_boot=3000, seed=seed + 2)
    b_s1_s2 = rq.stratified_block_bootstrap([(e_soft1, e_soft2)], block_size=250, n_boot=3000, seed=seed + 3)
    b_h1_s2 = rq.stratified_block_bootstrap([(e_hard1_sub, e_soft2)], block_size=250, n_boot=3000, seed=seed + 4)

    # Full 50k paired hard contrasts (truncated lag-1 vs lag-2/3/4 AND circuit-native vs lag-2/3)
    b_full_12 = rq.stratified_block_bootstrap([(errs[1], errs[2])], block_size=500, n_boot=5000, seed=seed + 10)
    b_full_13 = rq.stratified_block_bootstrap([(errs[1], errs[3])], block_size=500, n_boot=5000, seed=seed + 11)
    b_full_14 = rq.stratified_block_bootstrap([(errs[1], errs[4])], block_size=500, n_boot=5000, seed=seed + 12)
    b_full_1nat = rq.stratified_block_bootstrap([(errs[1], errs[0])], block_size=500, n_boot=5000, seed=seed + 13)
    b_full_nat2 = rq.stratified_block_bootstrap([(errs[0], errs[2])], block_size=500, n_boot=5000, seed=seed + 14)
    b_full_nat3 = rq.stratified_block_bootstrap([(errs[0], errs[3])], block_size=500, n_boot=5000, seed=seed + 15)

    print(
        f"  [Rigetti {arm:14s} r={rnum:2d}] hard: o1={100*errs[1].mean():.2f}% nat={100*errs[0].mean():.2f}% "
        f"o2={100*errs[2].mean():.2f}% o3={100*errs[3].mean():.2f}% "
        f"(g12={b_full_12['delta_pp']:+.3f}pp, nat->o3={b_full_nat3['delta_pp']:+.3f}pp) | "
        f"soft({n_se}): s1={100*e_soft1.mean():.2f}% s2={100*e_soft2.mean():.2f}% "
        f"(soft_gain={b_h1_s1['delta_pp']:+.3f}pp, lag2_on_soft={b_s1_s2['delta_pp']:+.3f}pp)",
        flush=True,
    )

    return {
        "arm": arm,
        "use_resets": use_resets,
        "rounds": rnum,
        "n_heldout": len(o_te),
        "marginal_defect_rate": float(y_te.mean()),
        "mean_soft_flip_prob": float(p_soft_te.mean()),
        "hard_rates_pct": {
            "circuit_native": 100.0 * float(errs[0].mean()),
            **{f"order_{k}": 100.0 * float(errs[k].mean()) for k in (1, 2, 3, 4)},
        },
        "hard_contrasts_full50k": {
            "order1_vs_circuit_native": b_full_1nat,
            "circuit_native_vs_order2": b_full_nat2,
            "circuit_native_vs_order3": b_full_nat3,
            "order1_vs_order2": b_full_12,
            "order1_vs_order3": b_full_13,
            "order1_vs_order4": b_full_14,
        },
        "cal_defined_iq_stratification": {
            "cal_median_threshold": cal_med_thresh,
            "cal_top_tertile_threshold": cal_q67_thresh,
            "low_ambiguity_le_med": _strat_gain(lo_mask),
            "high_ambiguity_gt_med": _strat_gain(hi_mask),
            "top_tertile_gt_q67": _strat_gain(top33_mask),
        },
        "soft_readout_control": {
            "n_soft_eval": n_se,
            "hard_lag1_pct": 100.0 * float(e_hard1_sub.mean()),
            "hard_lag2_pct": 100.0 * float(e_hard2_sub.mean()),
            "soft_lag1_pct": 100.0 * float(e_soft1.mean()),
            "soft_lag2_pct": 100.0 * float(e_soft2.mean()),
            "hard_lag1_vs_lag2": b_h1_h2,
            "soft_alone_h1_vs_s1": b_h1_s1,
            "lag2_beyond_soft_s1_vs_s2": b_s1_s2,
            "combined_h1_vs_s2": b_h1_s2,
        },
        "_diff_hard12_50k": (errs[1].astype(np.int8) - errs[2].astype(np.int8)),
        "_diff_soft12": (e_soft1.astype(np.int8) - e_soft2.astype(np.int8)),
    }


def _unpaired_interaction_bootstrap(
    diffs_no: dict[int, np.ndarray],
    diffs_yes: dict[int, np.ndarray],
    matched_rounds: list[int],
    block_size: int = 500,
    n_boot: int = 10000,
    seed: int = 20261219,
) -> dict[str, Any]:
    """Difference-in-differences interaction Delta_reset with paired-within-arm,
    strictly UNPAIRED-between-arms block bootstrap!"""
    rng = np.random.default_rng(seed)

    def _block_means(arr: np.ndarray, bsz: int) -> np.ndarray:
        nb = len(arr) // bsz
        return arr[: nb * bsz].reshape(nb, bsz).mean(axis=1) * 100.0  # in pp

    per_round_boot_no: dict[int, np.ndarray] = {}
    per_round_boot_yes: dict[int, np.ndarray] = {}
    per_round_out: dict[str, Any] = {}

    for r in matched_rounds:
        bm_no = _block_means(diffs_no[r], block_size)
        bm_yes = _block_means(diffs_yes[r], block_size)
        # Draw INDEPENDENT block resamples for no_reset and with_reset (NEVER pair across arms!)
        idx_no = rng.integers(0, len(bm_no), size=(n_boot, len(bm_no)))
        idx_yes = rng.integers(0, len(bm_yes), size=(n_boot, len(bm_yes)))
        b_no = bm_no[idx_no].mean(axis=1)
        b_yes = bm_yes[idx_yes].mean(axis=1)
        b_int = b_no - b_yes
        per_round_boot_no[r] = b_no
        per_round_boot_yes[r] = b_yes
        pt_no = float(diffs_no[r].mean() * 100.0)
        pt_yes = float(diffs_yes[r].mean() * 100.0)
        pt_int = pt_no - pt_yes
        p_two = float(2.0 * min(np.mean(b_int <= 0.0), np.mean(b_int >= 0.0)))
        per_round_out[str(r)] = {
            "rounds": r,
            "no_reset_gain_pp": pt_no,
            "no_reset_ci95_pp": [float(np.quantile(b_no, 0.025)), float(np.quantile(b_no, 0.975))],
            "with_reset_gain_pp": pt_yes,
            "with_reset_ci95_pp": [float(np.quantile(b_yes, 0.025)), float(np.quantile(b_yes, 0.975))],
            "delta_reset_pp": pt_int,
            "delta_reset_ci95_pp": [float(np.quantile(b_int, 0.025)), float(np.quantile(b_int, 0.975))],
            "boot_p_two": min(1.0, p_two),
        }

    # Pooled across all 5 matched rounds (stratified by duration)
    mat_no = np.column_stack([per_round_boot_no[r] for r in matched_rounds])
    mat_yes = np.column_stack([per_round_boot_yes[r] for r in matched_rounds])
    mat_int = mat_no - mat_yes
    pool_no = mat_no.mean(axis=1)
    pool_yes = mat_yes.mean(axis=1)
    pool_int = mat_int.mean(axis=1)

    pt_pool_no = float(np.mean([diffs_no[r].mean() * 100.0 for r in matched_rounds]))
    pt_pool_yes = float(np.mean([diffs_yes[r].mean() * 100.0 for r in matched_rounds]))
    pt_pool_int = pt_pool_no - pt_pool_yes
    p_pool = float(2.0 * min(np.mean(pool_int <= 0.0), np.mean(pool_int >= 0.0)))

    # Descriptive ratio with bootstrap CI (noting denominator can be near zero)
    pos_denom = pool_yes > 1e-4
    ratio_ci = (
        [float(np.quantile(pool_no[pos_denom] / pool_yes[pos_denom], 0.025)),
         float(np.quantile(pool_no[pos_denom] / pool_yes[pos_denom], 0.975))]
        if np.mean(pos_denom) > 0.95
        else None
    )

    # Duration slope d(Delta_reset)/dr (OLS slope across r in matched_rounds)
    rv = np.array(matched_rounds, dtype=float)
    rv_c = rv - rv.mean()
    denom_r = float(np.sum(rv_c * rv_c))
    slopes_int = (mat_int @ rv_c) / denom_r
    slopes_no = (mat_no @ rv_c) / denom_r
    slopes_yes = (mat_yes @ rv_c) / denom_r
    pt_vals_int = np.array([per_round_out[str(r)]["delta_reset_pp"] for r in matched_rounds])
    pt_slope_int = float((pt_vals_int @ rv_c) / denom_r)
    p_slope = float(2.0 * min(np.mean(slopes_int <= 0.0), np.mean(slopes_int >= 0.0)))

    return {
        "matched_rounds": matched_rounds,
        "block_size": block_size,
        "n_boot": n_boot,
        "per_round": per_round_out,
        "pooled": {
            "no_reset_mean_gain_pp": pt_pool_no,
            "no_reset_ci95_pp": [float(np.quantile(pool_no, 0.025)), float(np.quantile(pool_no, 0.975))],
            "with_reset_mean_gain_pp": pt_pool_yes,
            "with_reset_ci95_pp": [float(np.quantile(pool_yes, 0.025)), float(np.quantile(pool_yes, 0.975))],
            "delta_reset_pp": pt_pool_int,
            "delta_reset_ci95_pp": [float(np.quantile(pool_int, 0.025)), float(np.quantile(pool_int, 0.975))],
            "boot_p_two": min(1.0, p_pool),
            "descriptive_ratio": float(pt_pool_no / pt_pool_yes) if abs(pt_pool_yes) > 1e-9 else None,
            "descriptive_ratio_ci95": ratio_ci,
            "frac_boot_with_reset_positive": float(np.mean(pos_denom)),
        },
        "duration_trend_slope_pp_per_round": {
            "delta_reset_slope_pp_per_r": pt_slope_int,
            "delta_reset_slope_ci95": [float(np.quantile(slopes_int, 0.025)), float(np.quantile(slopes_int, 0.975))],
            "boot_p_two": min(1.0, p_slope),
            "no_reset_slope_ci95": [float(np.quantile(slopes_no, 0.025)), float(np.quantile(slopes_no, 0.975))],
            "with_reset_slope_ci95": [float(np.quantile(slopes_yes, 0.025)), float(np.quantile(slopes_yes, 0.975))],
        },
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--soft-shots", type=int, default=15000)
    parser.add_argument("--workers", type=int, default=11)
    parser.add_argument("--seed", type=int, default=20261219)
    parser.add_argument("--out", type=Path, default=OUT_JSON)
    args = parser.parse_args()

    t0 = time.time()
    print(f"=== Experiment 18: Rigetti Ankaa-2 Physical Reset Intervention & Soft-Readout Control (soft_shots={args.soft_shots}) ===", flush=True)

    target_rounds_with = {8, 12, 16, 20, 24}
    target_rounds_without = {8, 12, 16, 20, 24, 26}
    jobs = []
    for fp in sorted(RIG_DIR.glob("*.npz")):
        dat = np.load(fp)
        rnum = int(dat["rounds"])
        ur = bool(dat["use_resets"])
        if (ur and rnum in target_rounds_with) or ((not ur) and rnum in target_rounds_without):
            jobs.append((str(fp), args.soft_shots, args.seed + len(jobs) * 1000))

    raw_res: list[dict[str, Any]] = []
    with ProcessPoolExecutor(max_workers=min(args.workers, len(jobs))) as ex:
        for res in ex.map(_process_one_circuit, jobs):
            raw_res.append(res)

    matched_rounds = [8, 12, 16, 20, 24]
    diffs_hard_no = {r["rounds"]: r["_diff_hard12_50k"] for r in raw_res if not r["use_resets"] and r["rounds"] in matched_rounds}
    diffs_hard_yes = {r["rounds"]: r["_diff_hard12_50k"] for r in raw_res if r["use_resets"] and r["rounds"] in matched_rounds}
    diffs_soft_no = {r["rounds"]: r["_diff_soft12"] for r in raw_res if not r["use_resets"] and r["rounds"] in matched_rounds}
    diffs_soft_yes = {r["rounds"]: r["_diff_soft12"] for r in raw_res if r["use_resets"] and r["rounds"] in matched_rounds}

    inter_hard = _unpaired_interaction_bootstrap(diffs_hard_no, diffs_hard_yes, matched_rounds, block_size=500, n_boot=10000, seed=args.seed + 77)
    inter_soft = _unpaired_interaction_bootstrap(diffs_soft_no, diffs_soft_yes, matched_rounds, block_size=250, n_boot=10000, seed=args.seed + 88)

    circuits_clean = [
        {k: v for k, v in r.items() if not k.startswith("_")}
        for r in sorted(raw_res, key=lambda x: (x["use_resets"], x["rounds"]))
    ]

    print(
        f"\n  [Hard 50k] Pooled Delta_reset = {inter_hard['pooled']['delta_reset_pp']:+.3f} pp "
        f"95% CI {inter_hard['pooled']['delta_reset_ci95_pp']} (p={inter_hard['pooled']['boot_p_two']:.4g}), "
        f"slope = {inter_hard['duration_trend_slope_pp_per_round']['delta_reset_slope_pp_per_r']:+.4f} pp/round "
        f"(p={inter_hard['duration_trend_slope_pp_per_round']['boot_p_two']:.4g})",
        flush=True,
    )
    print(
        f"  [Soft {args.soft_shots}] Pooled Delta_reset_soft = {inter_soft['pooled']['delta_reset_pp']:+.3f} pp "
        f"95% CI {inter_soft['pooled']['delta_reset_ci95_pp']} (p={inter_soft['pooled']['boot_p_two']:.4g}), "
        f"no_reset lag2-on-soft = {inter_soft['pooled']['no_reset_mean_gain_pp']:+.3f} pp, "
        f"with_reset lag2-on-soft = {inter_soft['pooled']['with_reset_mean_gain_pp']:+.3f} pp",
        flush=True,
    )

    payload = {
        "metadata": {
            "script": "experiments/18_rigetti_reset_intervention.py",
            "matched_rounds": matched_rounds,
            "n_soft_eval_per_circuit": args.soft_shots,
            "seed": args.seed,
            "elapsed_sec": float(time.time() - t0),
            "causal_scope_note": (
                "Resets also alter marginal defect rates and readout flip probabilities; "
                "this analysis establishes an intervention-dependent change in the decoding "
                "value of higher-order temporal memory, not that leakage is the sole causal mechanism."
            ),
        },
        "hard_interaction_50k": inter_hard,
        "soft_controlled_interaction": inter_soft,
        "circuits": circuits_clean,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"Saved {args.out} ({time.time()-t0:.1f}s)")


if __name__ == "__main__":
    main()
