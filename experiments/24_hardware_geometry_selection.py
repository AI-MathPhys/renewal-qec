#!/usr/bin/env python3
"""Experiment 24: Geometry-aware hardware indicators and decision-relevant temporal edge selection.

Translates the spatial-correlation and logical-geometry principles of Supplementary
Section F into an operational decoder-calibration analysis across IBM Heron,
Rigetti Ankaa-2, and Google Willow superconducting quantum processors.

Two complementary analyses (strict 40% fit / 20% edge-scoring validation / 40%
sealed held-out evaluation chronological partition; ZERO held-out label leakage):

  Part A — Logical-geometry-aware predictive indicators vs. aggregate statistics:
    Across 30+ hardware conditions spanning IBM, Rigetti, and Google, compares
    how strongly existing statistical indicators (average |r(2)|, total higher-lag
    autocorrelation sum_{k>=2} |r(k)|, detector log-loss gain beyond lag-1) vs.
    proposed logical-geometry-aware indicators (unlabeled logical-decision flip
    sensitivity Pr_{val}(delta_ext != delta_1), decision-weighted higher-lag
    correlation sum p_e * Sens(e), and circuit-aware expected logical regret)
    predict held-out logical-error improvements both globally AND within each
    hardware family.

  Part B — Budget-matched temporal graph extension comparison:
    At matched added-edge budgets (10%, 20%, 30%, 50%, 75%, 100% of candidate
    higher-lag edges; also tracking matched cumulative edge weight sum p_e),
    compares:
      1. ``unlab_loo_decision``: strictly UNLABELED leave-one-out logical-decision
         sensitivity on validation syndromes (ZERO logical labels!).
      2. ``unlab_add_decision``: strictly UNLABELED add-one-in logical-decision
         sensitivity on validation syndromes (ZERO logical labels!).
      3. ``val_labeled_decision``: validation-split logical-error impact on
         ``(dv, ov)`` (ZERO test labels).
      4. ``strongest_corr``: pure statistical accuracy — top-K candidate edges
         by Spitz correlation probability ``p_e`` on calibration split ``df``.
      5. ``random_matched``: matched-cardinality uniform random control
         (averaged over 10 random seeds).

Outputs ``results/hardware_geometry_selection.json``.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
import importlib.util
import json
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
OUT_JSON = ROOT / "results" / "hardware_geometry_selection.json"

BUDGET_FRACS = [0.10, 0.20, 0.30, 0.50, 0.75, 1.00]
METHODS = ["strongest_corr", "unlab_add_decision", "unlab_loo_decision", "val_labeled_decision", "random_matched"]


def _load_mod(name: str, rel_path: str):
    sp = importlib.util.spec_from_file_location(name, ROOT / rel_path)
    mod = importlib.util.module_from_spec(sp)
    sp.loader.exec_module(mod)
    return mod


def _fast_spectrum(y_tr_3d: np.ndarray, y_va_3d: np.ndarray, max_age: int = 8) -> dict[str, float]:
    ytr = y_tr_3d.astype(np.float64)
    n_tr, t_len, n_sites = y_tr_3d.shape
    max_k = min(8, t_len - 1)
    spec: dict[int, float] = {}
    for k in range(1, max_k + 1):
        a, b = ytr[:, :-k, :], ytr[:, k:, :]
        ma, mb = a.mean(axis=(0, 1)), b.mean(axis=(0, 1))
        cov = (a * b).mean(axis=(0, 1)) - ma * mb
        den = np.sqrt(np.maximum(ma * (1.0 - ma) * mb * (1.0 - mb), 1e-12))
        spec[k] = float(np.mean(cov / den))
    r2 = abs(spec.get(2, 0.0))
    int_ac = float(sum(abs(v) for k, v in spec.items() if k >= 2))

    if t_len <= 3:
        return {"abs_r2": r2, "total_higher_lag_corr": int_ac, "ll_gain_mnats": 0.0}

    tr_s = y_tr_3d[: min(n_tr, 10000)]
    va_s = y_va_3d[: min(len(y_va_3d), 10000)]
    cap = min(max_age, t_len - 1)

    def _ages(arr: np.ndarray) -> np.ndarray:
        ns, tt, nc = arr.shape
        out = np.full((ns, tt, nc), cap, dtype=np.int32)
        cur = np.full((ns, nc), cap, dtype=np.int32)
        for t in range(tt):
            out[:, t, :] = cur
            cur = np.where(arr[:, t, :] != 0, 0, np.minimum(cur + 1, cap))
        return out

    at_tr = _ages(tr_s)[:, 2:, :]
    at_va = _ages(va_s)[:, 2:, :]
    yt_tr = tr_s[:, 2:, :]
    yt_va = va_s[:, 2:, :].astype(np.float64)
    ps = np.clip((yt_tr.sum(axis=(0, 1)) + 1.0) / (yt_tr.shape[0] * yt_tr.shape[1] + 2.0), 1e-5, 1.0 - 1e-5)
    p1 = np.zeros((n_sites, 2))
    pr = np.zeros((n_sites, cap + 1))
    for s in range(n_sites):
        a_s, y_s = at_tr[:, :, s], yt_tr[:, :, s]
        a0 = a_s == 0
        for bi, m in enumerate((a0, ~a0)):
            cnt = float(m.sum())
            hit = float(y_s[m].sum()) if cnt > 0 else 0.0
            p1[s, bi] = np.clip((hit + 4.0 * ps[s]) / (cnt + 4.0), 1e-5, 1.0 - 1e-5)
        for av in range(cap + 1):
            m = a_s == av
            cnt = float(m.sum())
            hit = float(y_s[m].sum()) if cnt > 0 else 0.0
            pr[s, av] = np.clip((hit + 8.0 * ps[s]) / (cnt + 8.0), 1e-5, 1.0 - 1e-5)
    sg = np.arange(n_sites)[None, None, :]
    q1 = p1[sg, (at_va > 0).astype(np.int32)]
    qr = pr[sg, at_va]
    ll1 = float(-(yt_va * np.log(q1) + (1.0 - yt_va) * np.log(1.0 - q1)).mean())
    llr = float(-(yt_va * np.log(qr) + (1.0 - yt_va) * np.log(1.0 - qr)).mean())
    return {"abs_r2": r2, "total_higher_lag_corr": int_ac, "ll_gain_mnats": 1e3 * float(ll1 - llr)}


def _cluster_diff_boot(
    snap_a: list[np.ndarray],
    snap_b: list[np.ndarray],
    n_boot: int = 2000,
    seed: int = 0,
) -> dict[str, Any]:
    """Paired bootstrap for (err_b - err_a) in percentage points (>0 means A beats B)."""
    all_a = np.concatenate(snap_a)
    all_b = np.concatenate(snap_b)
    diff_pp = 100.0 * float(all_b.mean() - all_a.mean())
    if len(snap_a) >= 3:
        rng = np.random.default_rng(seed + 555)
        ns = np.array([len(x) for x in snap_a], dtype=np.float64)
        ds = np.array([float((b.astype(np.float64) - a.astype(np.float64)).sum()) for a, b in zip(snap_a, snap_b)])
        idx = rng.integers(0, len(snap_a), size=(n_boot, len(snap_a)))
        bg = 100.0 * (ds[idx].sum(axis=1) / ns[idx].sum(axis=1))
        ci = [float(np.quantile(bg, 0.025)), float(np.quantile(bg, 0.975))]
        p_two = float(min(1.0, 2.0 * min(np.mean(bg <= 0.0), np.mean(bg >= 0.0))))
        return {"advantage_pp": diff_pp, "ci95_pp": ci, "p_two": p_two}
    # Continuous block bootstrap (preserves float64 seed-averaged arrays like random_matched)
    rng = np.random.default_rng(seed + 777)
    d_vec = all_b.astype(np.float64) - all_a.astype(np.float64)
    bsize = min(500, max(50, len(d_vec) // 20))
    n_blk = max(1, len(d_vec) // bsize)
    blk_means = d_vec[: n_blk * bsize].reshape(n_blk, bsize).mean(axis=1)
    b_idx = rng.integers(0, n_blk, size=(n_boot, n_blk))
    bg = 100.0 * blk_means[b_idx].mean(axis=1)
    ci = [float(np.quantile(bg, 0.025)), float(np.quantile(bg, 0.975))]
    p_two = float(min(1.0, 2.0 * min(np.mean(bg <= 0.0), np.mean(bg >= 0.0))))
    return {"advantage_pp": diff_pp, "ci95_pp": ci, "p_two": p_two}


def _eval_ibm_geometry_job(job: tuple[str, str, bool, int]) -> dict[str, Any]:
    backend, cfg_dir, do_budget_sweep, seed = job
    exp14 = _load_mod("exp14", "experiments/14_cross_hardware_benchmark.py")
    ibm_root = RAW_EXT / "ibm_20768087" / backend / cfg_dir
    job_paths = sorted(ibm_root.glob("job_*/bitstrings.json"))

    rng = np.random.default_rng(seed)
    snap_base: list[np.ndarray] = []
    snap_full: list[np.ndarray] = []
    snap_budget: dict[float, dict[str, list[np.ndarray]]] = {
        f: {m: [] for m in METHODS} for f in BUDGET_FRACS
    }
    weight_sums: dict[float, dict[str, list[float]]] = {
        f: {m: [] for m in METHODS} for f in BUDGET_FRACS
    }

    ind_abs_r2, ind_tot_hl, ind_ll = [], [], []
    ind_unlab_flip, ind_dec_wcorr, ind_sim_regret = [], [], []
    d_val = r_val = 0
    n_chains = 0
    n_cands_list = []

    for jp in job_paths:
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
                    [
                        syn[:, 0:1, :],
                        syn[:, 1:, :] ^ syn[:, :-1, :],
                        (syn[:, -1, :] ^ (data[:, :-1] ^ data[:, 1:]))[:, None, :],
                    ],
                    axis=1,
                )
                chain_dets.setdefault(dk, []).append(det)
                chain_obs.setdefault(dk, []).append((data[:, 0] ^ ls).astype(np.uint8))

        s_base, s_full = [], []
        s_bud = {f: {m: [] for m in METHODS} for f in BUDGET_FRACS}

        for dk in sorted(chain_dets):
            dl, ol = chain_dets[dk], chain_obs[dk]
            if len(dl) == 2 and len(dl[0]) == len(dl[1]):
                n0 = len(dl[0])
                i_f, i_v = int(0.40 * n0), int(0.60 * n0)
                df = np.concatenate([dl[0][:i_f], dl[1][:i_f]], axis=0)
                dv = np.concatenate([dl[0][i_f:i_v], dl[1][i_f:i_v]], axis=0)
                ov = np.concatenate([ol[0][i_f:i_v], ol[1][i_f:i_v]], axis=0)
                dt = np.concatenate([dl[0][i_v:], dl[1][i_v:]], axis=0)
                ot = np.concatenate([ol[0][i_v:], ol[1][i_v:]], axis=0)
            else:
                dc = np.concatenate(dl, axis=0)
                oc = np.concatenate(ol, axis=0)
                n0 = len(oc)
                i_f, i_v = int(0.40 * n0), int(0.60 * n0)
                df, dv, ov, dt, ot = dc[:i_f], dc[i_f:i_v], oc[i_f:i_v], dc[i_v:], oc[i_v:]
            if len(ot) < 100:
                continue
            n_chains += 1
            _, t_len, n_chk = df.shape
            yf = df.reshape(len(df), t_len * n_chk)
            yv = dv.reshape(len(dv), t_len * n_chk)
            yt = dt.reshape(len(dt), t_len * n_chk)
            # Subsample validation for fast per-edge scoring (still 100% strictly inside dv!)
            n_sc = min(len(yv), 2500 if d_val >= 9 else 4000)
            yv_s, ov_s = yv[:n_sc], ov[:n_sc]

            mu = yf.mean(axis=0).astype(float)
            yc = yf.astype(float) - mu[None, :]
            cov = (yc.T @ yc) / float(len(yf))
            dem1 = exp14._build_ibm_rep_dem(mu, cov, t_len, n_chk, max_dt=1)

            cands: list[tuple[float, int, int, int]] = []
            max_lag = min(3, t_len - 1)
            for t in range(t_len):
                for c in range(n_chk):
                    u = t * n_chk + c
                    for lag in range(2, max_lag + 1):
                        if t + lag < t_len:
                            v = (t + lag) * n_chk + c
                            pe = rq.spitz_lag_edge_prob(float(mu[u]), float(mu[v]), float(cov[u, v]))
                            if pe > 0.002:
                                cands.append((float(np.clip(pe, 1e-4, 0.45)), u, v, lag))

            def _build(idxs: Sequence[int]) -> stim.DetectorErrorModel:
                d = stim.DetectorErrorModel()
                for inst in dem1.flattened():
                    d.append(inst)
                for i in idxs:
                    pe, u, v, _ = cands[i]
                    d.append("error", pe, [stim.target_relative_detector_id(u), stim.target_relative_detector_id(v)])
                return d

            dem_full = _build(range(len(cands)))
            m1 = pymatching.Matching.from_detector_error_model(dem1)
            mfull = pymatching.Matching.from_detector_error_model(dem_full)

            pv1 = m1.decode_batch(yv_s)[:, 0].astype(np.uint8)
            pv_full = mfull.decode_batch(yv_s)[:, 0].astype(np.uint8)
            pt1 = m1.decode_batch(yt)[:, 0].astype(np.uint8)
            pt_full = mfull.decode_batch(yt)[:, 0].astype(np.uint8)
            et1 = (pt1 != ot).astype(np.uint8)
            et_full = (pt_full != ot).astype(np.uint8)
            s_base.append(et1)
            s_full.append(et_full)

            # Part A indicators (strictly on df & dv!)
            sp = _fast_spectrum(df, dv)
            ind_abs_r2.append(sp["abs_r2"])
            ind_tot_hl.append(sp["total_higher_lag_corr"])
            ind_ll.append(sp["ll_gain_mnats"])
            flip_rate = float(np.mean(pv_full != pv1))
            ind_unlab_flip.append(flip_rate)

            # Calibration-fitted synthetic logical regret under dem_full (ZERO real labels)
            sd_f, so_f, _ = dem_full.compile_sampler(seed=seed + n_chains).sample(2048)
            so_f = so_f[:, 0].astype(np.uint8)
            r1_sim = float((m1.decode_batch(sd_f)[:, 0] != so_f).mean())
            rf_sim = float((mfull.decode_batch(sd_f)[:, 0] != so_f).mean())
            ind_sim_regret.append(100.0 * max(0.0, r1_sim - rf_sim))

            if len(cands) == 0:
                ind_dec_wcorr.append(0.0)
                if do_budget_sweep:
                    for frac in BUDGET_FRACS:
                        for m in METHODS:
                            s_bud[frac][m].append(et1.astype(np.float64))
                continue

            n_cands_list.append(len(cands))
            # Score every candidate edge on dv_s (used for BOTH decision_weighted_corr AND Part B budget sweep)
            ev1 = (pv1 != ov_s).astype(np.uint8)
            ev_full = (pv_full != ov_s).astype(np.uint8)
            sc_corr = np.array([c[0] for c in cands], dtype=np.float64)
            sc_add = np.zeros(len(cands), dtype=np.float64)
            sc_loo = np.zeros(len(cands), dtype=np.float64)
            sc_val = np.zeros(len(cands), dtype=np.float64)

            if do_budget_sweep:
                all_i = list(range(len(cands)))
                for i in range(len(cands)):
                    pa = pymatching.Matching.from_detector_error_model(_build([i])).decode_batch(yv_s)[:, 0].astype(np.uint8)
                    sc_add[i] = float(np.mean(pa != pv1))
                    sc_val[i] = float(ev1.mean() - (pa != ov_s).mean())
                    pl = pymatching.Matching.from_detector_error_model(
                        _build([j for j in all_i if j != i])
                    ).decode_batch(yv_s)[:, 0].astype(np.uint8)
                    sc_loo[i] = float(np.mean(pl != pv_full))
                ind_dec_wcorr.append(float(np.sum(sc_corr * sc_loo)))

                sc_map = {
                    "strongest_corr": sc_corr,
                    "unlab_add_decision": sc_add,
                    "unlab_loo_decision": sc_loo,
                    "val_labeled_decision": sc_val,
                }
                for frac in BUDGET_FRACS:
                    k = max(1, int(round(frac * len(cands))))
                    for m in METHODS:
                        if m == "random_matched":
                            es = []
                            ws = []
                            for _ in range(10):
                                pick = rng.choice(len(cands), size=k, replace=False)
                                mt = pymatching.Matching.from_detector_error_model(_build(pick))
                                es.append((mt.decode_batch(yt)[:, 0].astype(np.uint8) != ot).astype(np.float64))
                                ws.append(float(np.sum(sc_corr[pick])))
                            s_bud[frac][m].append(np.mean(es, axis=0))
                            weight_sums[frac][m].append(float(np.mean(ws)))
                        else:
                            pick = np.argsort(sc_map[m])[::-1][:k]
                            mt = pymatching.Matching.from_detector_error_model(_build(pick))
                            s_bud[frac][m].append((mt.decode_batch(yt)[:, 0].astype(np.uint8) != ot).astype(np.float64))
                            weight_sums[frac][m].append(float(np.sum(sc_corr[pick])))
            else:
                # Fast proxy for non-sweep IBM conditions: unlabeled disagreement co-firing weighted corr
                dis_m = pv_full != pv1
                if dis_m.any():
                    sens = np.array([float(np.mean(yv_s[dis_m, u] & yv_s[dis_m, v])) * flip_rate for _, u, v, _ in cands])
                else:
                    sens = np.zeros(len(cands))
                ind_dec_wcorr.append(float(np.sum(sc_corr * sens)))

        if s_base:
            snap_base.append(np.concatenate(s_base))
            snap_full.append(np.concatenate(s_full))
            if do_budget_sweep:
                for frac in BUDGET_FRACS:
                    for m in METHODS:
                        snap_budget[frac][m].append(np.concatenate(s_bud[frac][m]))

    base_err = 100.0 * float(np.concatenate(snap_base).mean())
    full_err = 100.0 * float(np.concatenate(snap_full).mean())
    full_gain_pp = base_err - full_err

    budget_results = {}
    if do_budget_sweep:
        for frac in BUDGET_FRACS:
            fkey = f"{int(round(100 * frac))}pct"
            row: dict[str, Any] = {"budget_frac": frac}
            for m in METHODS:
                m_err = 100.0 * float(np.concatenate(snap_budget[frac][m]).mean())
                row[m] = {
                    "err_pct": m_err,
                    "gain_pp": base_err - m_err,
                    "capture_of_full_pct": 100.0 * (base_err - m_err) / max(full_gain_pp, 1e-6),
                    "mean_sum_pe": float(np.mean(weight_sums[frac][m])),
                }
            # Paired cluster-bootstrap advantages of unlabeled decision-relevant vs strongest_corr and vs random
            row["unlab_loo_vs_corr"] = _cluster_diff_boot(
                snap_budget[frac]["unlab_loo_decision"], snap_budget[frac]["strongest_corr"], seed=seed + int(100 * frac) + 1
            )
            row["unlab_add_vs_corr"] = _cluster_diff_boot(
                snap_budget[frac]["unlab_add_decision"], snap_budget[frac]["strongest_corr"], seed=seed + int(100 * frac) + 2
            )
            row["unlab_loo_vs_random"] = _cluster_diff_boot(
                snap_budget[frac]["unlab_loo_decision"], snap_budget[frac]["random_matched"], seed=seed + int(100 * frac) + 3
            )
            budget_results[fkey] = row

        b10, b20 = budget_results["10pct"], budget_results["20pct"]
        print(
            f"  [IBM SWEEP {backend:14s} {cfg_dir:5s}] base={base_err:.2f}% full=+{full_gain_pp:.3f}pp | "
            f"10%: corr={b10['strongest_corr']['gain_pp']:+.3f} vs unlabLOO={b10['unlab_loo_decision']['gain_pp']:+.3f} "
            f"(adv={b10['unlab_loo_vs_corr']['advantage_pp']:+.3f}pp, CI={b10['unlab_loo_vs_corr']['ci95_pp']}) | "
            f"20%: corr={b20['strongest_corr']['gain_pp']:+.3f} vs unlabLOO={b20['unlab_loo_decision']['gain_pp']:+.3f} "
            f"(adv={b20['unlab_loo_vs_corr']['advantage_pp']:+.3f}pp)",
            flush=True,
        )
    else:
        print(
            f"  [IBM IND   {backend:14s} {cfg_dir:5s}] base={base_err:.2f}% gain={full_gain_pp:+.3f}pp "
            f"|r2|={np.mean(ind_abs_r2):.3f} unlabFlip={100*np.mean(ind_unlab_flip):.2f}%",
            flush=True,
        )

    return {
        "condition_id": f"{backend}_{cfg_dir}",
        "manufacturer": "IBM",
        "device": backend,
        "config": cfg_dir,
        "distance": d_val,
        "rounds": r_val,
        "n_snapshots": len(snap_base),
        "n_chains": n_chains,
        "mean_n_candidates": float(np.mean(n_cands_list)) if n_cands_list else 0.0,
        "base_err_pct": base_err,
        "full_ext_err_pct": full_err,
        "heldout_gain_pp": full_gain_pp,
        "heldout_rel_gain_pct": 100.0 * full_gain_pp / max(base_err, 1e-9),
        "indicators": {
            "abs_r2": float(np.mean(ind_abs_r2)),
            "total_higher_lag_corr": float(np.mean(ind_tot_hl)),
            "ll_gain_mnats": float(np.mean(ind_ll)),
            "unlab_decision_flip_pct": 100.0 * float(np.mean(ind_unlab_flip)),
            "decision_weighted_corr": float(np.mean(ind_dec_wcorr)),
            "sim_logical_regret_pp": float(np.mean(ind_sim_regret)),
        },
        "budget_sweep": budget_results if do_budget_sweep else None,
    }


def _eval_rigetti_geometry_job(job: tuple[str, bool, int]) -> dict[str, Any]:
    fp_str, do_budget_sweep, seed = job
    exp18 = _load_mod("exp18", "experiments/18_rigetti_reset_intervention.py")
    dat = np.load(fp_str)
    rnum = int(dat["rounds"])
    ur = bool(dat["use_resets"])
    arm = "with_resets" if ur else "without_resets"
    circ = stim.Circuit(str(dat["stim_circuit"]))
    dets, obs = circ.compile_m2d_converter().convert(measurements=dat["hard"].astype(np.bool_), separate_observables=True)
    obs = obs[:, 0].astype(np.uint8)
    n = len(obs)
    i_f, i_v = int(0.40 * n), int(0.60 * n)
    df, dv, ov, dt, ot = dets[:i_f], dets[i_f:i_v], obs[i_f:i_v], dets[i_v:], obs[i_v:]

    _, dems = exp18._build_base_and_spitz_dems(circ, df)
    dem1, dem2 = dems[1], dems[2]

    # Candidate pool: all lag-2 edges beyond dem1 (native temporal extension for Rigetti)
    e1_set = {
        tuple(sorted(t.val for t in inst.targets_copy() if t.is_relative_detector_id()))
        for inst in dem1.flattened()
        if inst.type == "error"
    }
    cands = []
    for inst in dem2.flattened():
        if inst.type == "error":
            tgs = inst.targets_copy()
            ds = tuple(sorted(t.val for t in tgs if t.is_relative_detector_id()))
            if len(ds) == 2 and ds not in e1_set:
                cands.append((float(inst.args_copy()[0]), tgs, ds))

    def _build(idxs: Sequence[int]) -> stim.DetectorErrorModel:
        d = stim.DetectorErrorModel()
        for inst in dem1.flattened():
            d.append(inst)
        for i in idxs:
            p, tgs, _ = cands[i]
            d.append("error", p, tgs)
        return d

    n_sc = min(len(dv), 4000)
    dv_s, ov_s = dv[:n_sc], ov[:n_sc]
    m1 = pymatching.Matching.from_detector_error_model(dem1)
    m2 = pymatching.Matching.from_detector_error_model(dem2)
    pv1 = m1.decode_batch(dv_s)[:, 0].astype(np.uint8)
    pv2 = m2.decode_batch(dv_s)[:, 0].astype(np.uint8)
    pt1 = m1.decode_batch(dt)[:, 0].astype(np.uint8)
    pt2 = m2.decode_batch(dt)[:, 0].astype(np.uint8)
    et1 = (pt1 != ot).astype(np.uint8)
    et2 = (pt2 != ot).astype(np.uint8)
    base_err = 100.0 * float(et1.mean())
    full_err = 100.0 * float(et2.mean())
    full_gain_pp = base_err - full_err

    # Spectrum on 3D grid
    coords = circ.get_detector_coordinates()
    by_xy: dict[tuple[float, float], dict[int, int]] = {}
    for di in range(circ.num_detectors):
        x, y, t = coords[di][:3]
        by_xy.setdefault((float(x), float(y)), {})[int(round(t))] = di
    sites = sorted(by_xy.keys())
    ts_c = sorted(set.intersection(*(set(by_xy[s].keys()) for s in sites)))
    gf = np.stack([df[:, [by_xy[s][t] for s in sites]] for t in ts_c], axis=1)
    gv = np.stack([dv[:, [by_xy[s][t] for s in sites]] for t in ts_c], axis=1)
    sp = _fast_spectrum(gf, gv)

    flip_rate = float(np.mean(pv2 != pv1))
    sd_f, so_f, _ = dem2.compile_sampler(seed=seed + rnum).sample(2048)
    so_f = so_f[:, 0].astype(np.uint8)
    sim_regret = 100.0 * max(0.0, float((m1.decode_batch(sd_f)[:, 0] != so_f).mean()) - float((m2.decode_batch(sd_f)[:, 0] != so_f).mean()))

    sc_corr = np.array([c[0] for c in cands], dtype=np.float64)
    sc_add = np.zeros(len(cands))
    sc_loo = np.zeros(len(cands))
    sc_val = np.zeros(len(cands))
    ev1 = (pv1 != ov_s).astype(np.uint8)
    ev2 = (pv2 != ov_s).astype(np.uint8)
    budget_results = {}

    if do_budget_sweep and len(cands) >= 4:
        rng = np.random.default_rng(seed + rnum * 13)
        all_i = list(range(len(cands)))
        for i in range(len(cands)):
            pa = pymatching.Matching.from_detector_error_model(_build([i])).decode_batch(dv_s)[:, 0].astype(np.uint8)
            sc_add[i] = float(np.mean(pa != pv1))
            pl = pymatching.Matching.from_detector_error_model(
                _build([j for j in all_i if j != i])
            ).decode_batch(dv_s)[:, 0].astype(np.uint8)
            sc_loo[i] = float(np.mean(pl != pv2))
            sc_val[i] = float((pl != ov_s).mean() - ev2.mean())
        dec_wcorr = float(np.sum(sc_corr * sc_loo))

        sc_map = {
            "strongest_corr": sc_corr,
            "unlab_add_decision": sc_add,
            "unlab_loo_decision": sc_loo,
            "val_labeled_decision": sc_val,
        }
        for frac in BUDGET_FRACS:
            fkey = f"{int(round(100 * frac))}pct"
            k = max(1, int(round(frac * len(cands))))
            row: dict[str, Any] = {"budget_frac": frac, "n_edges": k}
            e_by_m: dict[str, np.ndarray] = {}
            for m in METHODS:
                if m == "random_matched":
                    es, ws = [], []
                    for _ in range(10):
                        pick = rng.choice(len(cands), size=k, replace=False)
                        mt = pymatching.Matching.from_detector_error_model(_build(pick))
                        es.append((mt.decode_batch(dt)[:, 0].astype(np.uint8) != ot).astype(np.float64))
                        ws.append(float(np.sum(sc_corr[pick])))
                    e_arr = np.mean(es, axis=0)
                    w_m = float(np.mean(ws))
                else:
                    pick = np.argsort(sc_map[m])[::-1][:k]
                    mt = pymatching.Matching.from_detector_error_model(_build(pick))
                    e_arr = (mt.decode_batch(dt)[:, 0].astype(np.uint8) != ot).astype(np.float64)
                    w_m = float(np.sum(sc_corr[pick]))
                e_by_m[m] = e_arr
                m_err = 100.0 * float(e_arr.mean())
                row[m] = {
                    "err_pct": m_err,
                    "gain_pp": base_err - m_err,
                    "mean_sum_pe": w_m,
                }
            row["unlab_loo_vs_corr"] = _cluster_diff_boot([e_by_m["unlab_loo_decision"]], [e_by_m["strongest_corr"]], seed=seed + k)
            row["unlab_loo_vs_random"] = _cluster_diff_boot([e_by_m["unlab_loo_decision"]], [e_by_m["random_matched"]], seed=seed + k + 1)
            budget_results[fkey] = row
        b20, b50 = budget_results["20pct"], budget_results["50pct"]
        print(
            f"  [Rigetti SWEEP {arm:14s} r={rnum:2d}] base={base_err:.2f}% full={full_gain_pp:+.3f}pp | "
            f"20%: corr={b20['strongest_corr']['gain_pp']:+.3f} unlabLOO={b20['unlab_loo_decision']['gain_pp']:+.3f} rand={b20['random_matched']['gain_pp']:+.3f} | "
            f"50%: corr={b50['strongest_corr']['gain_pp']:+.3f} unlabLOO={b50['unlab_loo_decision']['gain_pp']:+.3f}",
            flush=True,
        )
    else:
        dis_m = pv2 != pv1
        sens = np.array([float(np.mean(dv_s[dis_m, u] & dv_s[dis_m, v])) * flip_rate for _, _, (u, v) in cands]) if (dis_m.any() and cands) else np.zeros(len(cands))
        dec_wcorr = float(np.sum(sc_corr * sens))
        print(
            f"  [Rigetti IND   {arm:14s} r={rnum:2d}] base={base_err:.2f}% gain={full_gain_pp:+.3f}pp unlabFlip={100*flip_rate:.2f}%",
            flush=True,
        )

    return {
        "condition_id": f"rigetti_{arm}_r{rnum:02d}",
        "manufacturer": "Rigetti",
        "arm": arm,
        "rounds": rnum,
        "n_candidates": len(cands),
        "base_err_pct": base_err,
        "full_ext_err_pct": full_err,
        "heldout_gain_pp": full_gain_pp,
        "heldout_rel_gain_pct": 100.0 * full_gain_pp / max(base_err, 1e-9),
        "indicators": {
            "abs_r2": sp["abs_r2"],
            "total_higher_lag_corr": sp["total_higher_lag_corr"],
            "ll_gain_mnats": sp["ll_gain_mnats"],
            "unlab_decision_flip_pct": 100.0 * flip_rate,
            "decision_weighted_corr": dec_wcorr,
            "sim_logical_regret_pp": sim_regret,
        },
        "budget_sweep": budget_results if do_budget_sweep else None,
    }


def _eval_google_geometry_job(job: tuple[str, str, str, bool, int]) -> dict[str, Any]:
    cid, cdir_str, dem_rel, do_budget_sweep, seed = job
    exp12 = _load_mod("exp12", "experiments/12_adaptive_hardware.py")
    cdir = Path(cdir_str)
    circ = stim.Circuit.from_file(str(cdir / "circuit_ideal.stim"))
    dem1 = exp12._decompose_dem_for_matching(stim.DetectorErrorModel.from_file(str(cdir / dem_rel)))
    obs_all = np.frombuffer((cdir / "obs_flips_actual.b8").read_bytes(), dtype=np.uint8)
    n = min(50000, len(obs_all))
    obs = obs_all[:n]
    db = (circ.num_detectors + 7) // 8
    raw_b = np.fromfile(cdir / "detection_events.b8", dtype=np.uint8, count=n * db).reshape(n, db)
    dets = np.unpackbits(raw_b, axis=-1, bitorder="little")[:, : circ.num_detectors].astype(np.uint8)

    i_f, i_v = int(0.40 * n), int(0.60 * n)
    df, dv, ov, dt, ot = dets[:i_f], dets[i_f:i_v], obs[i_f:i_v], dets[i_v:], obs[i_v:]
    _, det_s, det_t, _, n_t, sites, _, xy_to_t = exp12._extract_site_geometry(circ)
    base_edges = exp12._parse_dem_edges(dem1, det_s, det_t)
    spitz_e, _ = exp12._fit_spitz_lag23_edges(df, sites, xy_to_t, n_t)
    dem_full = exp12._scale_dem(base_edges, np.ones(len(sites)), extra_edges=spitz_e)

    # Group Spitz edges by spatial site index so each candidate unit is one stabilizer site's temporal memory
    # Note: exp12._fit_spitz_lag23_edges returns tuples `(pe, u, v)`!
    by_site: dict[int, list[tuple[float, int, int]]] = {}
    for pe, u, v in spitz_e:
        s_idx = int(det_s[int(u)])
        by_site.setdefault(s_idx, []).append((float(pe), int(u), int(v)))
    site_groups = sorted(by_site.items())  # list of (s_idx, [(pe, u, v), ...])

    def _build_sites(g_idxs: Sequence[int]) -> stim.DetectorErrorModel:
        ext = []
        for gi in g_idxs:
            ext.extend(site_groups[gi][1])
        return exp12._scale_dem(base_edges, np.ones(len(sites)), extra_edges=ext)

    n_sc = min(len(dv), 4000)
    dv_s, ov_s = dv[:n_sc], ov[:n_sc]
    m1, uc1 = exp12._make_matcher(dem1)
    mf, ucf = exp12._make_matcher(dem_full)
    pv1 = exp12._decode(m1, dv_s, uc1)
    pvf = exp12._decode(mf, dv_s, ucf)
    pt1 = exp12._decode(m1, dt, uc1)
    ptf = exp12._decode(mf, dt, ucf)
    et1 = (pt1 != ot).astype(np.uint8)
    etf = (ptf != ot).astype(np.uint8)
    base_err = 100.0 * float(et1.mean())
    full_err = 100.0 * float(etf.mean())
    full_gain_pp = base_err - full_err

    # 3D spectrum
    use_sites = [s for s in sites if len(xy_to_t[s]) >= n_t - 1]
    ts_c = sorted(set.intersection(*(set(xy_to_t[s].keys()) for s in use_sites)))
    gf = np.stack([df[:, [xy_to_t[s][t] for s in use_sites]] for t in ts_c], axis=1)
    gv = np.stack([dv[:, [xy_to_t[s][t] for s in use_sites]] for t in ts_c], axis=1)
    sp = _fast_spectrum(gf, gv)

    flip_rate = float(np.mean(pvf != pv1))
    sd_f, so_f, _ = dem_full.compile_sampler(seed=seed).sample(1024)
    so_f = so_f[:, 0].astype(np.uint8)
    sim_regret = 100.0 * max(0.0, float((exp12._decode(m1, sd_f, uc1) != so_f).mean()) - float((exp12._decode(mf, sd_f, ucf) != so_f).mean()))

    sc_corr = np.array([float(np.mean([e[0] for e in es])) for _, es in site_groups], dtype=np.float64) if site_groups else np.array([])
    budget_results = {}
    dec_wcorr = 0.0

    if do_budget_sweep and len(site_groups) >= 4:
        rng = np.random.default_rng(seed + 77)
        ev1 = (pv1 != ov_s).astype(np.uint8)
        evf = (pvf != ov_s).astype(np.uint8)
        sc_add = np.zeros(len(site_groups))
        sc_loo = np.zeros(len(site_groups))
        sc_val = np.zeros(len(site_groups))
        all_g = list(range(len(site_groups)))
        for gi in range(len(site_groups)):
            ma, uca = exp12._make_matcher(_build_sites([gi]))
            pa = exp12._decode(ma, dv_s, uca)
            sc_add[gi] = float(np.mean(pa != pv1))
            sc_val[gi] = float(ev1.mean() - (pa != ov_s).mean())
            ml, ucl = exp12._make_matcher(_build_sites([j for j in all_g if j != gi]))
            pl = exp12._decode(ml, dv_s, ucl)
            sc_loo[gi] = float(np.mean(pl != pvf))
        dec_wcorr = float(np.sum(sc_corr * sc_loo))

        sc_map = {
            "strongest_corr": sc_corr,
            "unlab_add_decision": sc_add,
            "unlab_loo_decision": sc_loo,
            "val_labeled_decision": sc_val,
        }
        for frac in BUDGET_FRACS:
            fkey = f"{int(round(100 * frac))}pct"
            k = max(1, int(round(frac * len(site_groups))))
            row: dict[str, Any] = {"budget_frac": frac, "n_site_groups": k}
            e_by_m: dict[str, np.ndarray] = {}
            for m in METHODS:
                if m == "random_matched":
                    es, ws = [], []
                    for _ in range(5):
                        pick = rng.choice(len(site_groups), size=k, replace=False)
                        mt, uct = exp12._make_matcher(_build_sites(pick))
                        es.append((exp12._decode(mt, dt, uct) != ot).astype(np.float64))
                        ws.append(float(np.sum(sc_corr[pick])))
                    e_arr = np.mean(es, axis=0)
                    w_m = float(np.mean(ws))
                else:
                    pick = np.argsort(sc_map[m])[::-1][:k]
                    mt, uct = exp12._make_matcher(_build_sites(pick))
                    e_arr = (exp12._decode(mt, dt, uct) != ot).astype(np.float64)
                    w_m = float(np.sum(sc_corr[pick]))
                e_by_m[m] = e_arr
                m_err = 100.0 * float(e_arr.mean())
                row[m] = {"err_pct": m_err, "gain_pp": base_err - m_err, "mean_sum_pe": w_m}
            # Also evaluate positive-validation-gated selection (abstains from harmful groups!)
            pos_idx = [gi for gi in range(len(site_groups)) if sc_val[gi] > 0.0]
            if pos_idx:
                mt_g, uct_g = exp12._make_matcher(_build_sites(pos_idx[:k]))
                e_g = (exp12._decode(mt_g, dt, uct_g) != ot).astype(np.float64)
            else:
                e_g = et1.astype(np.float64)
            row["val_positive_gated"] = {
                "n_selected": min(len(pos_idx), k),
                "err_pct": 100.0 * float(e_g.mean()),
                "gain_pp": base_err - 100.0 * float(e_g.mean()),
            }
            budget_results[fkey] = row
        b20 = budget_results["20pct"]
        print(
            f"  [Google SWEEP {cid:22s}] base={base_err:.2f}% full={full_gain_pp:+.3f}pp | "
            f"20%: corr={b20['strongest_corr']['gain_pp']:+.3f} unlabLOO={b20['unlab_loo_decision']['gain_pp']:+.3f} "
            f"valPosGate={b20['val_positive_gated']['gain_pp']:+.3f}",
            flush=True,
        )
    else:
        dec_wcorr = float(np.sum(sc_corr) * flip_rate) if len(sc_corr) else 0.0
        print(
            f"  [Google IND   {cid:22s}] base={base_err:.2f}% gain={full_gain_pp:+.3f}pp unlabFlip={100*flip_rate:.2f}%",
            flush=True,
        )

    return {
        "condition_id": cid,
        "manufacturer": "Google",
        "n_site_groups": len(site_groups),
        "n_spitz_edges": len(spitz_e),
        "base_err_pct": base_err,
        "full_ext_err_pct": full_err,
        "heldout_gain_pp": full_gain_pp,
        "heldout_rel_gain_pct": 100.0 * full_gain_pp / max(base_err, 1e-9),
        "indicators": {
            "abs_r2": sp["abs_r2"],
            "total_higher_lag_corr": sp["total_higher_lag_corr"],
            "ll_gain_mnats": sp["ll_gain_mnats"],
            "unlab_decision_flip_pct": 100.0 * flip_rate,
            "decision_weighted_corr": dec_wcorr,
            "sim_logical_regret_pp": sim_regret,
        },
        "budget_sweep": budget_results if do_budget_sweep else None,
    }


def _indicator_correlations(records: list[dict[str, Any]], target_key: str = "heldout_gain_pp") -> dict[str, Any]:
    y = np.array([r[target_key] for r in records], dtype=np.float64)
    ind_names = list(records[0]["indicators"].keys())
    out = {}
    for name in ind_names:
        x = np.array([r["indicators"][name] for r in records], dtype=np.float64)
        if np.std(x) < 1e-12 or np.std(y) < 1e-12 or len(y) < 3:
            out[name] = {"spearman_rho": 0.0, "spearman_p": 1.0, "pearson_r": 0.0, "pearson_p": 1.0}
        else:
            sr = spearmanr(x, y)
            pr = pearsonr(x, y)
            out[name] = {
                "spearman_rho": float(sr.statistic),
                "spearman_p": float(sr.pvalue),
                "pearson_r": float(pr.statistic),
                "pearson_p": float(pr.pvalue),
            }
    return out


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=16)
    parser.add_argument("--seed", type=int, default=20261224)
    parser.add_argument("--out", type=Path, default=OUT_JSON)
    args = parser.parse_args()

    t0 = time.time()
    print("=== Experiment 24: Geometry-Aware Indicators & Decision-Relevant Edge Selection ===", flush=True)

    # 1. IBM Heron: all 12 d=r configs (5 with full budget-matched edge selection, 7 indicator-only)
    ibm_sweep_set = {
        ("ibm_pittsburgh", "d7_r7"),
        ("ibm_pittsburgh", "d9_r9"),
        ("ibm_kingston", "d7_r7"),
        ("ibm_kingston", "d9_r9"),
        ("ibm_fez", "d7_r7"),
    }
    ibm_jobs = []
    for dev in ("ibm_pittsburgh", "ibm_kingston", "ibm_fez"):
        for cfg in ("d5_r5", "d7_r7", "d9_r9", "d11_r11"):
            if (RAW_EXT / "ibm_20768087" / dev / cfg).exists():
                ibm_jobs.append((dev, cfg, (dev, cfg) in ibm_sweep_set, args.seed + len(ibm_jobs) * 100))

    # 2. Rigetti Ankaa-2: all 10 matched circuits (full budget sweep on no-reset r=12,16,20 + with-reset r=16)
    rig_dir = RAW_EXT / "rigetti_15364358" / "extracted_npz"
    rig_jobs = []
    for idx_r, fp in enumerate(sorted(rig_dir.glob("*.npz"))):
        dat = np.load(fp)
        rn, ur = int(dat["rounds"]), bool(dat["use_resets"])
        if rn in (8, 12, 16, 20, 24):
            do_sw = (not ur and rn in (12, 16, 20)) or (ur and rn == 16)
            rig_jobs.append((str(fp), do_sw, args.seed + 10000 + idx_r * 100))

    # 3. Google Quantum AI: 8 representative circuits (budget sweep on Willow 2024 d5 Z, 2026 SI1000 Z, 2026 Freq Z)
    exp12 = _load_mod("exp12", "experiments/12_adaptive_hardware.py")
    raw_105 = exp12._resolve_raw_dir("google_105Q_surface_code_d3_d5_d7")
    raw_2026 = exp12._resolve_raw_dir("google_2026_rl_qec/surface_code_distance_3_5_7")
    dyn_dir = RAW_EXT / "google_14238907"
    goog_jobs = [
        ("g24_d5_q6_5_Z_r50", str(raw_105 / "d5_at_q6_5" / "Z" / "r50"), "decoding_results/correlated_matching_decoder_with_rl_optimized_prior/error_model.dem", True, args.seed + 20000),
        ("g24_d5_q6_5_X_r50", str(raw_105 / "d5_at_q6_5" / "X" / "r50"), "decoding_results/correlated_matching_decoder_with_rl_optimized_prior/error_model.dem", False, args.seed + 20100),
        ("g24_d7_q6_7_Z_r70", str(raw_105 / "d7_at_q6_7" / "Z" / "r70"), "decoding_results/correlated_matching_decoder_with_rl_optimized_prior/error_model.dem", False, args.seed + 20200),
        ("g24_d7_q6_7_X_r70", str(raw_105 / "d7_at_q6_7" / "X" / "r70"), "decoding_results/correlated_matching_decoder_with_rl_optimized_prior/error_model.dem", False, args.seed + 20300),
        ("g26_SI1000_rl_Z", str(raw_2026 / "traditional_calibration_and_rl_fine_tuning" / "d7_0+0j" / "Z" / "r070"), "decoding_results/sparse_blossom_decoder_with_si1000_prior/error_model.dem", True, args.seed + 20400),
        ("g26_Freq_rl_Z", str(raw_2026 / "traditional_calibration_and_rl_fine_tuning" / "d7_0+0j" / "Z" / "r070"), "decoding_results/tesseract_decoder_with_frequency_calibrated_prior/error_model.dem", True, args.seed + 20500),
    ]
    for idx_d, p_circ in enumerate(sorted(dyn_dir.rglob("circuit_ideal.stim"))):
        cdir = p_circ.parent
        dem_p = cdir / "decoding_results" / "correlated_matching_decoder_with_rl_optimized_prior" / "error_model.dem"
        if dem_p.exists() and (cdir / "detection_events.b8").exists() and "d5" in str(cdir) and len(goog_jobs) < 8:
            rel = "_".join(cdir.relative_to(dyn_dir).parts[-2:])
            goog_jobs.append((f"g25_dyn_{rel}", str(cdir), str(dem_p.relative_to(cdir)), False, args.seed + 20600 + idx_d * 100))

    with ProcessPoolExecutor(max_workers=args.workers) as ex:
        ibm_futs = [ex.submit(_eval_ibm_geometry_job, j) for j in ibm_jobs]
        rig_futs = [ex.submit(_eval_rigetti_geometry_job, j) for j in rig_jobs]
        goog_futs = [ex.submit(_eval_google_geometry_job, j) for j in goog_jobs]
        ibm_res = [f.result() for f in ibm_futs]
        rig_res = sorted([f.result() for f in rig_futs], key=lambda x: (x["arm"], x["rounds"]))
        goog_res = [f.result() for f in goog_futs]

    all_records = ibm_res + rig_res + goog_res

    # Part A: Global and within-family predictive-indicator correlations
    part_a_correlations = {
        "global_all_30c_gain_pp": _indicator_correlations(all_records, "heldout_gain_pp"),
        "global_all_30c_rel_pct": _indicator_correlations(all_records, "heldout_rel_gain_pct"),
        "within_ibm_12c_gain_pp": _indicator_correlations(ibm_res, "heldout_gain_pp"),
        "within_ibm_12c_rel_pct": _indicator_correlations(ibm_res, "heldout_rel_gain_pct"),
        "within_rigetti_10c_gain_pp": _indicator_correlations(rig_res, "heldout_gain_pp"),
        "within_google_8c_gain_pp": _indicator_correlations(goog_res, "heldout_gain_pp"),
    }

    # Part B: Aggregate budget curves across IBM (5 swept configs) & Rigetti no-reset (3 swept configs)
    ibm_swept = [r for r in ibm_res if r["budget_sweep"] is not None]
    rig_swept_no = [r for r in rig_res if r["budget_sweep"] is not None and r["arm"] == "without_resets"]
    goog_swept = [r for r in goog_res if r["budget_sweep"] is not None]

    def _agg_budget(recs: list[dict[str, Any]]) -> dict[str, Any]:
        out = {}
        for frac in BUDGET_FRACS:
            fkey = f"{int(round(100 * frac))}pct"
            row = {"budget_frac": frac}
            for m in METHODS:
                row[m] = {
                    "mean_gain_pp": float(np.mean([r["budget_sweep"][fkey][m]["gain_pp"] for r in recs])),
                    "mean_sum_pe": float(np.mean([r["budget_sweep"][fkey][m]["mean_sum_pe"] for r in recs])),
                }
            if "unlab_loo_vs_corr" in recs[0]["budget_sweep"][fkey]:
                row["mean_unlab_loo_adv_over_corr_pp"] = float(
                    np.mean([r["budget_sweep"][fkey]["unlab_loo_vs_corr"]["advantage_pp"] for r in recs])
                )
                row["mean_unlab_loo_adv_over_rand_pp"] = float(
                    np.mean([r["budget_sweep"][fkey]["unlab_loo_vs_random"]["advantage_pp"] for r in recs])
                )
            out[fkey] = row
        return out

    print("\n=== Part A: Indicator Spearman rho with Held-Out Logical Gain (pp) ===", flush=True)
    for scope in ("global_all_30c_gain_pp", "within_ibm_12c_gain_pp", "within_rigetti_10c_gain_pp"):
        row = part_a_correlations[scope]
        print(
            f"  {scope:28s}: "
            + " | ".join(f"{k}={v['spearman_rho']:+.3f}(p={v['spearman_p']:.2g})" for k, v in row.items()),
            flush=True,
        )

    payload = {
        "metadata": {
            "script": "experiments/24_hardware_geometry_selection.py",
            "partition_scheme": "chronological_40_fit_20_edge_score_40_sealed_test",
            "budget_fracs": BUDGET_FRACS,
            "seed": args.seed,
            "elapsed_sec": float(time.time() - t0),
        },
        "part_a_indicator_correlations": part_a_correlations,
        "part_b_aggregate_budget_curves": {
            "ibm_5_swept_configs": _agg_budget(ibm_swept),
            "rigetti_3_no_reset_configs": _agg_budget(rig_swept_no),
            "google_3_swept_configs": _agg_budget(goog_swept),
        },
        "ibm_conditions": ibm_res,
        "rigetti_conditions": rig_res,
        "google_conditions": goog_res,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"\nSaved {args.out} ({time.time() - t0:.1f}s)", flush=True)


if __name__ == "__main__":
    main()
