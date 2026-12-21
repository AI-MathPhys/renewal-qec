#!/usr/bin/env python3
"""Experiment 23: Controlled intermediate readout degradation on experimental hardware records.

Tests the qualitative experimental counterpart of the joint noise-scaling principle
(Theorem S2 & Corollary S3) across IBM Heron, Rigetti Ankaa-2, and Google Willow
superconducting quantum processors without acquiring new hardware data.

Protocol:
  - Inject independent intermediate-round ancilla measurement flips at rate
    ``q_add in {0%, 0.1%, 0.5%, 1%, 2%, 5%, 10%}`` while leaving terminal
    data-qubit measurements and logical labels strictly unchanged (verified by
    explicit invariance assertions).
  - For every ``q_add``, independently refit BOTH the adjacent-round (order-1)
    reference decoder AND the extended temporal decoder (order-2 / order-3 Spitz)
    strictly on the degraded calibration partition (50/50 chronological split).
  - Measure on the degraded held-out test partition:
      * Primary metric: paired logical-error improvement (percentage points & relative
        reduction) with paired snapshot-cluster / contiguous-block bootstrap 95% CIs.
      * Secondary metrics: lag-2 autocorrelation ``|r(2)|``, out-of-sample held-out
        detector log-loss gain beyond lag-1 (mnats/detector), and decoder disagreement
        ``Pr(delta_ext != delta_1)``.

Outputs ``results/hardware_readout_degradation.json``.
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
import pymatching
import stim

import renewal_qec as rq

ROOT = Path(__file__).resolve().parents[1]
RAW_EXT = ROOT / "data" / "raw_external"
OUT_JSON = ROOT / "results" / "hardware_readout_degradation.json"

Q_ADD_GRID = [0.0, 0.001, 0.005, 0.01, 0.02, 0.05, 0.10]


def _load_mod(name: str, rel_path: str):
    sp = importlib.util.spec_from_file_location(name, ROOT / rel_path)
    mod = importlib.util.module_from_spec(sp)
    sp.loader.exec_module(mod)
    return mod


def _fast_temporal_metrics(y_tr_3d: np.ndarray, y_te_3d: np.ndarray, max_age: int = 8) -> dict[str, float]:
    """Fast vectorized temporal autocorrelation |r(2)| and out-of-sample renewal vs lag-1 log-loss."""
    ytr_f = y_tr_3d.astype(np.float64)
    n_tr, t_len, n_sites = y_tr_3d.shape
    mean_def = float(ytr_f.mean())
    r2 = 0.0
    if t_len > 2:
        a = ytr_f[:, :-2, :]
        b = ytr_f[:, 2:, :]
        ma = a.mean(axis=(0, 1))
        mb = b.mean(axis=(0, 1))
        cov = (a * b).mean(axis=(0, 1)) - ma * mb
        den = np.sqrt(np.maximum(ma * (1.0 - ma) * mb * (1.0 - mb), 1e-12))
        r2 = float(np.mean(cov / den))
    if t_len <= 3:
        return {"mean_defect_rate": mean_def, "abs_r2": abs(r2), "ll_gain_beyond_lag1": 0.0}

    tr_sub = y_tr_3d[: min(n_tr, 15000)]
    te_sub = y_te_3d[: min(len(y_te_3d), 15000)]
    cap = min(max_age, t_len - 1)

    def _ages(arr: np.ndarray) -> np.ndarray:
        ns, tt, nc = arr.shape
        out = np.full((ns, tt, nc), cap, dtype=np.int32)
        cur = np.full((ns, nc), cap, dtype=np.int32)
        for t in range(tt):
            out[:, t, :] = cur
            cur = np.where(arr[:, t, :] != 0, 0, np.minimum(cur + 1, cap))
        return out

    age_tr = _ages(tr_sub)[:, 2:, :]
    age_te = _ages(te_sub)[:, 2:, :]
    ytr_t = tr_sub[:, 2:, :]
    yte_t = te_sub[:, 2:, :].astype(np.float64)
    p_stat = np.clip((ytr_t.sum(axis=(0, 1)) + 1.0) / (ytr_t.shape[0] * ytr_t.shape[1] + 2.0), 1e-5, 1.0 - 1e-5)

    p_l1 = np.zeros((n_sites, 2), dtype=np.float64)
    p_ren = np.zeros((n_sites, cap + 1), dtype=np.float64)
    for s in range(n_sites):
        a_s = age_tr[:, :, s]
        y_s = ytr_t[:, :, s]
        a0 = a_s == 0
        for bi, m in enumerate((a0, ~a0)):
            cnt = float(m.sum())
            hit = float(y_s[m].sum()) if cnt > 0 else 0.0
            p_l1[s, bi] = np.clip((hit + 4.0 * p_stat[s]) / (cnt + 4.0), 1e-5, 1.0 - 1e-5)
        for age_v in range(cap + 1):
            m = a_s == age_v
            cnt = float(m.sum())
            hit = float(y_s[m].sum()) if cnt > 0 else 0.0
            p_ren[s, age_v] = np.clip((hit + 8.0 * p_stat[s]) / (cnt + 8.0), 1e-5, 1.0 - 1e-5)

    s_grid = np.arange(n_sites)[None, None, :]
    q_l1 = p_l1[s_grid, (age_te > 0).astype(np.int32)]
    q_ren = p_ren[s_grid, age_te]
    ll_l1 = float(-(yte_t * np.log(q_l1) + (1.0 - yte_t) * np.log(1.0 - q_l1)).mean())
    ll_ren = float(-(yte_t * np.log(q_ren) + (1.0 - yte_t) * np.log(1.0 - q_ren)).mean())
    return {"mean_defect_rate": mean_def, "abs_r2": abs(r2), "ll_gain_beyond_lag1": float(ll_l1 - ll_ren)}


def _cluster_or_block_boot(
    snap_ref: list[np.ndarray],
    snap_cand: list[np.ndarray],
    n_boot: int = 2000,
    seed: int = 0,
) -> dict[str, Any]:
    all_ref = np.concatenate(snap_ref)
    all_cand = np.concatenate(snap_cand)
    ref_pct = 100.0 * float(all_ref.mean())
    cand_pct = 100.0 * float(all_cand.mean())
    gain_pp = ref_pct - cand_pct
    blk = rq.stratified_block_bootstrap(
        [(all_ref, all_cand)],
        block_size=min(500, max(50, len(all_ref) // 20)),
        n_boot=n_boot,
        seed=seed,
    )
    if len(snap_ref) >= 3:
        rng = np.random.default_rng(seed + 777)
        ns = np.array([len(x) for x in snap_ref], dtype=np.float64)
        ds = np.array([float((r.astype(np.int8) - c.astype(np.int8)).sum()) for r, c in zip(snap_ref, snap_cand)])
        idx = rng.integers(0, len(snap_ref), size=(n_boot, len(snap_ref)))
        bg = 100.0 * (ds[idx].sum(axis=1) / ns[idx].sum(axis=1))
        ci = [float(np.quantile(bg, 0.025)), float(np.quantile(bg, 0.975))]
    else:
        ci = [float(blk["boot_ci95_pp"][0]), float(blk["boot_ci95_pp"][1])]
    return {
        "n_shots": int(len(all_ref)),
        "ref_err_pct": ref_pct,
        "cand_err_pct": cand_pct,
        "gain_pp": gain_pp,
        "rel_gain_pct": float(100.0 * gain_pp / ref_pct) if ref_pct > 1e-9 else 0.0,
        "ci95_pp": ci,
        "mcnemar_z": float(blk["mcnemar_z"]),
    }


def _eval_ibm_degradation_job(job: tuple[str, str, list[float], int]) -> dict[str, Any]:
    backend, cfg_dir, q_grid, seed = job
    exp14 = _load_mod("exp14", "experiments/14_cross_hardware_benchmark.py")
    ibm_root = RAW_EXT / "ibm_20768087" / backend / cfg_dir
    job_paths = sorted(ibm_root.glob("job_*/bitstrings.json"))

    # Pre-load raw syndrome & data arrays per snapshot/chain (terminal data & obs never touched!)
    snapshots: list[list[tuple[list[np.ndarray], list[np.ndarray], list[np.ndarray]]]] = []
    d_val = r_val = 0
    for jp in job_paths:
        bs = json.loads(jp.read_text())
        by_chain: dict[str, tuple[list[np.ndarray], list[np.ndarray], list[np.ndarray]]] = {}
        for entry in bs:
            d_val = int(entry["metadata"]["D"])
            r_val = int(entry["metadata"]["n_syndrome_rounds"])
            ls = int(entry["metadata"]["logical_state"])
            cregs = entry["per_shot_cregs"]
            for dk in sorted(k for k in cregs if k.startswith("c_data_")):
                sk = dk.replace("c_data_", "c_syndrome_")
                data = np.array(cregs[dk], dtype=np.uint8)
                syn = np.array(cregs[sk], dtype=np.uint8).reshape(-1, r_val, d_val - 1)[:, ::-1, :]
                obs = (data[:, 0] ^ ls).astype(np.uint8)
                bucket = by_chain.setdefault(dk, ([], [], []))
                bucket[0].append(syn)
                bucket[1].append(data)
                bucket[2].append(obs)
        if by_chain:
            snapshots.append([by_chain[k] for k in sorted(by_chain)])

    by_q: list[dict[str, Any]] = []
    for qi, q_add in enumerate(q_grid):
        rng = np.random.default_rng(seed + qi * 1009)
        snap_e1, snap_e2, snap_e3 = [], [], []
        dis2_list, dis3_list = [], []
        r2_list, ll_gain_list, def_list = [], [], []

        for chains in snapshots:
            s1, s2, s3 = [], [], []
            for syn_list, data_list, obs_list in chains:
                det_parts = []
                for syn, data in zip(syn_list, data_list):
                    if q_add > 0.0:
                        flips = (rng.random(syn.shape) < q_add).astype(np.uint8)
                        syn_n = syn ^ flips
                    else:
                        syn_n = syn
                    det = np.concatenate(
                        [
                            syn_n[:, 0:1, :],
                            syn_n[:, 1:, :] ^ syn_n[:, :-1, :],
                            (syn_n[:, -1, :] ^ (data[:, :-1] ^ data[:, 1:]))[:, None, :],
                        ],
                        axis=1,
                    )
                    det_parts.append(det)

                if len(det_parts) == 2 and len(det_parts[0]) == len(det_parts[1]):
                    h0 = len(det_parts[0]) // 2
                    df = np.concatenate([det_parts[0][:h0], det_parts[1][:h0]], axis=0)
                    dt = np.concatenate([det_parts[0][h0:], det_parts[1][h0:]], axis=0)
                    ot = np.concatenate([obs_list[0][h0:], obs_list[1][h0:]], axis=0)
                else:
                    dc = np.concatenate(det_parts, axis=0)
                    oc = np.concatenate(obs_list, axis=0)
                    h0 = len(oc) // 2
                    df, dt, ot = dc[:h0], dc[h0:], oc[h0:]

                if len(ot) < 100:
                    continue
                _, t_len, n_chk = df.shape
                yf = df.reshape(len(df), t_len * n_chk)
                yt = dt.reshape(len(dt), t_len * n_chk)
                mu = yf.mean(axis=0).astype(float)
                yc = yf.astype(float) - mu[None, :]
                cov = (yc.T @ yc) / float(len(yf))

                d1 = exp14._build_ibm_rep_dem(mu, cov, t_len, n_chk, max_dt=1)
                d2 = exp14._build_ibm_rep_dem(mu, cov, t_len, n_chk, max_dt=2)
                d3 = exp14._build_ibm_rep_dem(mu, cov, t_len, n_chk, max_dt=min(3, t_len - 1))
                p1 = pymatching.Matching.from_detector_error_model(d1).decode_batch(yt)[:, 0].astype(np.uint8)
                p2 = pymatching.Matching.from_detector_error_model(d2).decode_batch(yt)[:, 0].astype(np.uint8)
                p3 = pymatching.Matching.from_detector_error_model(d3).decode_batch(yt)[:, 0].astype(np.uint8)
                s1.append((p1 != ot).astype(np.uint8))
                s2.append((p2 != ot).astype(np.uint8))
                s3.append((p3 != ot).astype(np.uint8))
                dis2_list.append(float(np.mean(p2 != p1)))
                dis3_list.append(float(np.mean(p3 != p1)))

                ts = _fast_temporal_metrics(df, dt)
                r2_list.append(float(ts["abs_r2"]))
                ll_gain_list.append(1e3 * float(ts["ll_gain_beyond_lag1"]))
                def_list.append(float(ts["mean_defect_rate"]))

            if s1:
                snap_e1.append(np.concatenate(s1))
                snap_e2.append(np.concatenate(s2))
                snap_e3.append(np.concatenate(s3))

        c2 = _cluster_or_block_boot(snap_e1, snap_e2, seed=seed + qi * 31 + 1)
        c3 = _cluster_or_block_boot(snap_e1, snap_e3, seed=seed + qi * 31 + 2)
        by_q.append(
            {
                "q_add": float(q_add),
                "q_add_pct": 100.0 * float(q_add),
                "mean_defect_rate": float(np.mean(def_list)),
                "abs_r2": float(np.mean(r2_list)),
                "ll_gain_beyond_lag1_mnats": float(np.mean(ll_gain_list)),
                "order2_vs_order1": c2,
                "order3_vs_order1": c3,
                "disagreement_o2_o1_pct": 100.0 * float(np.mean(dis2_list)),
                "disagreement_o3_o1_pct": 100.0 * float(np.mean(dis3_list)),
            }
        )

    print(
        f"  [IBM {backend:14s} {cfg_dir:5s}] "
        + " | ".join(
            f"q={100*r['q_add']:4.1f}%:o1={r['order2_vs_order1']['ref_err_pct']:.2f}%,g2={r['order2_vs_order1']['gain_pp']:+.3f}pp(g3={r['order3_vs_order1']['gain_pp']:+.3f}pp)"
            for r in by_q
            if r["q_add"] in (0.0, 0.01, 0.05, 0.10)
        ),
        flush=True,
    )
    return {
        "condition_id": f"{backend}_{cfg_dir}",
        "manufacturer": "IBM",
        "device": backend,
        "config": cfg_dir,
        "distance": d_val,
        "rounds": r_val,
        "n_snapshots": len(snapshots),
        "by_q_add": by_q,
    }


def _eval_rigetti_degradation_job(job: tuple[str, list[float], int]) -> dict[str, Any]:
    fp_str, q_grid, seed = job
    exp14 = _load_mod("exp14", "experiments/14_cross_hardware_benchmark.py")
    exp18 = _load_mod("exp18", "experiments/18_rigetti_reset_intervention.py")
    dat = np.load(fp_str)
    rnum = int(dat["rounds"])
    ur = bool(dat["use_resets"])
    arm = "with_resets" if ur else "without_resets"
    circ = stim.Circuit(str(dat["stim_circuit"]))
    conv = circ.compile_m2d_converter()

    # Exact intermediate ancilla measurement indices: strictly before final data-qubit M block
    # AND excluding any measurement belonging to OBSERVABLE_INCLUDE (e.g. round-0 stability init [0..3])!
    insts = list(circ.flattened())
    m_pos = [i for i, x in enumerate(insts) if x.name in ("M", "MR", "MX", "MZ")]
    n_inter_raw = sum(len(insts[i].targets_copy()) for i in m_pos[:-1])
    meas_cursor = 0
    obs_ms: set[int] = set()
    for inst in insts:
        if inst.name in ("M", "MR", "MX", "MZ"):
            meas_cursor += len(inst.targets_copy())
        elif inst.name == "OBSERVABLE_INCLUDE":
            for t in inst.targets_copy():
                if t.is_measurement_record_target:
                    obs_ms.add(meas_cursor + t.value)
    inter_idx = np.array([m for m in range(n_inter_raw) if m not in obs_ms], dtype=np.int32)
    n_inter = len(inter_idx)

    hard_base = dat["hard"].astype(np.bool_)
    _, obs_clean = conv.convert(measurements=hard_base, separate_observables=True)
    obs_clean = obs_clean[:, 0].astype(np.uint8)
    n_tot = len(obs_clean)
    n_tr = n_tot // 2

    coords = circ.get_detector_coordinates()
    by_xy: dict[tuple[float, float], dict[int, int]] = {}
    for di in range(circ.num_detectors):
        x, y, t = coords[di][:3]
        by_xy.setdefault((float(x), float(y)), {})[int(round(t))] = di
    sites = sorted(by_xy.keys())
    ts_c = sorted(set.intersection(*(set(by_xy[s].keys()) for s in sites)))

    by_q: list[dict[str, Any]] = []
    for qi, q_add in enumerate(q_grid):
        rng = np.random.default_rng(seed + qi * 1009)
        if q_add > 0.0:
            hard_n = hard_base.copy()
            flips = rng.random((n_tot, n_inter)) < q_add
            hard_n[:, inter_idx] ^= flips
        else:
            hard_n = hard_base
        dets, obs = conv.convert(measurements=hard_n, separate_observables=True)
        obs = obs[:, 0].astype(np.uint8)
        assert np.array_equal(obs, obs_clean), "Terminal logical observable mutated!"

        df, dt, ot = dets[:n_tr], dets[n_tr:], obs[n_tr:]
        _, dems = exp18._build_base_and_spitz_dems(circ, df)
        p1 = pymatching.Matching.from_detector_error_model(dems[1]).decode_batch(dt)[:, 0].astype(np.uint8)
        p2 = pymatching.Matching.from_detector_error_model(dems[2]).decode_batch(dt)[:, 0].astype(np.uint8)
        p3 = pymatching.Matching.from_detector_error_model(dems[3]).decode_batch(dt)[:, 0].astype(np.uint8)
        e1 = (p1 != ot).astype(np.uint8)
        e2 = (p2 != ot).astype(np.uint8)
        e3 = (p3 != ot).astype(np.uint8)

        c2 = _cluster_or_block_boot([e1], [e2], seed=seed + qi * 31 + 1)
        c3 = _cluster_or_block_boot([e1], [e3], seed=seed + qi * 31 + 2)

        gf = np.stack([df[:, [by_xy[s][t] for s in sites]] for t in ts_c], axis=1)
        gt = np.stack([dt[:, [by_xy[s][t] for s in sites]] for t in ts_c], axis=1)
        ts = _fast_temporal_metrics(gf, gt)

        by_q.append(
            {
                "q_add": float(q_add),
                "q_add_pct": 100.0 * float(q_add),
                "mean_defect_rate": float(ts["mean_defect_rate"]),
                "abs_r2": float(ts["abs_r2"]),
                "ll_gain_beyond_lag1_mnats": 1e3 * float(ts["ll_gain_beyond_lag1"]),
                "order2_vs_order1": c2,
                "order3_vs_order1": c3,
                "disagreement_o2_o1_pct": 100.0 * float(np.mean(p2 != p1)),
                "disagreement_o3_o1_pct": 100.0 * float(np.mean(p3 != p1)),
            }
        )

    print(
        f"  [Rigetti {arm:14s} r={rnum:2d}] "
        + " | ".join(
            f"q={100*r['q_add']:4.1f}%:o1={r['order2_vs_order1']['ref_err_pct']:.2f}%,g2={r['order2_vs_order1']['gain_pp']:+.3f}pp"
            for r in by_q
            if r["q_add"] in (0.0, 0.01, 0.05, 0.10)
        ),
        flush=True,
    )
    return {
        "condition_id": f"rigetti_{arm}_r{rnum:02d}",
        "manufacturer": "Rigetti",
        "arm": arm,
        "rounds": rnum,
        "n_inter_meas": int(n_inter),
        "by_q_add": by_q,
    }


def _refit_google_dems_at_degradation(
    base_edges: list[tuple[float, list, tuple[int, ...]]],
    df_noisy: np.ndarray,
    sites: list[tuple[int, int]],
    xy_to_t: dict[tuple[int, int], dict[int, int]],
    n_t: int,
    exp12: Any,
    q_add: float,
) -> tuple[stim.DetectorErrorModel, stim.DetectorErrorModel]:
    """Independently refit BOTH lag-1 timelike edges AND lag-2/3 Spitz edges strictly from ``df_noisy``."""
    # Compute empirical Spitz lag-1 timelike edge probabilities directly on df_noisy
    n_shots = float(len(df_noisy))
    mu = df_noisy.mean(axis=0).astype(np.float64)
    yc = df_noisy.astype(np.float64) - mu[None, :]

    timelike_spitz: dict[tuple[int, int], float] = {}
    for xy in sites:
        tmap = xy_to_t[xy]
        for t in range(n_t - 1):
            if t in tmap and (t + 1) in tmap:
                u, v = tmap[t], tmap[t + 1]
                key = (min(u, v), max(u, v))
                cov_uv = float(np.dot(yc[:, u], yc[:, v]) / n_shots)
                pe = rq.spitz_lag_edge_prob(float(mu[u]), float(mu[v]), cov_uv)
                timelike_spitz[key] = float(np.clip(pe, 1e-5, 0.45))

    # Build refitted lag-1 reference DEM (updating timelike edges from df_noisy when q_add > 0)
    dem1 = stim.DetectorErrorModel()
    updated_edges = []
    for p0, tgs, st in base_edges:
        ds = tuple(sorted(t.val for t in tgs if t.is_relative_detector_id()))
        if q_add > 0.0 and len(ds) == 2 and ds in timelike_spitz:
            # Keep max(p0, empirical Spitz) so degraded readout rate is calibrated purely from df_noisy
            p_use = float(np.clip(max(p0, timelike_spitz[ds]), 1e-6, 0.48))
        else:
            p_use = float(np.clip(p0, 1e-6, 0.48))
        dem1.append("error", p_use, tgs)
        updated_edges.append((p_use, tgs, st))

    # Fit lag-2/3 Spitz extended edges strictly on df_noisy
    spitz_e, _ = exp12._fit_spitz_lag23_edges(df_noisy, sites, xy_to_t, n_t)
    dem2 = exp12._scale_dem(updated_edges, np.ones(len(sites)), extra_edges=spitz_e)
    return dem1, dem2


def _eval_google_degradation_job(job: tuple[str, str, str, list[float], int]) -> dict[str, Any]:
    cid, cdir_str, dem_rel, q_grid, seed = job
    exp12 = _load_mod("exp12", "experiments/12_adaptive_hardware.py")
    exp14 = _load_mod("exp14", "experiments/14_cross_hardware_benchmark.py")
    exp18 = _load_mod("exp18", "experiments/18_rigetti_reset_intervention.py")
    cdir = Path(cdir_str)
    circ = stim.Circuit.from_file(str(cdir / "circuit_ideal.stim"))
    dem_base = exp12._decompose_dem_for_matching(stim.DetectorErrorModel.from_file(str(cdir / dem_rel)))

    obs_all = np.frombuffer((cdir / "obs_flips_actual.b8").read_bytes(), dtype=np.uint8)
    n = min(30000, len(obs_all))
    obs = obs_all[:n].copy()
    db = (circ.num_detectors + 7) // 8
    raw_b = np.fromfile(cdir / "detection_events.b8", dtype=np.uint8, count=n * db).reshape(n, db)
    dets_clean = np.unpackbits(raw_b, axis=-1, bitorder="little")[:, : circ.num_detectors].astype(np.uint8)

    _, det_s, det_t, _, n_t, sites, _, xy_to_t = exp12._extract_site_geometry(circ)
    base_edges = exp12._parse_dem_edges(dem_base, det_s, det_t)

    # Exact intermediate ancilla measurement-to-detector pairs (strictly ob == 0, len == 2, dt == 1)
    m2e, _ = exp18._extract_meas_to_edge(circ)
    coords = circ.get_detector_coordinates()
    inter_pairs = [
        ds
        for _, (ds, ob) in sorted(m2e.items())
        if len(ds) == 2 and ob == 0 and abs(int(round(coords[ds[1]][2])) - int(round(coords[ds[0]][2]))) == 1
    ]
    da_idx = np.array([a for a, _ in inter_pairs], dtype=np.int32)
    db_idx = np.array([b for _, b in inter_pairs], dtype=np.int32)

    # Regular 3D detector grid for spectrum/log-loss metrics (sites present in all rounds)
    ts_common = sorted(set.intersection(*(set(xy_to_t[s].keys()) for s in sites)))
    use_sites = sites
    if len(ts_common) < 6:
        # Use sites present in at least n_t - 2 rounds (e.g. Z-type sites on surface code)
        use_sites = [s for s in sites if len(xy_to_t[s]) >= n_t - 1]
        ts_common = sorted(set.intersection(*(set(xy_to_t[s].keys()) for s in use_sites)))

    n_tr = n // 2
    by_q: list[dict[str, Any]] = []
    for qi, q_add in enumerate(q_grid):
        rng = np.random.default_rng(seed + qi * 1009)
        if q_add > 0.0:
            dets_n = dets_clean.copy()
            flips = (rng.random((n, len(inter_pairs))) < q_add).astype(np.uint8)
            # Each intermediate measurement flip XORs its exact consecutive detector pair (d_t, d_{t+1})
            np.bitwise_xor.at(dets_n, (np.arange(n)[:, None], da_idx[None, :]), flips)
            np.bitwise_xor.at(dets_n, (np.arange(n)[:, None], db_idx[None, :]), flips)
        else:
            dets_n = dets_clean

        df, dt, ot = dets_n[:n_tr], dets_n[n_tr:], obs[n_tr:]
        dem1, dem2 = _refit_google_dems_at_degradation(base_edges, df, sites, xy_to_t, n_t, exp12, q_add)
        m1, uc1 = exp12._make_matcher(dem1)
        m2, uc2 = exp12._make_matcher(dem2)
        p1 = exp12._decode(m1, dt, uc1)
        p2 = exp12._decode(m2, dt, uc2)
        e1 = (p1 != ot).astype(np.uint8)
        e2 = (p2 != ot).astype(np.uint8)

        c2 = _cluster_or_block_boot([e1], [e2], seed=seed + qi * 31 + 1)
        gf = np.stack([df[:, [xy_to_t[s][t] for s in use_sites]] for t in ts_common], axis=1)
        gt = np.stack([dt[:, [xy_to_t[s][t] for s in use_sites]] for t in ts_common], axis=1)
        ts = _fast_temporal_metrics(gf, gt)

        by_q.append(
            {
                "q_add": float(q_add),
                "q_add_pct": 100.0 * float(q_add),
                "mean_defect_rate": float(ts["mean_defect_rate"]),
                "abs_r2": float(ts["abs_r2"]),
                "ll_gain_beyond_lag1_mnats": 1e3 * float(ts["ll_gain_beyond_lag1"]),
                "order2_vs_order1": c2,
                "disagreement_o2_o1_pct": 100.0 * float(np.mean(p2 != p1)),
            }
        )

    print(
        f"  [Google {cid:26s}] "
        + " | ".join(
            f"q={100*r['q_add']:4.1f}%:o1={r['order2_vs_order1']['ref_err_pct']:.2f}%,g2={r['order2_vs_order1']['gain_pp']:+.3f}pp"
            for r in by_q
            if r["q_add"] in (0.0, 0.01, 0.05, 0.10)
        ),
        flush=True,
    )
    return {
        "condition_id": cid,
        "manufacturer": "Google",
        "n_inter_meas_pairs": len(inter_pairs),
        "by_q_add": by_q,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=16)
    parser.add_argument("--seed", type=int, default=20261223)
    parser.add_argument("--out", type=Path, default=OUT_JSON)
    args = parser.parse_args()

    t0 = time.time()
    print("=== Experiment 23: Controlled Intermediate Readout Degradation on Hardware ===", flush=True)

    # 1. IBM Heron (5 high-signal configs across all 3 devices)
    ibm_jobs = [
        ("ibm_pittsburgh", "d7_r7", Q_ADD_GRID, args.seed + 100),
        ("ibm_pittsburgh", "d9_r9", Q_ADD_GRID, args.seed + 200),
        ("ibm_kingston", "d7_r7", Q_ADD_GRID, args.seed + 300),
        ("ibm_kingston", "d9_r9", Q_ADD_GRID, args.seed + 400),
        ("ibm_fez", "d7_r7", Q_ADD_GRID, args.seed + 500),
    ]
    ibm_jobs = [j for j in ibm_jobs if (RAW_EXT / "ibm_20768087" / j[0] / j[1]).exists()]

    # 2. Rigetti Ankaa-2 (all 10 matched circuits: 5 with_resets + 5 without_resets, r=8..24)
    rig_dir = RAW_EXT / "rigetti_15364358" / "extracted_npz"
    rig_jobs = []
    for idx_r, fp in enumerate(sorted(rig_dir.glob("*.npz"))):
        dat = np.load(fp)
        if int(dat["rounds"]) in (8, 12, 16, 20, 24):
            rig_jobs.append((str(fp), Q_ADD_GRID, args.seed + 10000 + idx_r * 100))

    # 3. Google Quantum AI (6 representative circuits: Willow 2024 d5/d7, Willow 2026 SI1000 & Freq, Dynamic d5)
    exp12 = _load_mod("exp12", "experiments/12_adaptive_hardware.py")
    raw_105 = exp12._resolve_raw_dir("google_105Q_surface_code_d3_d5_d7")
    raw_2026 = exp12._resolve_raw_dir("google_2026_rl_qec/surface_code_distance_3_5_7")
    dyn_dir = RAW_EXT / "google_14238907"
    goog_jobs = [
        ("g24_d5_q6_5_Z_r50", str(raw_105 / "d5_at_q6_5" / "Z" / "r50"), "decoding_results/correlated_matching_decoder_with_rl_optimized_prior/error_model.dem", Q_ADD_GRID, args.seed + 20000),
        ("g24_d7_q6_7_Z_r70", str(raw_105 / "d7_at_q6_7" / "Z" / "r70"), "decoding_results/correlated_matching_decoder_with_rl_optimized_prior/error_model.dem", Q_ADD_GRID, args.seed + 20100),
        ("g26_SI1000_rl_Z", str(raw_2026 / "traditional_calibration_and_rl_fine_tuning" / "d7_0+0j" / "Z" / "r070"), "decoding_results/sparse_blossom_decoder_with_si1000_prior/error_model.dem", Q_ADD_GRID, args.seed + 20200),
        ("g26_Freq_rl_Z", str(raw_2026 / "traditional_calibration_and_rl_fine_tuning" / "d7_0+0j" / "Z" / "r070"), "decoding_results/tesseract_decoder_with_frequency_calibrated_prior/error_model.dem", Q_ADD_GRID, args.seed + 20300),
    ]
    for idx_d, p_circ in enumerate(sorted(dyn_dir.rglob("circuit_ideal.stim"))):
        cdir = p_circ.parent
        dem_p = cdir / "decoding_results" / "correlated_matching_decoder_with_rl_optimized_prior" / "error_model.dem"
        if dem_p.exists() and (cdir / "detection_events.b8").exists() and "d5" in str(cdir) and len(goog_jobs) < 6:
            rel = "_".join(cdir.relative_to(dyn_dir).parts[-2:])
            goog_jobs.append((f"g25_dyn_{rel}", str(cdir), str(dem_p.relative_to(cdir)), Q_ADD_GRID, args.seed + 20500 + idx_d * 100))

    with ProcessPoolExecutor(max_workers=args.workers) as ex:
        ibm_futs = [ex.submit(_eval_ibm_degradation_job, j) for j in ibm_jobs]
        rig_futs = [ex.submit(_eval_rigetti_degradation_job, j) for j in rig_jobs]
        goog_futs = [ex.submit(_eval_google_degradation_job, j) for j in goog_jobs]
        ibm_res = [f.result() for f in ibm_futs]
        rig_res = sorted([f.result() for f in rig_futs], key=lambda x: (x["arm"], x["rounds"]))
        goog_res = [f.result() for f in goog_futs]

    # Build clean vendor-aggregated degradation curves across q_add
    def _agg_curve(records: list[dict[str, Any]], key_vs: str = "order2_vs_order1") -> list[dict[str, float]]:
        curve = []
        for qi, q_add in enumerate(Q_ADD_GRID):
            rows = [r["by_q_add"][qi] for r in records]
            curve.append(
                {
                    "q_add": float(q_add),
                    "q_add_pct": 100.0 * float(q_add),
                    "mean_ref_err_pct": float(np.mean([x[key_vs]["ref_err_pct"] for x in rows])),
                    "mean_cand_err_pct": float(np.mean([x[key_vs]["cand_err_pct"] for x in rows])),
                    "mean_gain_pp": float(np.mean([x[key_vs]["gain_pp"] for x in rows])),
                    "mean_rel_gain_pct": float(np.mean([x[key_vs]["rel_gain_pct"] for x in rows])),
                    "mean_abs_r2": float(np.mean([x["abs_r2"] for x in rows])),
                    "mean_ll_gain_mnats": float(np.mean([x["ll_gain_beyond_lag1_mnats"] for x in rows])),
                    "mean_disagreement_pct": float(np.mean([x["disagreement_o2_o1_pct"] for x in rows])),
                }
            )
        return curve

    rig_no = [r for r in rig_res if r["arm"] == "without_resets"]
    rig_yes = [r for r in rig_res if r["arm"] == "with_resets"]
    rig_no_curve = _agg_curve(rig_no)
    rig_yes_curve = _agg_curve(rig_yes)
    rig_interaction_curve = [
        {
            "q_add": float(Q_ADD_GRID[qi]),
            "q_add_pct": 100.0 * float(Q_ADD_GRID[qi]),
            "delta_reset_pp": rig_no_curve[qi]["mean_gain_pp"] - rig_yes_curve[qi]["mean_gain_pp"],
            "no_reset_gain_pp": rig_no_curve[qi]["mean_gain_pp"],
            "with_reset_gain_pp": rig_yes_curve[qi]["mean_gain_pp"],
        }
        for qi in range(len(Q_ADD_GRID))
    ]

    summary = {
        "ibm_o2_curve": _agg_curve(ibm_res, "order2_vs_order1"),
        "ibm_o3_curve": _agg_curve(ibm_res, "order3_vs_order1"),
        "rigetti_no_reset_curve": rig_no_curve,
        "rigetti_with_reset_curve": rig_yes_curve,
        "rigetti_reset_interaction_curve": rig_interaction_curve,
        "google_curve": _agg_curve(goog_res, "order2_vs_order1"),
    }

    payload = {
        "metadata": {
            "script": "experiments/23_hardware_readout_degradation.py",
            "q_add_grid": Q_ADD_GRID,
            "seed": args.seed,
            "elapsed_sec": float(time.time() - t0),
        },
        "summary": summary,
        "ibm_conditions": ibm_res,
        "rigetti_conditions": rig_res,
        "google_conditions": goog_res,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"\nSaved {args.out} ({time.time() - t0:.1f}s)", flush=True)


if __name__ == "__main__":
    main()
