#!/usr/bin/env python3
"""Experiment 17: Nested cross-hardware model-selection validation with snapshot-clustered CIs
and untouched confirmatory IBM configurations.

Eliminates optimistic oracle temporal-order selection by separating every condition into
three strict chronological partitions:
    Fit (40%) -> Order-Selection Validation (20%) -> Frozen Final Evaluation (40%)

Explicitly distinguishes and compares:
  1. Predetermined fixed-order controls: properly fitted per-chain/per-circuit lag-1,
     fixed lag-2, and fixed lag-3 extensions.
  2. Deployable frozen selectors chosen strictly before accessing final evaluation labels:
       - ``frozen_unlabeled``: selects temporal order using strictly unlabeled detector
         log-loss gain + reference-decoder disagreement safety guard.
       - ``frozen_val_labeled``: selects temporal order minimizing logical error on the
         20% validation split (requiring one-sided McNemar p <= 0.05 over lag-1).
  3. Retrospective oracle upper benchmark: best fixed order on the 40% final evaluation
     split (explicitly reported as an upper benchmark, NOT a deployable algorithm).

Hierarchy & Confirmatory Scope:
  - IBM Heron (previously inspected d=r configs, 12 conditions): snapshot-level cluster
    bootstrap over calibration snapshots (resampling all parallel chains within a snapshot
    together!) to account for shared calibration states.
  - IBM Heron UNTOUCHED confirmatory configs (d9_r7, d11_r7, d11_r9 across ibm_kingston,
    ibm_pittsburgh, ibm_fez; 9 never-previously-inspected conditions, ~55 snapshots!):
    evaluated with the exact frozen selector rules established above.
  - Rigetti Ankaa-2 (10 matched circuits) & Google Willow 2024 / 2026 / Dynamic 2025:
    nested 40/20/40 chronological evaluation (explicitly documented as retrospective on
    previously inspected datasets).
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
OUT_JSON = ROOT / "results" / "nested_cross_hardware.json"


def _load_module(name: str, rel_path: str):
    sp = importlib.util.spec_from_file_location(name, ROOT / rel_path)
    mod = importlib.util.module_from_spec(sp)
    sp.loader.exec_module(mod)
    return mod


def _snapshot_cluster_bootstrap(
    snap_ref_errs: list[np.ndarray],
    snap_cand_errs: list[np.ndarray],
    n_boot: int = 5000,
    seed: int = 0,
) -> dict[str, Any]:
    """Snapshot-level cluster bootstrap (resamples whole calibration snapshots with all their
    parallel qubit chains jointly!). Falls back to contiguous block bootstrap when < 4 snapshots."""
    n_snaps = len(snap_ref_errs)
    all_ref = np.concatenate(snap_ref_errs)
    all_cand = np.concatenate(snap_cand_errs)
    ref_pct = 100.0 * float(all_ref.mean())
    cand_pct = 100.0 * float(all_cand.mean())
    gain_pp = ref_pct - cand_pct

    # Always compute contiguous block bootstrap for comparison
    blk_boot = rq.stratified_block_bootstrap(
        [(all_ref, all_cand)], block_size=min(500, max(50, len(all_ref) // 20)), n_boot=n_boot, seed=seed
    )

    if n_snaps >= 3:
        rng = np.random.default_rng(seed + 999)
        ns = np.array([len(x) for x in snap_ref_errs], dtype=np.float64)
        diffs_sum = np.array([float((r.astype(np.int8) - c.astype(np.int8)).sum()) for r, c in zip(snap_ref_errs, snap_cand_errs)])
        idx = rng.integers(0, n_snaps, size=(n_boot, n_snaps))
        boot_gains = 100.0 * (diffs_sum[idx].sum(axis=1) / ns[idx].sum(axis=1))
        ci = [float(np.quantile(boot_gains, 0.025)), float(np.quantile(boot_gains, 0.975))]
        p_two = float(min(1.0, 2.0 * min(np.mean(boot_gains <= 0.0), np.mean(boot_gains >= 0.0))))
        # Also per-snapshot gain distribution
        snap_gains = [100.0 * float(r.mean() - c.mean()) for r, c in zip(snap_ref_errs, snap_cand_errs)]
        return {
            "n_snapshots": n_snaps,
            "n_shots": int(len(all_ref)),
            "ref_err_pct": ref_pct,
            "cand_err_pct": cand_pct,
            "gain_pp": gain_pp,
            "rel_gain_pct": float(100.0 * gain_pp / ref_pct) if ref_pct > 1e-9 else 0.0,
            "cluster_ci95_pp": ci,
            "cluster_p_two": p_two,
            "block_ci95_pp": blk_boot["boot_ci95_pp"],
            "block_p_two": float(blk_boot["boot_p_two"]),
            "snapshots_positive": int(sum(1 for g in snap_gains if g > 0.0)),
        }
    return {
        "n_snapshots": n_snaps,
        "n_shots": int(len(all_ref)),
        "ref_err_pct": ref_pct,
        "cand_err_pct": cand_pct,
        "gain_pp": gain_pp,
        "rel_gain_pct": float(100.0 * gain_pp / ref_pct) if ref_pct > 1e-9 else 0.0,
        "cluster_ci95_pp": blk_boot["boot_ci95_pp"],
        "cluster_p_two": float(blk_boot["boot_p_two"]),
        "block_ci95_pp": blk_boot["boot_ci95_pp"],
        "block_p_two": float(blk_boot["boot_p_two"]),
        "snapshots_positive": None,
    }


def _eval_ibm_nested_job(job: tuple[str, str, bool, int]) -> dict[str, Any]:
    backend, cfg_dir, is_confirmatory, seed = job
    exp14 = _load_module("exp14", "experiments/14_cross_hardware_benchmark.py")
    ibm_root = RAW_EXT / "ibm_20768087" / backend / cfg_dir
    job_paths = sorted(ibm_root.glob("job_*/bitstrings.json"))

    snap_errs: dict[str, list[np.ndarray]] = {
        "order_1": [],
        "order_2": [],
        "order_3": [],
        "frozen_unlabeled": [],
        "frozen_val_labeled": [],
    }
    sel_counts_unlab = {1: 0, 2: 0, 3: 0}
    sel_counts_val = {1: 0, 2: 0, 3: 0}
    d_val, r_val = 0, 0
    n_chains_total = 0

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
                obs = (data[:, 0] ^ ls).astype(np.uint8)
                chain_dets.setdefault(dk, []).append(det)
                chain_obs.setdefault(dk, []).append(obs)

        s_o1, s_o2, s_o3, s_un, s_vl = [], [], [], [], []
        for dk in sorted(chain_dets):
            d_list, o_list = chain_dets[dk], chain_obs[dk]
            # Preserve symmetric logical-state interleaving within each chronological partition!
            if len(d_list) == 2 and len(d_list[0]) == len(d_list[1]):
                n0 = len(d_list[0])
                i_f = int(0.40 * n0)
                i_v = int(0.60 * n0)
                df = np.concatenate([d_list[0][:i_f], d_list[1][:i_f]], axis=0)
                dv = np.concatenate([d_list[0][i_f:i_v], d_list[1][i_f:i_v]], axis=0)
                ov = np.concatenate([o_list[0][i_f:i_v], o_list[1][i_f:i_v]], axis=0)
                dt = np.concatenate([d_list[0][i_v:], d_list[1][i_v:]], axis=0)
                ot = np.concatenate([o_list[0][i_v:], o_list[1][i_v:]], axis=0)
            else:
                dc = np.concatenate(d_list, axis=0)
                oc = np.concatenate(o_list, axis=0)
                n0 = len(oc)
                i_f, i_v = int(0.40 * n0), int(0.60 * n0)
                df, dv, ov, dt, ot = dc[:i_f], dc[i_f:i_v], oc[i_f:i_v], dc[i_v:], oc[i_v:]

            if len(ot) < 100:
                continue
            n_chains_total += 1
            _, t_len, n_chk = df.shape
            yf = df.reshape(len(df), t_len * n_chk)
            yv = dv.reshape(len(dv), t_len * n_chk)
            yt = dt.reshape(len(dt), t_len * n_chk)

            mu = yf.mean(axis=0).astype(float)
            yc = yf.astype(float) - mu[None, :]
            cov = (yc.T @ yc) / float(len(yf))

            dems = {
                1: exp14._build_ibm_rep_dem(mu, cov, t_len, n_chk, max_dt=1),
                2: exp14._build_ibm_rep_dem(mu, cov, t_len, n_chk, max_dt=2),
                3: exp14._build_ibm_rep_dem(mu, cov, t_len, n_chk, max_dt=min(3, t_len - 1)),
            }
            ms = {k: pymatching.Matching.from_detector_error_model(dems[k]) for k in (1, 2, 3)}
            pv = {k: ms[k].decode_batch(yv)[:, 0].astype(np.uint8) for k in (1, 2, 3)}
            pt = {k: ms[k].decode_batch(yt)[:, 0].astype(np.uint8) for k in (1, 2, 3)}
            ev = {k: (pv[k] != ov).astype(np.uint8) for k in (1, 2, 3)}
            et = {k: (pt[k] != ot).astype(np.uint8) for k in (1, 2, 3)}

            # Selector 1 (strictly unlabeled): compute out-of-sample lag-1, lag-2, lag-3 detector log-loss on dv!
            ts = exp14._temporal_spectrum_and_models(df, dv)
            ll_gt1_mnats = 1e3 * float(ts["ll_gain_beyond_lag1"])
            # Also check lag-3 vs lag-2 autocorrelation strictly on df
            r2 = abs(float(ts["spectrum"].get("2", 0.0)))
            r3 = abs(float(ts["spectrum"].get("3", 0.0)))
            if ll_gt1_mnats > 1.5:
                # Choose order 3 if lag-3 correlation retains >=70% of lag-2 strength and is >= 0.05, else order 2
                ord_unlab = 3 if (r3 >= 0.70 * r2 and r3 >= 0.05 and t_len >= 4) else 2
            else:
                ord_unlab = 1
            sel_counts_unlab[ord_unlab] += 1

            # Selector 2 (validation-labeled on 20% split): pick order in {2,3} with lowest val error ONLY if
            # significantly better than order 1 (one-sided McNemar p <= 0.05), else stick to order 1!
            best_ext = 2 if ev[2].mean() <= ev[3].mean() else 3
            gate = rq.labeled_calibration_gate(ev[1], ev[best_ext], alpha=0.05, min_gain=0.0)
            ord_val = best_ext if gate["deploy_candidate"] else 1
            sel_counts_val[ord_val] += 1

            s_o1.append(et[1])
            s_o2.append(et[2])
            s_o3.append(et[3])
            s_un.append(et[ord_unlab])
            s_vl.append(et[ord_val])

        if s_o1:
            snap_errs["order_1"].append(np.concatenate(s_o1))
            snap_errs["order_2"].append(np.concatenate(s_o2))
            snap_errs["order_3"].append(np.concatenate(s_o3))
            snap_errs["frozen_unlabeled"].append(np.concatenate(s_un))
            snap_errs["frozen_val_labeled"].append(np.concatenate(s_vl))

    c_o2 = _snapshot_cluster_bootstrap(snap_errs["order_1"], snap_errs["order_2"], seed=seed + 1)
    c_o3 = _snapshot_cluster_bootstrap(snap_errs["order_1"], snap_errs["order_3"], seed=seed + 2)
    c_un = _snapshot_cluster_bootstrap(snap_errs["order_1"], snap_errs["frozen_unlabeled"], seed=seed + 3)
    c_vl = _snapshot_cluster_bootstrap(snap_errs["order_1"], snap_errs["frozen_val_labeled"], seed=seed + 4)

    # Retrospective oracle upper benchmark (best fixed order in {1, 2, 3} on test set)
    oracle_ord = 1
    oracle_res = {"gain_pp": 0.0, "cand_err_pct": c_o2["ref_err_pct"], "rel_gain_pct": 0.0}
    for k, cr in [(2, c_o2), (3, c_o3)]:
        if cr["gain_pp"] > oracle_res["gain_pp"]:
            oracle_ord = k
            oracle_res = cr

    print(
        f"  [IBM {'CONF' if is_confirmatory else 'ORIG'} {backend:14s} {cfg_dir:7s} ({len(snap_errs['order_1']):2d} snaps)] "
        f"o1={c_o2['ref_err_pct']:.2f}% | fix2={c_o2['gain_pp']:+.3f}pp fix3={c_o3['gain_pp']:+.3f}pp | "
        f"unlab={c_un['gain_pp']:+.3f}pp (CI {c_un['cluster_ci95_pp']}) | "
        f"valLab={c_vl['gain_pp']:+.3f}pp (CI {c_vl['cluster_ci95_pp']}) | oracle(k={oracle_ord})={oracle_res['gain_pp']:+.3f}pp",
        flush=True,
    )

    return {
        "condition_id": f"{backend}_{cfg_dir}",
        "manufacturer": "IBM",
        "device": backend,
        "config": cfg_dir,
        "distance": d_val,
        "rounds": r_val,
        "split_role": "untouched_confirmatory" if is_confirmatory else "nested_retrospective",
        "n_snapshots": len(snap_errs["order_1"]),
        "n_chains": n_chains_total,
        "n_final_test_shots": c_o2["n_shots"],
        "selection_counts_unlabeled": sel_counts_unlab,
        "selection_counts_val_labeled": sel_counts_val,
        "fixed_order2_vs_order1": c_o2,
        "fixed_order3_vs_order1": c_o3,
        "frozen_unlabeled_vs_order1": c_un,
        "frozen_val_labeled_vs_order1": c_vl,
        "retrospective_oracle_best_order": oracle_ord,
        "retrospective_oracle_gain_pp": float(oracle_res["gain_pp"]),
        "retrospective_oracle_rel_gain_pct": float(oracle_res["rel_gain_pct"]),
    }


def _eval_rigetti_nested(seed: int) -> list[dict[str, Any]]:
    exp18 = _load_module("exp18", "experiments/18_rigetti_reset_intervention.py")
    exp14 = _load_module("exp14", "experiments/14_cross_hardware_benchmark.py")
    rig_dir = RAW_EXT / "rigetti_15364358" / "extracted_npz"
    out = []
    for fp in sorted(rig_dir.glob("*.npz")):
        dat = np.load(fp)
        rnum = int(dat["rounds"])
        ur = bool(dat["use_resets"])
        if rnum not in (8, 12, 16, 20, 24):
            continue
        arm = "with_resets" if ur else "without_resets"
        circ = stim.Circuit(str(dat["stim_circuit"]))
        dets, obs = circ.compile_m2d_converter().convert(measurements=dat["hard"].astype(np.bool_), separate_observables=True)
        obs = obs[:, 0].astype(np.uint8)
        n = len(obs)
        i_f, i_v = int(0.40 * n), int(0.60 * n)
        df, dv, ov, dt, ot = dets[:i_f], dets[i_f:i_v], obs[i_f:i_v], dets[i_v:], obs[i_v:]
        _, dems = exp18._build_base_and_spitz_dems(circ, df)
        ms = {k: pymatching.Matching.from_detector_error_model(dems[k]) for k in (1, 2, 3)}
        ev = {k: (ms[k].decode_batch(dv)[:, 0].astype(np.uint8) != ov).astype(np.uint8) for k in (1, 2, 3)}
        et = {k: (ms[k].decode_batch(dt)[:, 0].astype(np.uint8) != ot).astype(np.uint8) for k in (1, 2, 3)}

        # Unlabeled temporal log-loss gain on dv
        coords = circ.get_detector_coordinates()
        by_xy: dict[tuple[float, float], dict[int, int]] = {}
        for di in range(circ.num_detectors):
            x, y, t = coords[di][:3]
            by_xy.setdefault((float(x), float(y)), {})[int(round(t))] = di
        sites = sorted(by_xy.keys())
        ts_c = sorted(set.intersection(*(set(by_xy[s].keys()) for s in sites)))
        gf = np.stack([df[:, [by_xy[s][t] for s in sites]] for t in ts_c], axis=1)
        gv = np.stack([dv[:, [by_xy[s][t] for s in sites]] for t in ts_c], axis=1)
        t_st = exp14._temporal_spectrum_and_models(gf, gv)
        # Unlabeled selector: pick order 2 only when lag-2 autocorr > 0.06 and ll_gain > 2.5 mnats
        ord_unlab = 2 if (t_st["abs_r2"] > 0.06 and 1e3 * t_st["ll_gain_beyond_lag1"] > 2.5) else 1
        # Validation-labeled selector on 20% split
        best_ext = 2 if ev[2].mean() <= ev[3].mean() else 3
        gate = rq.labeled_calibration_gate(ev[1], ev[best_ext], alpha=0.05, min_gain=0.0)
        ord_val = best_ext if gate["deploy_candidate"] else 1

        c_o2 = rq.stratified_block_bootstrap([(et[1], et[2])], block_size=500, n_boot=3000, seed=seed + rnum)
        c_o3 = rq.stratified_block_bootstrap([(et[1], et[3])], block_size=500, n_boot=3000, seed=seed + rnum + 1)
        c_un = rq.stratified_block_bootstrap([(et[1], et[ord_unlab])], block_size=500, n_boot=3000, seed=seed + rnum + 2)
        c_vl = rq.stratified_block_bootstrap([(et[1], et[ord_val])], block_size=500, n_boot=3000, seed=seed + rnum + 3)

        oracle_ord = 1
        oracle_gain = 0.0
        for k, cr in [(2, c_o2), (3, c_o3)]:
            if cr["delta_pp"] > oracle_gain:
                oracle_ord = k
                oracle_gain = float(cr["delta_pp"])

        out.append(
            {
                "condition_id": f"rigetti_{arm}_r{rnum:02d}",
                "manufacturer": "Rigetti",
                "arm": arm,
                "rounds": rnum,
                "split_role": "nested_retrospective",
                "n_final_test_shots": len(ot),
                "lag1_err_pct": 100.0 * float(et[1].mean()),
                "selected_order_unlabeled": ord_unlab,
                "selected_order_val_labeled": ord_val,
                "fixed_order2_gain_pp": float(c_o2["delta_pp"]),
                "fixed_order2_ci95_pp": c_o2["boot_ci95_pp"],
                "fixed_order3_gain_pp": float(c_o3["delta_pp"]),
                "frozen_unlabeled_gain_pp": float(c_un["delta_pp"]),
                "frozen_unlabeled_ci95_pp": c_un["boot_ci95_pp"],
                "frozen_val_labeled_gain_pp": float(c_vl["delta_pp"]),
                "frozen_val_labeled_ci95_pp": c_vl["boot_ci95_pp"],
                "retrospective_oracle_best_order": oracle_ord,
                "retrospective_oracle_gain_pp": oracle_gain,
            }
        )
    return sorted(out, key=lambda x: (x["arm"], x["rounds"]))


def _eval_google_nested(seed: int) -> list[dict[str, Any]]:
    """Nested 40/20/40 chronological evaluation on Google 2024 Willow, 2026 RL, & 2025 Dynamic."""
    exp12 = _load_module("exp12", "experiments/12_adaptive_hardware.py")
    raw_105 = exp12._resolve_raw_dir("google_105Q_surface_code_d3_d5_d7")
    raw_2026 = exp12._resolve_raw_dir("google_2026_rl_qec/surface_code_distance_3_5_7")
    dyn_dir = RAW_EXT / "google_14238907"

    specs = []
    # 4 representative 2024 Willow memories
    for patch, basis, rdir in [("d5_at_q6_5", "Z", "r50"), ("d5_at_q6_5", "X", "r50"), ("d7_at_q6_7", "Z", "r70"), ("d7_at_q6_7", "X", "r70")]:
        specs.append((f"g24_{patch}_{basis}_{rdir}", raw_105 / patch / basis / rdir, "decoding_results/correlated_matching_decoder_with_rl_optimized_prior/error_model.dem"))
    # 4 representative 2026 RL memories (SI1000 & Freq on RL fine-tuned)
    for p_lbl, dem_rel in [("SI1000", "decoding_results/sparse_blossom_decoder_with_si1000_prior/error_model.dem"), ("Freq", "decoding_results/tesseract_decoder_with_frequency_calibrated_prior/error_model.dem")]:
        for basis in ("Z", "X"):
            specs.append((f"g26_{p_lbl}_rl_{basis}", raw_2026 / "traditional_calibration_and_rl_fine_tuning" / "d7_0+0j" / basis / "r070", dem_rel))
    # 4 representative 2025 dynamic circuits
    for p_circ in sorted(dyn_dir.rglob("circuit_ideal.stim")):
        cdir = p_circ.parent
        dem_p = cdir / "decoding_results" / "correlated_matching_decoder_with_rl_optimized_prior" / "error_model.dem"
        if dem_p.exists() and (cdir / "detection_events.b8").exists():
            rel = "_".join(cdir.relative_to(dyn_dir).parts)
            specs.append((f"g25_{rel}", cdir, str(dem_p.relative_to(cdir))))

    out = []
    for idx, (cid, cdir, dem_rel) in enumerate(specs):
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
        _, det_s, det_t, _, n_t, sites, site_dets, xy_to_t = exp12._extract_site_geometry(circ)
        edges = exp12._parse_dem_edges(dem1, det_s, det_t)
        spitz_e, _ = exp12._fit_spitz_lag23_edges(df, sites, xy_to_t, n_t)
        dem2 = exp12._scale_dem(edges, np.ones(len(sites)), extra_edges=spitz_e)
        m1, uc1 = exp12._make_matcher(dem1)
        m2, uc2 = exp12._make_matcher(dem2)
        pv1 = exp12._decode(m1, dv, uc1)
        pv2 = exp12._decode(m2, dv, uc2)
        pt1 = exp12._decode(m1, dt, uc1)
        pt2 = exp12._decode(m2, dt, uc2)
        ev1, ev2 = (pv1 != ov).astype(np.uint8), (pv2 != ov).astype(np.uint8)
        et1, et2 = (pt1 != ot).astype(np.uint8), (pt2 != ot).astype(np.uint8)

        # Unlabeled safety-guarded selector (requires U_dis <= 0.5%)
        dis_cnt = int(np.sum(pv1 != pv2))
        rg = rq.ReferenceDecoderSafetyGuard(eps_safe=0.005, alpha_safe=0.05).evaluate(dis_cnt, len(ov))
        sel_unlab = 2 if (len(spitz_e) > 0 and rg["deploy_candidate"]) else 1

        # Validation-labeled selector (one-sided McNemar on 20% val split)
        gate = rq.labeled_calibration_gate(ev1, ev2, alpha=0.05, min_gain=0.0)
        sel_val = 2 if gate["deploy_candidate"] else 1

        c_o2 = rq.stratified_block_bootstrap([(et1, et2)], block_size=500, n_boot=3000, seed=seed + idx * 10)
        c_un = rq.stratified_block_bootstrap([(et1, et2 if sel_unlab == 2 else et1)], block_size=500, n_boot=3000, seed=seed + idx * 10 + 1)
        c_vl = rq.stratified_block_bootstrap([(et1, et2 if sel_val == 2 else et1)], block_size=500, n_boot=3000, seed=seed + idx * 10 + 2)

        out.append(
            {
                "condition_id": cid,
                "manufacturer": "Google",
                "split_role": "nested_retrospective",
                "n_final_test_shots": len(ot),
                "ref_err_pct": 100.0 * float(et1.mean()),
                "selected_order_unlabeled": sel_unlab,
                "selected_order_val_labeled": sel_val,
                "fixed_spitz_gain_pp": float(c_o2["delta_pp"]),
                "fixed_spitz_ci95_pp": c_o2["boot_ci95_pp"],
                "frozen_unlabeled_gain_pp": float(c_un["delta_pp"]),
                "frozen_val_labeled_gain_pp": float(c_vl["delta_pp"]),
                "retrospective_oracle_gain_pp": max(0.0, float(c_o2["delta_pp"])),
            }
        )
    return out


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=16)
    parser.add_argument("--seed", type=int, default=20261220)
    parser.add_argument("--out", type=Path, default=OUT_JSON)
    args = parser.parse_args()

    t0 = time.time()
    print("=== Experiment 17: Nested Cross-Hardware Validation & Untouched IBM Confirmatory Evaluation ===", flush=True)

    # IBM: 12 original d=r configs + 9 UNTOUCHED confirmatory configs (d9_r7, d11_r7, d11_r9)!
    ibm_jobs = []
    for dev in ("ibm_kingston", "ibm_pittsburgh", "ibm_fez"):
        for cfg in ("d5_r5", "d7_r7", "d9_r9", "d11_r11"):
            if (RAW_EXT / "ibm_20768087" / dev / cfg).exists():
                ibm_jobs.append((dev, cfg, False, args.seed + len(ibm_jobs) * 100))
        for cfg in ("d9_r7", "d11_r7", "d11_r9"):
            if (RAW_EXT / "ibm_20768087" / dev / cfg).exists():
                ibm_jobs.append((dev, cfg, True, args.seed + 50000 + len(ibm_jobs) * 100))

    ibm_res = []
    with ProcessPoolExecutor(max_workers=min(args.workers, len(ibm_jobs))) as ex:
        for res in ex.map(_eval_ibm_nested_job, ibm_jobs):
            ibm_res.append(res)

    rig_res = _eval_rigetti_nested(args.seed + 100000)
    goog_res = _eval_google_nested(args.seed + 200000)

    # Summary comparison: fixed lag-2 vs frozen unlabeled vs frozen val-labeled vs retrospective oracle
    ibm_orig = [r for r in ibm_res if r["split_role"] == "nested_retrospective"]
    ibm_conf = [r for r in ibm_res if r["split_role"] == "untouched_confirmatory"]
    summary = {
        "ibm_nested_retrospective_12c": {
            "n_conditions": len(ibm_orig),
            "total_final_test_shots": sum(r["n_final_test_shots"] for r in ibm_orig),
            "mean_fixed_order2_gain_pp": float(np.mean([r["fixed_order2_vs_order1"]["gain_pp"] for r in ibm_orig])),
            "mean_fixed_order3_gain_pp": float(np.mean([r["fixed_order3_vs_order1"]["gain_pp"] for r in ibm_orig])),
            "mean_frozen_unlabeled_gain_pp": float(np.mean([r["frozen_unlabeled_vs_order1"]["gain_pp"] for r in ibm_orig])),
            "mean_frozen_val_labeled_gain_pp": float(np.mean([r["frozen_val_labeled_vs_order1"]["gain_pp"] for r in ibm_orig])),
            "mean_retrospective_oracle_gain_pp": float(np.mean([r["retrospective_oracle_gain_pp"] for r in ibm_orig])),
            "cluster_ci_positive_count_unlabeled": int(sum(1 for r in ibm_orig if r["frozen_unlabeled_vs_order1"]["cluster_ci95_pp"][0] > 0.0)),
            "cluster_ci_positive_count_val_labeled": int(sum(1 for r in ibm_orig if r["frozen_val_labeled_vs_order1"]["cluster_ci95_pp"][0] > 0.0)),
        },
        "ibm_untouched_confirmatory_9c": {
            "n_conditions": len(ibm_conf),
            "total_final_test_shots": sum(r["n_final_test_shots"] for r in ibm_conf),
            "mean_fixed_order2_gain_pp": float(np.mean([r["fixed_order2_vs_order1"]["gain_pp"] for r in ibm_conf])),
            "mean_fixed_order3_gain_pp": float(np.mean([r["fixed_order3_vs_order1"]["gain_pp"] for r in ibm_conf])),
            "mean_frozen_unlabeled_gain_pp": float(np.mean([r["frozen_unlabeled_vs_order1"]["gain_pp"] for r in ibm_conf])),
            "mean_frozen_val_labeled_gain_pp": float(np.mean([r["frozen_val_labeled_vs_order1"]["gain_pp"] for r in ibm_conf])),
            "mean_retrospective_oracle_gain_pp": float(np.mean([r["retrospective_oracle_gain_pp"] for r in ibm_conf])),
            "cluster_ci_positive_count_unlabeled": int(sum(1 for r in ibm_conf if r["frozen_unlabeled_vs_order1"]["cluster_ci95_pp"][0] > 0.0)),
            "cluster_ci_positive_count_val_labeled": int(sum(1 for r in ibm_conf if r["frozen_val_labeled_vs_order1"]["cluster_ci95_pp"][0] > 0.0)),
        },
        "rigetti_nested_10c": {
            "without_resets_mean_unlabeled_pp": float(np.mean([r["frozen_unlabeled_gain_pp"] for r in rig_res if r["arm"] == "without_resets"])),
            "without_resets_mean_val_labeled_pp": float(np.mean([r["frozen_val_labeled_gain_pp"] for r in rig_res if r["arm"] == "without_resets"])),
            "with_resets_mean_unlabeled_pp": float(np.mean([r["frozen_unlabeled_gain_pp"] for r in rig_res if r["arm"] == "with_resets"])),
            "with_resets_mean_val_labeled_pp": float(np.mean([r["frozen_val_labeled_gain_pp"] for r in rig_res if r["arm"] == "with_resets"])),
        },
        "google_nested": {
            "n_conditions": len(goog_res),
            "mean_fixed_spitz_gain_pp": float(np.mean([r["fixed_spitz_gain_pp"] for r in goog_res])),
            "mean_frozen_unlabeled_gain_pp": float(np.mean([r["frozen_unlabeled_gain_pp"] for r in goog_res])),
            "mean_frozen_val_labeled_gain_pp": float(np.mean([r["frozen_val_labeled_gain_pp"] for r in goog_res])),
        },
    }

    payload = {
        "metadata": {
            "script": "experiments/17_nested_cross_hardware.py",
            "partition_scheme": "chronological_40_fit_20_select_40_final_test",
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
    print(f"\nSaved {args.out} ({time.time()-t0:.1f}s)")


if __name__ == "__main__":
    main()
