#!/usr/bin/env python3
"""Experiment 06: Rotated surface-code distance scaling (d = 3..15), dense
near-crossing threshold sweeps, binomial-MLE finite-size scaling (FSS) collapse,
2D (p, v) suppression regime map, and fixed-distance duration decay.

Uses ``renewal_qec.scaling``, ``renewal_qec.models``, and ``renewal_qec.fast_exchange``.

Pass ``--summarize-only`` to re-run all bootstrap Lambda=1 crossings, FSS fits,
per-round decay fits, and 5-category phase-diagram classifications directly from
``data/scaling_phase/`` and ``data/dense_thresholds/``.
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

import renewal_qec as rq

ROOT = Path(__file__).resolve().parents[1]
SCALING_CACHE = ROOT / "data" / "scaling_phase"
DENSE_CACHE = ROOT / "data" / "dense_thresholds"
OUT_PHASE_JSON = ROOT / "results" / "scaling_phase_diagram.json"
OUT_FSS_JSON = ROOT / "results" / "threshold_fss_validation.json"

P_BASE = 0.002
V_FIXED = 0.75
BP_ITERS = 20
DAMPING = 0.8

DISTANCES = [5, 7, 9, 11, 13, 15]
OLD_SH_P = [0.015, 0.025, 0.035, 0.045, 0.055, 0.065, 0.080]
OLD_IN_P = [0.020, 0.040, 0.060, 0.080, 0.100, 0.120]
NEW_SH_M1_P = [0.031, 0.034, 0.038, 0.041]
NEW_SH_FU_P = [0.062, 0.068, 0.072, 0.076]
NEW_IN_M1_P = [0.036, 0.039, 0.043, 0.047]
NEW_IN_FU_P = [0.074, 0.078, 0.082, 0.086]

SWEEP_B_P = [0.015, 0.025, 0.035, 0.045, 0.055, 0.070]
SWEEP_B_V = [0.0, 0.25, 0.50, 0.65, 0.75, 0.85]
SWEEP_B_D = [5, 7, 9, 11]
SWEEP_C_T = [3, 5, 7, 11, 15, 21]


def _run_chunk(job: tuple) -> str:
    from renewal_qec.fast_exchange import FastExchange, RotatedMemoryCircuit, stationary_coupled_block

    cache_root, tag, arm_mode, d, rounds, basis, shared, theta, p, v, ci, n_shots, seed = job
    out_p = Path(cache_root) / tag / f"c{ci:02d}.npz"
    if out_p.exists():
        return f"skip {tag}/c{ci:02d}"
    loc = rq.EdgeHMM.from_renewal(rq.lag_k_renewal_hazards(p, lag=2, return_prob=v))
    widths = (1, 2) if shared else (1,)
    laws_full = {w: stationary_coupled_block(loc, w, theta) for w in widths}
    circ = RotatedMemoryCircuit(d, rounds, P_BASE, basis)
    blocks = circ.horizontal_blocks(shared)
    det, obs = circ.sample(blocks, laws_full, n_shots, seed=seed)

    payload: dict[str, np.ndarray] = {}
    if arm_mode in ("all", "m1"):
        laws_m0 = {w: rq.markov_surrogate(laws_full[w], 0) for w in widths}
        laws_m1 = {w: rq.markov_surrogate(laws_full[w], 1) for w in widths}
        d0 = FastExchange(circ, blocks, laws_m0, iterations=BP_ITERS, always_pass2=True, msg_damping=DAMPING)
        p1 = d0.pass1_batch(det)
        payload["e0"] = (d0.decode_batch(det, pass1_cache=p1) != obs).astype(np.uint8)
        d1 = FastExchange(circ, blocks, laws_m1, iterations=BP_ITERS, always_pass2=True, msg_damping=DAMPING)
        payload["e1"] = (d1.decode_batch(det, pass1_cache=p1) != obs).astype(np.uint8)
        if arm_mode == "all":
            df = FastExchange(circ, blocks, laws_full, iterations=BP_ITERS, always_pass2=True, msg_damping=DAMPING)
            payload["ef"] = (df.decode_batch(det, pass1_cache=p1) != obs).astype(np.uint8)
    else:
        df = FastExchange(circ, blocks, laws_full, iterations=BP_ITERS, always_pass2=True, msg_damping=DAMPING)
        payload["ef"] = (df.decode_batch(det) != obs).astype(np.uint8)

    out_p.parent.mkdir(parents=True, exist_ok=True)
    tmp = out_p.with_suffix(".tmp.npz")
    np.savez_compressed(tmp, **payload)
    tmp.replace(out_p)
    return f"done {tag}/c{ci:02d}"


def _load_err_vec(cache_root: Path, tag: str, field: str) -> np.ndarray:
    files = sorted((cache_root / tag).glob("c*.npz"))
    assert files, f"Missing chunks for {cache_root / tag}"
    return np.concatenate([np.load(f)[field].astype(np.uint8) for f in files])


def _collect_series(regime: str, arm: str) -> tuple[list[float], dict[int, dict[float, tuple[int, int]]]]:
    if regime == "shared_x":
        old_pref, old_ps = "A_shx", OLD_SH_P
        new_ps = NEW_SH_M1_P if arm in ("spatial_only", "markov_1") else NEW_SH_FU_P
        new_pref = "shx_m1" if arm in ("spatial_only", "markov_1") else "shx_fu"
    else:
        old_pref, old_ps = "A_inz", OLD_IN_P
        new_ps = NEW_IN_M1_P if arm in ("spatial_only", "markov_1") else NEW_IN_FU_P
        new_pref = "inz_m1" if arm in ("spatial_only", "markov_1") else "inz_fu"
    field = {"spatial_only": "e0", "markov_1": "e1", "full_renewal": "ef"}[arm]

    all_ps = sorted(set(old_ps) | set(new_ps))
    counts: dict[int, dict[float, tuple[int, int]]] = {d: {} for d in DISTANCES}
    for d in DISTANCES:
        for p in all_ps:
            pcode = f"{int(round(p * 1000)):03d}"
            vecs = []
            if p in old_ps:
                vecs.append(_load_err_vec(SCALING_CACHE, f"{old_pref}_d{d:02d}_p{pcode}", field))
            if p in new_ps:
                vecs.append(_load_err_vec(DENSE_CACHE, f"{new_pref}_d{d:02d}_p{pcode}", field))
            v = np.concatenate(vecs)
            counts[d][p] = (int(v.sum()), int(len(v)))
    return all_ps, counts


def _classify_phase_diagram(n_boot: int = 2000, seed: int = 2026) -> dict:
    rng = np.random.default_rng(seed)
    xs = np.array([(d + 1.0) / 2.0 for d in SWEEP_B_D], dtype=float)
    xc = xs - xs.mean()
    denom = float(np.sum(xc * xc))
    cells_out = {}
    cat_counts: dict[str, int] = {}
    for p in SWEEP_B_P:
        for v in SWEEP_B_V:
            key = f"p{int(round(p * 1000)):03d}_v{int(round(v * 100)):02d}"
            e1_by_d = [_load_err_vec(SCALING_CACHE, f"B_{key}_d{d:02d}", "e1") for d in SWEEP_B_D]
            ef_by_d = [_load_err_vec(SCALING_CACHE, f"B_{key}_d{d:02d}", "ef") for d in SWEEP_B_D]
            n = len(e1_by_d[0])
            r1 = np.array([max(a.mean(), 0.5 / n) for a in e1_by_d])
            rf = np.array([max(a.mean(), 0.5 / n) for a in ef_by_d])
            lam1 = float(np.exp(-np.sum(xc * np.log(r1)) / denom))
            lamf = float(np.exp(-np.sum(xc * np.log(rf)) / denom))

            r1_b = np.empty((n_boot, len(SWEEP_B_D)), dtype=float)
            rf_b = np.empty((n_boot, len(SWEEP_B_D)), dtype=float)
            for di, (a1, af) in enumerate(zip(e1_by_d, ef_by_d)):
                probs = np.array([
                    int(((a1 == 0) & (af == 0)).sum()),
                    int(((a1 == 1) & (af == 0)).sum()),
                    int(((a1 == 0) & (af == 1)).sum()),
                    int(((a1 == 1) & (af == 1)).sum()),
                ], dtype=float) / n
                draws = rng.multinomial(n, probs, size=n_boot)
                r1_b[:, di] = np.maximum((draws[:, 1] + draws[:, 3]) / n, 0.5 / n)
                rf_b[:, di] = np.maximum((draws[:, 2] + draws[:, 3]) / n, 0.5 / n)
            l1_b = np.exp(-(np.log(r1_b) @ xc) / denom)
            lf_b = np.exp(-(np.log(rf_b) @ xc) / denom)
            l1_lo, l1_hi = float(np.percentile(l1_b, 2.5)), float(np.percentile(l1_b, 97.5))
            lf_lo, lf_hi = float(np.percentile(lf_b, 2.5)), float(np.percentile(lf_b, 97.5))

            if l1_lo > 1.0 and lf_lo > 1.0:
                cat = "both_sub_confirmed"
            elif lf_lo > 1.0 and l1_hi < 1.0:
                cat = "memory_stabilized_confirmed"
            elif lf_hi < 1.0 and l1_hi < 1.0:
                cat = "both_above_confirmed"
            elif lamf > 1.0 and lam1 < 1.0:
                cat = "memory_stabilized_uncertain"
            else:
                cat = "boundary_uncertain"
            cat_counts[cat] = cat_counts.get(cat, 0) + 1
            cells_out[key] = {
                "p": p, "v": v, "lambda_m1": lam1, "lambda_m1_ci95": [l1_lo, l1_hi],
                "lambda_full": lamf, "lambda_full_ci95": [lf_lo, lf_hi], "category": cat,
            }
    return {"n_boot": n_boot, "category_counts": cat_counts, "cells": cells_out}


def summarize_fss(n_boot_lam: int = 2000, n_boot_fss: int = 500, write_json: bool = False) -> dict:
    t0 = time.time()
    out: dict = {"regimes": {}}
    configs = [
        ("shared_x", (0.025, 0.045, 0.036), (0.055, 0.080, 0.072)),
        ("indep_z", (0.020, 0.060, 0.042), (0.060, 0.100, 0.081)),
    ]
    for reg, (m1_lo, m1_hi, m1_0), (fu_lo, fu_hi, fu_0) in configs:
        ps_m1, c_m1 = _collect_series(reg, "markov_1")
        ps_fu, c_fu = _collect_series(reg, "full_renewal")

        lam_x: dict[str, dict] = {"markov_1": {}, "full_renewal": {}}
        ratio_lam: dict[str, dict] = {}
        fss_out: dict[str, dict] = {"markov_1": {}, "full_renewal": {}, "ratio": {}}

        for dmin in (5, 7, 9):
            ds_sub = [d for d in DISTANCES if d >= dmin]
            tag = f"d{dmin}_15"
            r1 = rq.bootstrap_lambda_crossing(
                ps_m1, c_m1, ds_sub, n_boot=n_boot_lam, seed=10 + dmin, return_samples=True
            )
            rf = rq.bootstrap_lambda_crossing(
                ps_fu, c_fu, ds_sub, n_boot=n_boot_lam, seed=10 + dmin, return_samples=True
            )
            ml = min(len(r1["samples"]), len(rf["samples"]))
            rat_l = rf["samples"][:ml] / r1["samples"][:ml]
            lam_x["markov_1"][tag] = {k: v for k, v in r1.items() if k != "samples"}
            lam_x["full_renewal"][tag] = {k: v for k, v in rf.items() if k != "samples"}
            ratio_lam[tag] = {
                "pt": rf["p_th"] / r1["p_th"],
                "ci95": [float(np.percentile(rat_l, 2.5)), float(np.percentile(rat_l, 97.5))],
            }

            fm1 = rq.bootstrap_fss(
                ps_m1, c_m1, ds_sub, m1_lo, m1_hi, m1_0, "logistic_quad",
                n_boot=n_boot_fss, seed=300 + dmin, return_samples=True,
            )
            ffu = rq.bootstrap_fss(
                ps_fu, c_fu, ds_sub, fu_lo, fu_hi, fu_0, "logistic_quad",
                n_boot=n_boot_fss, seed=400 + dmin, return_samples=True,
            )
            rat_f = ffu["pc_samples"] / fm1["pc_samples"]
            fss_out["markov_1"][tag] = {k: v for k, v in fm1.items() if k != "pc_samples"}
            fss_out["full_renewal"][tag] = {k: v for k, v in ffu.items() if k != "pc_samples"}
            fss_out["ratio"][tag] = {
                "pt": ffu["p_c"] / fm1["p_c"],
                "ci95": [float(np.percentile(rat_f, 2.5)), float(np.percentile(rat_f, 97.5))],
            }

        out["regimes"][reg] = {"lambda_crossings": lam_x, "lambda_ratios": ratio_lam, "fss": fss_out}

    # Duration decay fit at fixed d=7
    r_m1 = [_load_err_vec(SCALING_CACHE, f"C_d07_T{T:02d}", "e1").mean() for T in SWEEP_C_T]
    r_fu = [_load_err_vec(SCALING_CACHE, f"C_d07_T{T:02d}", "ef").mean() for T in SWEEP_C_T]
    out["duration_d7"] = {
        "markov_1": rq.fit_per_round_error(np.array(SWEEP_C_T), np.array(r_m1)),
        "full_renewal": rq.fit_per_round_error(np.array(SWEEP_C_T), np.array(r_fu)),
    }
    out["phase_diagram_bootstrap"] = _classify_phase_diagram(n_boot=n_boot_lam, seed=2026)
    out["elapsed_s"] = round(time.time() - t0, 2)
    if write_json:
        OUT_FSS_JSON.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    return out


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--summarize-only", action="store_true", help="Re-run FSS & bootstrap from cached NPZs")
    parser.add_argument("--quick", action="store_true", help="Fast bootstrap (200 Lambda / 50 FSS resamples)")
    parser.add_argument("--workers", type=int, default=min(16, os.cpu_count() or 4))
    args = parser.parse_args()

    if not args.summarize_only:
        jobs = []
        for pi, p in enumerate(OLD_SH_P):
            for d in [3] + DISTANCES:
                csz = 256 if d >= 11 else 512
                for ci in range(1024 // csz):
                    jobs.append((str(SCALING_CACHE), f"A_shx_d{d:02d}_p{int(round(p*1000)):03d}", "all", d, d, "x", True, 0.60, p, V_FIXED, ci, csz, 100000 + d * 1000 + pi * 50 + ci * 997))
        for pi, p in enumerate(OLD_IN_P):
            for d in [3] + DISTANCES:
                csz = 256 if d >= 11 else 512
                for ci in range(1024 // csz):
                    jobs.append((str(SCALING_CACHE), f"A_inz_d{d:02d}_p{int(round(p*1000)):03d}", "all", d, d, "z", False, 0.0, p, V_FIXED, ci, csz, 200000 + d * 1000 + pi * 50 + ci * 997))
        for pi, p in enumerate(NEW_SH_M1_P):
            for d in DISTANCES:
                csz = 256 if d >= 11 else 512
                for ci in range(1024 // csz):
                    jobs.append((str(DENSE_CACHE), f"shx_m1_d{d:02d}_p{int(round(p*1000)):03d}", "m1", d, d, "x", True, 0.60, p, V_FIXED, ci, csz, 9100000 + d * 1000 + pi * 53 + ci * 1009))
        for pi, p in enumerate(NEW_SH_FU_P):
            for d in DISTANCES:
                csz = 256 if d >= 11 else 512
                for ci in range(1024 // csz):
                    jobs.append((str(DENSE_CACHE), f"shx_fu_d{d:02d}_p{int(round(p*1000)):03d}", "fu", d, d, "x", True, 0.60, p, V_FIXED, ci, csz, 9200000 + d * 1000 + pi * 53 + ci * 1009))
        for pi, p in enumerate(NEW_IN_M1_P):
            for d in DISTANCES:
                csz = 256 if d >= 11 else 512
                for ci in range(1024 // csz):
                    jobs.append((str(DENSE_CACHE), f"inz_m1_d{d:02d}_p{int(round(p*1000)):03d}", "m1", d, d, "z", False, 0.0, p, V_FIXED, ci, csz, 9300000 + d * 1000 + pi * 53 + ci * 1009))
        for pi, p in enumerate(NEW_IN_FU_P):
            for d in DISTANCES:
                csz = 256 if d >= 11 else 512
                for ci in range(1024 // csz):
                    jobs.append((str(DENSE_CACHE), f"inz_fu_d{d:02d}_p{int(round(p*1000)):03d}", "fu", d, d, "z", False, 0.0, p, V_FIXED, ci, csz, 9400000 + d * 1000 + pi * 53 + ci * 1009))
        ctx = multiprocessing.get_context("spawn")
        with ctx.Pool(args.workers) as pool:
            for _ in pool.imap_unordered(_run_chunk, jobs, chunksize=1):
                pass

    res = summarize_fss(
        n_boot_lam=200 if args.quick else 2000,
        n_boot_fss=50 if args.quick else 500,
        write_json=False,
    )
    print(f"Experiment 06 — Surface-Code Scaling & FSS Validation ({res['elapsed_s']:.1f}s)")
    for reg in ("shared_x", "indep_z"):
        rv = res["regimes"][reg]["fss"]
        fm1 = rv["markov_1"]["d5_15"]
        ffu = rv["full_renewal"]["d5_15"]
        rat = rv["ratio"]["d5_15"]
        print(
            f"  {reg:9s} FSS (d=5..15): M1={100*fm1['p_c']:.2f}% [{100*fm1['p_c_ci95'][0]:.2f}, {100*fm1['p_c_ci95'][1]:.2f}] "
            f"| Full={100*ffu['p_c']:.2f}% [{100*ffu['p_c_ci95'][0]:.2f}, {100*ffu['p_c_ci95'][1]:.2f}] "
            f"| ratio={rat['pt']:.2f}x [{rat['ci95'][0]:.2f}, {rat['ci95'][1]:.2f}]"
        )
    d7 = res["duration_d7"]
    print(
        f"  Fixed d=7 per-round eps_L: M1={d7['markov_1']['eps_per_round_pct']:.3f}% "
        f"-> Full={d7['full_renewal']['eps_per_round_pct']:.3f}% "
        f"({d7['markov_1']['eps_per_round_pct']/d7['full_renewal']['eps_per_round_pct']:.2f}x)"
    )
    print("  Phase diagram 5-category counts:", res["phase_diagram_bootstrap"]["category_counts"])


if __name__ == "__main__":
    main()
