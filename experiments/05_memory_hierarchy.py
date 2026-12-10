#!/usr/bin/env python3
"""Experiment 05: Controlled 7/8-arm temporal memory-length hierarchy across
40,960 paired rotated surface-code circuits (4 regimes x 5 distances x 16 batches).

Uses ``renewal_qec.models`` (exact stationary Markov-k surrogates) and
``renewal_qec.fast_exchange`` (matched 2-pass density-ratio BP + PyMatching).

Pass ``--summarize-only`` to re-aggregate directly from ``data/memory_hierarchy/``
into ``results/memory_hierarchy_summary.json`` in <1 second.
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
from scipy.stats import t as student_t

import renewal_qec as rq

ROOT = Path(__file__).resolve().parents[1]
OUT_JSON = ROOT / "results" / "memory_hierarchy_summary.json"
CACHE_DIR = ROOT / "data" / "memory_hierarchy"

N_BATCHES = 16
SHOTS_PER_BATCH = 128
CAL_SHOTS = 16384
DAMPING = 0.8
BP_ITERS = 20

REGIMES = {
    "lag2_shared_x": {
        "kind": "lag_k", "lag": 2, "v": 0.75, "p": 0.03, "theta": 0.60,
        "p_base": 0.002, "basis": "x", "shared": True, "distances": [3, 5, 7, 9, 11],
        "include_markov3": False,
    },
    "lag2_indep_x": {
        "kind": "lag_k", "lag": 2, "v": 0.75, "p": 0.03, "theta": 0.00,
        "p_base": 0.002, "basis": "x", "shared": False, "distances": [3, 5, 7, 9, 11],
        "include_markov3": False,
    },
    "lag3_shared_x": {
        "kind": "lag_k", "lag": 3, "v": 0.75, "p": 0.03, "theta": 0.60,
        "p_base": 0.002, "basis": "x", "shared": True, "distances": [3, 5, 7, 9, 11],
        "include_markov3": True,
    },
    "nominal_shared_x": {
        "kind": "burst", "lag": 2, "h0": 0.40, "h1": 0.10, "p": 0.03, "theta": 0.60,
        "p_base": 0.003, "basis": "x", "shared": True, "distances": [3, 5, 7, 9, 11],
        "include_markov3": False,
    },
}


def _true_hazards(spec: dict) -> np.ndarray:
    if spec["kind"] == "lag_k":
        return rq.lag_k_renewal_hazards(spec["p"], spec["lag"], spec["v"])
    return rq.burst_hazards(spec["p"], spec["h0"], spec["h1"])


def _arm_list(spec: dict) -> list[str]:
    arms = ["independent"]
    if spec["shared"]:
        arms.append("spatial_only")
    arms += ["markov_1", "markov_2"]
    if spec["include_markov3"]:
        arms.append("markov_3")
    arms += ["renewal_fit", "hmm_fit", "oracle"]
    return arms


def _run_batch(job: tuple[str, int]) -> str:
    from renewal_qec.fast_exchange import (
        FastExchange,
        RotatedMemoryCircuit,
        fit_syndrome_only_renewal_and_hmm,
        stationary_coupled_block,
    )

    reg_name, batch_idx = job
    out_p = CACHE_DIR / reg_name / f"b{batch_idx:02d}.npz"
    if out_p.exists():
        return f"skip {reg_name} b{batch_idx:02d}"

    spec = REGIMES[reg_name]
    loc_true = rq.EdgeHMM.from_renewal(_true_hazards(spec))
    shared = spec["shared"]
    widths = (1, 2) if shared else (1,)
    laws_true = {w: stationary_coupled_block(loc_true, w, spec["theta"]) for w in widths}

    max_ord = 3 if spec["include_markov3"] else 2
    surr = {
        order: {w: rq.markov_surrogate(laws_true[w], order) for w in widths}
        for order in range(0, max_ord + 1)
    }

    reg_seed = sum(ord(c) * (i + 1) for i, c in enumerate(reg_name)) * 1000
    ccal = RotatedMemoryCircuit(5, spec["lag"] + 8, spec["p_base"], spec["basis"])
    bcal = ccal.horizontal_blocks(shared)
    y_cal, _ = ccal.sample(bcal, laws_true, CAL_SHOTS, seed=reg_seed + batch_idx * 37 + 1)
    ren_laws, hmm_laws, diag = fit_syndrome_only_renewal_and_hmm(
        ccal, bcal, y_cal, max_lag=spec["lag"], shared=shared, seed=reg_seed + batch_idx * 37 + 2
    )

    arms = _arm_list(spec)
    payload: dict[str, np.ndarray] = {
        "ren_hazards": np.array(diag["ren_hazards"], dtype=float),
        "ren_theta": np.array([diag["ren_theta"]], dtype=float),
        "hmm_theta": np.array([diag["hmm_theta"]], dtype=float),
    }

    for d in spec["distances"]:
        rounds = max(d, 5) if spec["lag"] == 3 else d
        circ = RotatedMemoryCircuit(d, rounds, spec["p_base"], spec["basis"])
        blks_sh = circ.horizontal_blocks(shared)
        blks_in = circ.horizontal_blocks(False)
        det, obs = circ.sample(
            blks_sh, laws_true, SHOTS_PER_BATCH, seed=reg_seed + d * 10000 + batch_idx * 101 + 7
        )
        errs = np.zeros((len(arms), SHOTS_PER_BATCH), dtype=np.uint8)
        p1_shared = None
        for ai, aname in enumerate(arms):
            if aname == "independent":
                dec = FastExchange(circ, blks_in, {1: surr[0][1]}, iterations=BP_ITERS, always_pass2=True, msg_damping=DAMPING)
                if not shared:
                    p1_shared = dec.pass1_batch(det)
                    pred = dec.decode_batch(det, pass1_cache=p1_shared)
                else:
                    pred = dec.decode_batch(det)
            elif aname == "spatial_only":
                dec = FastExchange(circ, blks_sh, surr[0], iterations=BP_ITERS, always_pass2=True, msg_damping=DAMPING)
                p1_shared = dec.pass1_batch(det)
                pred = dec.decode_batch(det, pass1_cache=p1_shared)
            elif aname.startswith("markov_"):
                ord_k = int(aname.split("_")[1])
                dec = FastExchange(circ, blks_sh, surr[ord_k], iterations=BP_ITERS, always_pass2=True, msg_damping=DAMPING)
                pred = dec.decode_batch(det, pass1_cache=p1_shared)
            elif aname == "renewal_fit":
                pred = FastExchange(circ, blks_sh, ren_laws, iterations=BP_ITERS, always_pass2=True, msg_damping=DAMPING).decode_batch(det)
            elif aname == "hmm_fit":
                pred = FastExchange(circ, blks_sh, hmm_laws, iterations=BP_ITERS, always_pass2=True, msg_damping=DAMPING).decode_batch(det)
            elif aname == "oracle":
                pred = FastExchange(circ, blks_sh, laws_true, iterations=BP_ITERS, always_pass2=True, msg_damping=DAMPING).decode_batch(det, pass1_cache=p1_shared)
            else:
                raise ValueError(aname)
            errs[ai] = (pred != obs).astype(np.uint8)
        payload[f"err_d{d:02d}"] = errs

    out_p.parent.mkdir(parents=True, exist_ok=True)
    tmp = out_p.with_suffix(".tmp.npz")
    np.savez_compressed(tmp, **payload)
    tmp.replace(out_p)
    return f"done {reg_name} b{batch_idx:02d}"


def _paired_ci(diff_batch: np.ndarray, alpha: float = 0.05) -> dict:
    r = len(diff_batch)
    m = float(diff_batch.mean())
    s = float(diff_batch.std(ddof=1)) if r > 1 else 0.0
    hw = float(student_t.ppf(1.0 - alpha / 2.0, df=r - 1) * s / np.sqrt(r)) if r > 1 else 0.0
    return {"mean_pp": 100.0 * m, "lo_pp": 100.0 * (m - hw), "hi_pp": 100.0 * (m + hw)}


def summarize(write_json: bool = True) -> dict:
    out: dict = {
        "n_batches": N_BATCHES,
        "shots_per_batch": SHOTS_PER_BATCH,
        "shots_per_cell": N_BATCHES * SHOTS_PER_BATCH,
        "cal_shots_per_batch": CAL_SHOTS,
        "bp_iters": BP_ITERS,
        "msg_damping": DAMPING,
        "regimes": {},
    }
    for reg_name, spec in REGIMES.items():
        arms = _arm_list(spec)
        h_true = [float(x) for x in _true_hazards(spec)]
        fit_h, fit_th, fit_hth = [], [], []
        by_d = {d: [] for d in spec["distances"]}
        for b in range(N_BATCHES):
            f = np.load(CACHE_DIR / reg_name / f"b{b:02d}.npz")
            fit_h.append(f["ren_hazards"])
            fit_th.append(float(f["ren_theta"][0]))
            fit_hth.append(float(f["hmm_theta"][0]))
            for d in spec["distances"]:
                by_d[d].append(f[f"err_d{d:02d}"].astype(bool))
        d_summary = {}
        for d in spec["distances"]:
            arr = np.array(by_d[d])
            rates = {an: _paired_ci(arr[:, ai, :].mean(axis=1)) for ai, an in enumerate(arms)}
            counts = {an: int(arr[:, ai, :].sum()) for ai, an in enumerate(arms)}
            idx = {an: i for i, an in enumerate(arms)}

            def c_diff(a_name: str, b_name: str) -> dict:
                da = arr[:, idx[a_name], :].mean(axis=1) - arr[:, idx[b_name], :].mean(axis=1)
                res = _paired_ci(da)
                res["a_only"] = int((arr[:, idx[a_name], :] & ~arr[:, idx[b_name], :]).sum())
                res["b_only"] = int((~arr[:, idx[a_name], :] & arr[:, idx[b_name], :]).sum())
                return res

            contrasts = {
                "markov1_minus_oracle": c_diff("markov_1", "oracle"),
                "markov1_minus_renewal_fit": c_diff("markov_1", "renewal_fit"),
                "markov2_minus_oracle": c_diff("markov_2", "oracle"),
                "indep_minus_oracle": c_diff("independent", "oracle"),
                "hmm_fit_minus_renewal_fit": c_diff("hmm_fit", "renewal_fit"),
            }
            if "spatial_only" in idx:
                contrasts["spatial_minus_markov1"] = c_diff("spatial_only", "markov_1")
                contrasts["spatial_minus_oracle"] = c_diff("spatial_only", "oracle")
            if "markov_3" in idx:
                contrasts["markov2_minus_markov3"] = c_diff("markov_2", "markov_3")
                contrasts["markov3_minus_oracle"] = c_diff("markov_3", "oracle")
            d_summary[str(d)] = {
                "distance": d,
                "rounds": max(d, 5) if spec["lag"] == 3 else d,
                "shots": N_BATCHES * SHOTS_PER_BATCH,
                "error_counts": counts,
                "error_rate_pct": rates,
                "contrasts": contrasts,
            }
        out["regimes"][reg_name] = {
            "spec": spec,
            "true_hazards": h_true,
            "arms": arms,
            "calibration_mean_ren_hazards": [float(x) for x in np.mean(fit_h, axis=0)],
            "calibration_std_ren_hazards": [float(x) for x in np.std(fit_h, axis=0, ddof=1)],
            "calibration_mean_ren_theta": float(np.mean(fit_th)),
            "calibration_mean_hmm_theta": float(np.mean(fit_hth)),
            "distances": d_summary,
        }
    if write_json:
        OUT_JSON.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    return out


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--summarize-only", action="store_true", help="Re-aggregate cached batches only")
    parser.add_argument("--workers", type=int, default=min(16, os.cpu_count() or 4))
    args = parser.parse_args()

    t0 = time.time()
    if not args.summarize_only:
        jobs = [(reg, b) for reg in ("lag3_shared_x", "lag2_shared_x", "nominal_shared_x", "lag2_indep_x") for b in range(N_BATCHES)]
        ctx = multiprocessing.get_context("spawn")
        with ctx.Pool(args.workers) as pool:
            for done, msg in enumerate(pool.imap_unordered(_run_batch, jobs, chunksize=1), 1):
                if done % 8 == 0 or done == len(jobs):
                    print(f"  [{done}/{len(jobs)}] ({time.time()-t0:.1f}s) {msg}", flush=True)

    res = summarize(write_json=not args.summarize_only)
    print(f"Experiment 05 — Memory Hierarchy Summary ({res['shots_per_cell']:,} paired shots/cell)")
    for rname, rinfo in res["regimes"].items():
        d11 = rinfo["distances"]["11"]
        c = d11["contrasts"]["markov1_minus_oracle"]
        print(
            f"  {rname:18s} d=11: M1={d11['error_rate_pct']['markov_1']['mean_pp']:5.2f}% "
            f"Oracle={d11['error_rate_pct']['oracle']['mean_pp']:5.2f}% "
            f"(M1-Oracle={c['mean_pp']:+5.2f} [{c['lo_pp']:+5.2f}, {c['hi_pp']:+5.2f}] pp)"
        )


if __name__ == "__main__":
    main()
