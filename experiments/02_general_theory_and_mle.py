#!/usr/bin/env python3
"""Experiment 02: Generalized odd-d weight-w refractory boundaries, arbitrary
calibration horizon K minimax risk (Theorem 2), 64-bin Fisher/CRLB efficiency,
and finite-sample MLE validation near the r_1 = 0 renewal-cone boundary.

Uses ``renewal_qec.exact``, ``renewal_qec.calibration``, and ``renewal_qec.stats``.
"""

from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
import time

import numpy as np

import renewal_qec as rq

ROOT = Path(__file__).resolve().parents[1]


def run_weight_w_and_horizon_k() -> dict:
    dw_rows = {}
    for p in (1e-3, 1e-2):
        per_p = {}
        for d in (3, 5, 7, 9, 11, 15):
            m = (d - 1) // 2
            per_p[str(d)] = {
                "w1_u_over_p": rq.general_d_weight_w_threshold(p, d, 1) / p,
                "wm_u_over_p": rq.general_d_weight_w_threshold(p, d, m) / p,
            }
        dw_rows[str(p)] = per_p

    horizons = {}
    for K in (2, 3, 4, 5, 6):
        horizons[str(K)] = [
            rq.exact_horizon_k_minimax(K, p, v_a=p, v_b=0.75)
            for p in (1e-4, 1e-3, 1e-2, 3e-2)
            if (K + 1) * p < 0.95
        ]
    return {"weight_w_refractory": dw_rows, "horizon_k_minimax": horizons}


def run_mle_calibration(n_trials: int = 600, seed: int = 20261206) -> dict:
    p0, ql0, qr0 = 1.0 / 3.0, 0.05, 0.10
    crlb = {}
    for name, r2 in (("law_a", 2.0 / 3.0), ("law_b", 8.0 / 9.0)):
        f2 = rq.fisher_information_64bin(p0, 0.0, r2, ql0, qr0, all_three_noisy=False)
        f3 = rq.fisher_information_64bin(p0, 0.0, r2, ql0, qr0, all_three_noisy=True)
        crlb[name] = {
            "true_1000G": 1000.0 * f2["G_y"],
            "noisy_2rds_N5pct": math.ceil(f2["N_5pct_error"]),
            "noisy_2rds_N95cert": math.ceil(f2["N_95pct_cert"]),
            "noisy_3rds_N5pct": math.ceil(f3["N_5pct_error"]),
            "noisy_3rds_N95cert": math.ceil(f3["N_95pct_cert"]),
        }

    rng = np.random.default_rng(seed)
    emp = {}
    for name, r2, true_sign in (("law_a", 2.0 / 3.0, -1.0), ("law_b", 8.0 / 9.0, +1.0)):
        probs = rq.exact_64bin_probs(p0, 0.0, r2, ql0, qr0, all_three_noisy=False)
        rows = []
        for N in (100, 200, 300, 500, 750, 1000, 1500, 2000):
            err_con = hit_zero = cone_ok = 0
            for _ in range(n_trials):
                counts = rng.multinomial(N, probs)
                fit = rq.fit_64bin_mle(counts, constrained=True)
                if fit["G_y"] * true_sign <= 0.0:
                    err_con += 1
                if fit["r1"] <= 1e-6:
                    hit_zero += 1
                if rq.is_renewal_admissible_3round(fit["p"], fit["r1"], fit["r2"])[1]:
                    cone_ok += 1
            lo, hi = rq.clopper_pearson_ci(err_con, n_trials)
            rows.append({
                "N": N,
                "n_trials": n_trials,
                "err_con": err_con / n_trials,
                "err_con_cp95": [lo, hi],
                "frac_r1_zero": hit_zero / n_trials,
                "frac_exact_cone": cone_ok / n_trials,
            })
        emp[name] = rows
    return {"crlb": crlb, "empirical": emp}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--trials", type=int, default=600, help="Discrete MLE trials per shot budget")
    parser.add_argument("--quick", action="store_true", help="Fast smoke run (30 MLE trials)")
    parser.add_argument("--out", default=None, help="Optional JSON output path")
    args = parser.parse_args()

    t0 = time.time()
    res_th = run_weight_w_and_horizon_k()
    res_mle = run_mle_calibration(n_trials=30 if args.quick else args.trials)
    payload = {"theory": res_th, "mle_calibration": res_mle, "elapsed_s": round(time.time() - t0, 2)}

    print("Experiment 02 — General Theory & 64-Bin MLE Calibration")
    print(f"  d=15, p=0.01 near-half-distance u*/p = {res_th['weight_w_refractory']['0.01']['15']['wm_u_over_p']:.4f}")
    for K in ("2", "3", "4", "5", "6"):
        r1e3 = [x for x in res_th["horizon_k_minimax"][K] if abs(x["p"] - 1e-3) < 1e-9][0]
        print(
            f"  K={K} (p=1e-3): exact={100*r1e3['minimax_rel_excess']:.2f}% "
            f"(limit={100*r1e3['closed_form_rel_limit']:.2f}%)"
        )
    for lname in ("law_a", "law_b"):
        c = res_mle["crlb"][lname]
        print(
            f"  64-bin MLE CRLB {lname}: 1000*G_y={c['true_1000G']:+.2f}, "
            f"N_5%={c['noisy_2rds_N5pct']} (3 rds noisy: {c['noisy_3rds_N5pct']})"
        )
    if args.out:
        Path(args.out).write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
        print(f"Saved {args.out}")


if __name__ == "__main__":
    main()
