#!/usr/bin/env python3
"""Experiment 02: Generalized odd-d weight-w refractory boundaries, arbitrary
calibration horizon K minimax risk (Theorem 1), 64-bin Fisher/CRLB efficiency
(Proposition S8 & Table S3), and finite-sample constrained vs. unconstrained MLE
validation with Wald coverage near the r_1 = 0 renewal-cone boundary (Fig. S6).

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
Z975 = 1.959963984540054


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


def _plugin_wald_se_gy(theta: np.ndarray, n_shots: int, eps: float = 1e-5) -> float:
    """Plug-in delta-method standard error of ``G_y`` from 64-bin Fisher information."""
    pi_h = np.maximum(rq.exact_64bin_probs(*theta, all_three_noisy=False), 1e-12)
    jac = np.zeros((64, 5), dtype=float)
    grad_g = np.zeros(5, dtype=float)
    for j in range(5):
        hv = np.zeros(5, dtype=float)
        hv[j] = eps
        tp, tm = theta + hv, theta - hv
        jac[:, j] = (
            rq.exact_64bin_probs(*tp, all_three_noisy=False)
            - rq.exact_64bin_probs(*tm, all_three_noisy=False)
        ) / (2.0 * eps)
        grad_g[j] = (rq.all_zero_logical_margin(*tp) - rq.all_zero_logical_margin(*tm)) / (2.0 * eps)
    fim = jac.T @ (jac / pi_h[:, None])
    try:
        cov = np.linalg.pinv(fim)
        return float(math.sqrt(max(float(grad_g @ cov @ grad_g), 0.0) / float(n_shots)))
    except np.linalg.LinAlgError:
        return 0.0


def run_mle_calibration(
    n_trials: int = 600,
    seed: int = 202612,
    ns_grid: tuple[int, ...] = (100, 200, 300, 500, 750, 1000, 1500, 2000),
) -> dict:
    """Reproduce Table S3 and Fig. S6 64-bin CRLB, interior r_1 sensitivity, and constrained vs. unconstrained MLE."""
    p0, ql0, qr0 = 1.0 / 3.0, 0.05, 0.10
    crlb: dict[str, dict] = {}
    interior_r1_crlb: dict[str, dict] = {}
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
        interior_r1_crlb[name] = {}
        for r1_val in (0.0, 0.005, 0.020):
            fi = rq.fisher_information_64bin(p0, r1_val, r2, ql0, qr0, all_three_noisy=False)
            interior_r1_crlb[name][f"r1_{r1_val:.3f}"] = {
                "1000G": 1000.0 * fi["G_y"],
                "se_sqrtN_1000G": 1000.0 * math.sqrt(fi["var_1shot_Gy"]),
                "n_5pct_crlb": math.ceil(fi["N_5pct_error"]),
                "n_95cert_crlb": math.ceil(fi["N_95pct_cert"]),
            }

    rng = np.random.default_rng(seed)
    emp: dict[str, list[dict]] = {}
    for name, r2, true_sign in (("law_a", 2.0 / 3.0, -1.0), ("law_b", 8.0 / 9.0, +1.0)):
        probs = rq.exact_64bin_probs(p0, 0.0, r2, ql0, qr0, all_three_noisy=False)
        g_true = rq.all_zero_logical_margin(p0, 0.0, r2, ql0, qr0)
        rows = []
        for N in ns_grid:
            err_con = err_unc = hit_zero = cone_ok = cov_con = cov_unc = 0
            draws = rng.multinomial(N, probs, size=n_trials)
            for ti in range(n_trials):
                counts = draws[ti]
                fit_c = rq.fit_64bin_mle(
                    counts, init_theta=(0.33, 0.02, 0.75, 0.06, 0.09), constrained=True
                )
                fit_u = rq.fit_64bin_mle(
                    counts, init_theta=(0.33, 0.02, 0.75, 0.06, 0.09), constrained=False
                )
                if fit_c["G_y"] * true_sign <= 0.0:
                    err_con += 1
                if fit_u["G_y"] * true_sign <= 0.0:
                    err_unc += 1
                if fit_c["r1"] <= 1e-5:
                    hit_zero += 1
                if rq.is_renewal_admissible_3round(fit_c["p"], fit_c["r1"], fit_c["r2"])[1]:
                    cone_ok += 1

                se_c = _plugin_wald_se_gy(np.array(fit_c["theta"], dtype=float), N)
                se_u = _plugin_wald_se_gy(np.array(fit_u["theta"], dtype=float), N)
                if abs(fit_c["G_y"] - g_true) <= Z975 * se_c:
                    cov_con += 1
                if abs(fit_u["G_y"] - g_true) <= Z975 * se_u:
                    cov_unc += 1

            lo_c, hi_c = rq.clopper_pearson_ci(err_con, n_trials)
            lo_u, hi_u = rq.clopper_pearson_ci(err_unc, n_trials)
            rows.append({
                "N": N,
                "n_trials": n_trials,
                "err_con": err_con / n_trials,
                "err_con_cp95": [lo_c, hi_c],
                "err_unc": err_unc / n_trials,
                "err_unc_cp95": [lo_u, hi_u],
                "frac_r1_at_boundary": hit_zero / n_trials,
                "frac_r1_zero": hit_zero / n_trials,
                "frac_exact_cone": cone_ok / n_trials,
                "wald95_cov_con": cov_con / n_trials,
                "wald95_cov_unc": cov_unc / n_trials,
            })
        emp[name] = rows
    return {
        "crlb": crlb,
        "interior_r1_crlb_sensitivity": interior_r1_crlb,
        "empirical": emp,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--trials", type=int, default=600, help="Discrete MLE trials per shot budget (Fig. S6: 600)")
    parser.add_argument("--quick", action="store_true", help="Fast smoke run (20 trials at N in {200, 500, 1000})")
    parser.add_argument("--out", default=None, help="Optional JSON output path")
    args = parser.parse_args()

    t0 = time.time()
    res_th = run_weight_w_and_horizon_k()
    res_mle = run_mle_calibration(
        n_trials=20 if args.quick else args.trials,
        ns_grid=(200, 500, 1000) if args.quick else (100, 200, 300, 500, 750, 1000, 1500, 2000),
    )
    payload = {"theory": res_th, "mle_calibration": res_mle, "elapsed_s": round(time.time() - t0, 2)}

    print("Experiment 02 — General Theory (Theorem 1) & 64-Bin MLE Calibration (Fig. S6)")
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
        r500 = [r for r in res_mle["empirical"][lname] if r["N"] == 500][0]
        print(
            f"    N=500 ({r500['n_trials']} trials): con_err={100*r500['err_con']:.2f}%, "
            f"unc_err={100*r500['err_unc']:.2f}%, r1=0:{100*r500['frac_r1_at_boundary']:.1f}%, "
            f"Wald95 cov con={100*r500['wald95_cov_con']:.1f}% unc={100*r500['wald95_cov_unc']:.1f}%"
        )
    if args.out:
        Path(args.out).write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
        print(f"Saved {args.out}")


if __name__ == "__main__":
    main()
