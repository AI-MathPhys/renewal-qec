#!/usr/bin/env python3
"""Experiment 21: Exact circuit-level Stim robustness of finite-horizon non-identifiability.

Bridges the phenomenological proofs of Supplementary Sections A.5.1–A.5.3 to full Stim
syndrome-extraction circuits by superimposing the two K-round indistinguishable
dead-time renewal fault laws (v_A = p, v_B = 0.75) on realistic circuit-level
noise scaled proportionally to the renewal fault rate (p_base = c * p):
  - Single- and two-qubit Clifford gate depolarization (DEPOLARIZE1 / DEPOLARIZE2)
  - Ancilla initialization and mid-circuit reset flips (after_reset_flip_probability)
  - Intermediate syndrome measurement flips (before_measure_flip_probability on MR)
  - Destructive terminal data-qubit readout flips (before_measure_flip_probability on M)

Every gate-error instruction is preserved as a single mutually exclusive categorical
channel in an 80-bit extended-precision (``np.longdouble``) Walsh-Hadamard (FWHT)
engine with cancellation-free exact LP minimax evaluation, cross-checked against:
  1. Direct probability-domain XOR convolution (no FWHT),
  2. 50-digit arbitrary-precision ``Decimal`` FWHT at p = 1e-5, and
  3. Exact K-round calibration-window indistinguishability verification.

Outputs ``results/circuit_level_robustness.json``.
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

from renewal_qec.circuit_exact import (
    exact_circuit_coset_weights,
    exact_circuit_coset_weights_decimal,
    exact_circuit_coset_weights_direct_conv,
    exact_circuit_coset_weights_pair,
    exact_minimax_lp,
    extract_stim_circuit_spec,
    verify_k_round_indistinguishability,
)

ROOT = Path(__file__).resolve().parents[1]
OUT_JSON = ROOT / "results" / "circuit_level_robustness.json"

P_GRID_FULL = [1e-2, 3e-3, 1e-3, 3e-4, 1e-4, 3e-5, 1e-5]
P_GRID_COMPACT = [1e-2, 1e-3, 1e-4, 1e-5]
C_GRID = [0.0, 0.1, 0.5, 1.0, 2.0, 5.0]
V_B_DEFAULT = 0.75


def _eval_point_worker(job: tuple[str, str, int, int, str, str, float, float, float]) -> dict[str, Any]:
    label, task, dist, K, option, det_subset, c_ratio, p, v_b = job
    spec = extract_stim_circuit_spec(task, dist, K, option=option, det_subset=det_subset)
    pb = c_ratio * p
    w0a, w1a, w0b, w1b = exact_circuit_coset_weights_pair(spec, p, p, v_b, pb, dtype=np.longdouble)
    ind_err = None
    if spec["m_bits"] <= 16 or (abs(p - 1e-4) < 1e-12):
        ind_err = verify_k_round_indistinguishability(spec, w0a, w1a, w0b, w1b)
    mm = exact_minimax_lp(w0a, w1a, w0b, w1b, tie_tol=1e-24)
    return {
        "label": label,
        "c_ratio": float(c_ratio),
        "point": {
            "p": float(p),
            "p_base": float(pb),
            "bayes_risk_a": mm["bayes_risk_a"],
            "bayes_risk_b": mm["bayes_risk_b"],
            "minimax_abs_excess": mm["minimax_abs_excess"],
            "minimax_rel_excess": mm["minimax_rel_excess"],
            "minimax_rel_excess_pct": 100.0 * mm["minimax_rel_excess"],
            "n_reversing_records": mm["n_reversing_records"],
            "k_round_indist_err": ind_err,
        },
    }


def _eval_grid_worker(job: tuple[str, str, int, int, str, str, list[float], list[float], float]) -> dict[str, Any]:
    label, task, dist, K, option, det_subset, p_grid, c_grid, v_b = job
    t0 = time.time()
    spec = extract_stim_circuit_spec(task, dist, K, option=option, det_subset=det_subset)
    rows: list[dict[str, Any]] = []
    max_indist_err = 0.0
    for c_ratio in c_grid:
        c_entries = []
        for p in p_grid:
            pb = c_ratio * p
            if (K + 1) * p >= 0.95 or pb >= 0.45:
                continue
            w0a, w1a, w0b, w1b = exact_circuit_coset_weights_pair(spec, p, p, v_b, pb, dtype=np.longdouble)
            ind_err = None
            if spec["m_bits"] <= 16 or (abs(p - 1e-4) < 1e-12):
                ind_err = verify_k_round_indistinguishability(spec, w0a, w1a, w0b, w1b)
                max_indist_err = max(max_indist_err, ind_err)
            mm = exact_minimax_lp(w0a, w1a, w0b, w1b, tie_tol=1e-24)
            c_entries.append(
                {
                    "p": float(p),
                    "p_base": float(pb),
                    "bayes_risk_a": mm["bayes_risk_a"],
                    "bayes_risk_b": mm["bayes_risk_b"],
                    "minimax_abs_excess": mm["minimax_abs_excess"],
                    "minimax_rel_excess": mm["minimax_rel_excess"],
                    "minimax_rel_excess_pct": 100.0 * mm["minimax_rel_excess"],
                    "n_reversing_records": mm["n_reversing_records"],
                    "k_round_indist_err": ind_err,
                }
            )
        rows.append({"c_ratio": float(c_ratio), "points": c_entries})
    elapsed = time.time() - t0
    print(
        f"  [{label:26s}] bits={spec['m_bits']:2d} cal={len(spec['cal_bits']):2d} "
        f"bg_uniq={spec['n_bg_channels_unique']:3d} max_indist={max_indist_err:.2e} ({elapsed:.1f}s)",
        flush=True,
    )
    return {
        "label": label,
        "task": task,
        "distance": dist,
        "K": K,
        "option": option,
        "det_subset": det_subset,
        "m_bits": spec["m_bits"],
        "num_detectors_full": spec["num_detectors_full"],
        "n_cal_bits": len(spec["cal_bits"]),
        "n_data": spec["n_data"],
        "n_bg_channels_raw": spec["n_bg_channels_raw"],
        "n_bg_channels_unique": spec["n_bg_channels_unique"],
        "component_counts": spec["component_counts"],
        "v_b": v_b,
        "max_k_round_indist_err": max_indist_err,
        "elapsed_sec": float(elapsed),
        "by_c": rows,
    }


def _run_component_ablation(
    task: str,
    distance: int,
    K: int,
    option: str,
    det_subset: str,
    p: float = 1e-5,
    v_b: float = V_B_DEFAULT,
) -> dict[str, Any]:
    """Decompose full circuit-level noise into its 4 physical mechanisms."""
    configs = [
        ("meas_only", dict(gate_scale=0.0, meas_scale=1.0, reset_scale=0.0, term_data_scale=0.0)),
        ("meas_plus_term_data", dict(gate_scale=0.0, meas_scale=1.0, reset_scale=0.0, term_data_scale=1.0)),
        ("reset_only", dict(gate_scale=0.0, meas_scale=0.0, reset_scale=1.0, term_data_scale=0.0)),
        ("gates_only", dict(gate_scale=1.0, meas_scale=0.0, reset_scale=0.0, term_data_scale=0.0)),
        ("full_circuit", dict(gate_scale=1.0, meas_scale=1.0, reset_scale=1.0, term_data_scale=1.0)),
    ]
    c_scan = [0.0, 0.1, 0.25, 0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 4.0, 5.0, 10.0]
    out: dict[str, list[dict[str, float]]] = {}
    for cname, kw in configs:
        spec = extract_stim_circuit_spec(task, distance, K, option=option, det_subset=det_subset, **kw)
        pts = []
        for c_val in c_scan:
            w0a, w1a = exact_circuit_coset_weights(spec, p, p, c_val * p, dtype=np.longdouble)
            w0b, w1b = exact_circuit_coset_weights(spec, p, v_b, c_val * p, dtype=np.longdouble)
            mm = exact_minimax_lp(w0a, w1a, w0b, w1b, tie_tol=1e-24)
            pts.append(
                {
                    "c_ratio": float(c_val),
                    "bayes_risk_a": mm["bayes_risk_a"],
                    "minimax_rel_excess_pct": 100.0 * mm["minimax_rel_excess"],
                    "n_reversing_records": mm["n_reversing_records"],
                }
            )
        out[cname] = pts
    return {"task": task, "distance": distance, "K": K, "option": option, "det_subset": det_subset, "p": p, "v_b": v_b, "mechanisms": out}


def _run_precision_audit() -> dict[str, Any]:
    """Cross-check FWHT (float64 & longdouble) vs direct XOR convolution & 50-digit Decimal."""
    spec_rep = extract_stim_circuit_spec("repetition_code:memory", 3, 2, option="standard_K_plus_1")
    # 1. Direct probability-domain XOR convolution vs FWHT (longdouble) at p=1e-2, c=1.0
    w0_fw, w1_fw = exact_circuit_coset_weights(spec_rep, 1e-2, 0.75, 1e-2, dtype=np.longdouble)
    w0_dc, w1_dc = exact_circuit_coset_weights_direct_conv(spec_rep, 1e-2, 0.75, 1e-2)
    direct_err = float(max(np.max(np.abs(w0_fw - w0_dc)), np.max(np.abs(w1_fw - w1_dc))))

    # 2. 50-digit Decimal FWHT vs longdouble & float64 at p=1e-5 across c in {0, 0.5, 1, 2, 5}
    dec_checks = []
    for c_str in ("0", "0.5", "1", "2", "5"):
        c_f = float(c_str)
        pb_str = str(c_f * 1e-5) if c_f > 0 else "0"
        w0a_dec, w1a_dec = exact_circuit_coset_weights_decimal(spec_rep, "0.00001", "0.00001", pb_str, prec=50)
        w0b_dec, w1b_dec = exact_circuit_coset_weights_decimal(spec_rep, "0.00001", "0.75", pb_str, prec=50)
        w0a_ld, w1a_ld = exact_circuit_coset_weights(spec_rep, 1e-5, 1e-5, c_f * 1e-5, dtype=np.longdouble)
        w0b_ld, w1b_ld = exact_circuit_coset_weights(spec_rep, 1e-5, 0.75, c_f * 1e-5, dtype=np.longdouble)
        w0a_64, w1a_64 = exact_circuit_coset_weights(spec_rep, 1e-5, 1e-5, c_f * 1e-5, dtype=np.float64)
        w0b_64, w1b_64 = exact_circuit_coset_weights(spec_rep, 1e-5, 0.75, c_f * 1e-5, dtype=np.float64)

        w0a_d_arr = np.array([float(x) for x in w0a_dec], dtype=np.longdouble)
        w1a_d_arr = np.array([float(x) for x in w1a_dec], dtype=np.longdouble)
        w0b_d_arr = np.array([float(x) for x in w0b_dec], dtype=np.longdouble)
        w1b_d_arr = np.array([float(x) for x in w1b_dec], dtype=np.longdouble)

        mm_dec = exact_minimax_lp(w0a_d_arr, w1a_d_arr, w0b_d_arr, w1b_d_arr, tie_tol=1e-24)
        mm_ld = exact_minimax_lp(w0a_ld, w1a_ld, w0b_ld, w1b_ld, tie_tol=1e-24)
        mm_64 = exact_minimax_lp(w0a_64, w1a_64, w0b_64, w1b_64, tie_tol=1e-16)

        max_prob_err_ld = max(
            max(abs(float(x) - float(y)) for x, y in zip(w0a_dec, w0a_ld)),
            max(abs(float(x) - float(y)) for x, y in zip(w1a_dec, w1a_ld)),
        )
        max_prob_err_64 = max(
            max(abs(float(x) - float(y)) for x, y in zip(w0a_dec, w0a_64)),
            max(abs(float(x) - float(y)) for x, y in zip(w1a_dec, w1a_64)),
        )
        dec_checks.append(
            {
                "c_ratio": c_f,
                "p": 1e-5,
                "rel_pct_decimal50": 100.0 * mm_dec["minimax_rel_excess"],
                "rel_pct_longdouble": 100.0 * mm_ld["minimax_rel_excess"],
                "rel_pct_float64": 100.0 * mm_64["minimax_rel_excess"],
                "abs_rel_diff_ld_vs_dec50_pp": 100.0 * abs(mm_ld["minimax_rel_excess"] - mm_dec["minimax_rel_excess"]),
                "abs_rel_diff_64_vs_dec50_pp": 100.0 * abs(mm_64["minimax_rel_excess"] - mm_dec["minimax_rel_excess"]),
                "max_prob_err_longdouble": float(max_prob_err_ld),
                "max_prob_err_float64": float(max_prob_err_64),
            }
        )
    return {
        "direct_xor_conv_vs_fwht_max_err_p1e2_c1": direct_err,
        "decimal50_vs_fwht_at_p1e5": dec_checks,
    }


def _run_fine_ccrit_scan(v_b: float = V_B_DEFAULT, p: float = 1e-5) -> dict[str, Any]:
    """Fine scan of c in [0, 4] at p=1e-5 to pinpoint the circuit-level threshold c_crit."""
    c_fine = [round(0.2 * i, 2) for i in range(21)]  # 0.0 .. 4.0
    specs = [
        ("rep_d3_K2_std", "repetition_code:memory", 3, 2, "standard_K_plus_1", "all"),
        ("rep_d3_K2_term", "repetition_code:memory", 3, 2, "terminal_K", "all"),
        ("surf_d3_K2_term_all", "surface_code:rotated_memory_z", 3, 2, "terminal_K", "all"),
        ("surf_d3_K2_term_z", "surface_code:rotated_memory_z", 3, 2, "terminal_K", "z_only"),
    ]
    out: dict[str, Any] = {}
    for name, task, d, K, opt, dsub in specs:
        spec = extract_stim_circuit_spec(task, d, K, option=opt, det_subset=dsub)
        pts = []
        for c_val in c_fine:
            w0a, w1a = exact_circuit_coset_weights(spec, p, p, c_val * p, dtype=np.longdouble)
            w0b, w1b = exact_circuit_coset_weights(spec, p, v_b, c_val * p, dtype=np.longdouble)
            mm = exact_minimax_lp(w0a, w1a, w0b, w1b, tie_tol=1e-24)
            pts.append(
                {
                    "c_ratio": c_val,
                    "minimax_rel_excess_pct": 100.0 * mm["minimax_rel_excess"],
                    "bayes_risk_a": mm["bayes_risk_a"],
                    "n_reversing_records": mm["n_reversing_records"],
                }
            )
        # Also test higher v_B = 0.90 and 0.95 at c=2.0, 3.0, 5.0 to test whether v_*(c) exits (0,1)
        high_vb = []
        for c_val in (1.0, 2.0, 3.0, 5.0):
            w0a, w1a = exact_circuit_coset_weights(spec, p, p, c_val * p, dtype=np.longdouble)
            row = {"c_ratio": c_val}
            for vb_hi in (0.75, 0.90, 0.95):
                w0b, w1b = exact_circuit_coset_weights(spec, p, vb_hi, c_val * p, dtype=np.longdouble)
                mm = exact_minimax_lp(w0a, w1a, w0b, w1b, tie_tol=1e-24)
                row[f"vb_{int(round(100*vb_hi))}_rel_pct"] = 100.0 * mm["minimax_rel_excess"]
            high_vb.append(row)
        out[name] = {"c_scan_p1e5": pts, "high_vb_check_p1e5": high_vb}
    return out


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=12)
    parser.add_argument("--quick", action="store_true")
    parser.add_argument("--out", type=Path, default=OUT_JSON)
    args = parser.parse_args()

    t0 = time.time()
    print("=== Experiment 21: Exact Circuit-Level Stim Robustness ===", flush=True)

    p_grid = P_GRID_COMPACT if args.quick else P_GRID_FULL
    jobs = [
        # Repetition code d=3, standard Stim (K+1)-round circuits across K=2,3,4
        ("rep_d3_K2_std", "repetition_code:memory", 3, 2, "standard_K_plus_1", "all", p_grid, C_GRID, V_B_DEFAULT),
        ("rep_d3_K3_std", "repetition_code:memory", 3, 3, "standard_K_plus_1", "all", p_grid, C_GRID, V_B_DEFAULT),
        ("rep_d3_K4_std", "repetition_code:memory", 3, 4, "standard_K_plus_1", "all", p_grid, C_GRID, V_B_DEFAULT),
        # Repetition code d=3, terminal_K circuits (K ancilla rounds + z_K before final M) across K=2,3,4
        ("rep_d3_K2_term", "repetition_code:memory", 3, 2, "terminal_K", "all", p_grid, C_GRID, V_B_DEFAULT),
        ("rep_d3_K3_term", "repetition_code:memory", 3, 3, "terminal_K", "all", p_grid, C_GRID, V_B_DEFAULT),
        ("rep_d3_K4_term", "repetition_code:memory", 3, 4, "terminal_K", "all", p_grid, C_GRID, V_B_DEFAULT),
        # Rotated surface code d=3, FULL Z+X 16-detector exact circuit-level FWHT (K=2, terminal_K)
        ("surf_d3_K2_term_all", "surface_code:rotated_memory_z", 3, 2, "terminal_K", "all", p_grid, C_GRID, V_B_DEFAULT),
        # Rotated surface code d=3, exact Z-marginalized circuit-level FWHT across K=2,3,4
        ("surf_d3_K2_term_z", "surface_code:rotated_memory_z", 3, 2, "terminal_K", "z_only", p_grid, C_GRID, V_B_DEFAULT),
        ("surf_d3_K3_term_z", "surface_code:rotated_memory_z", 3, 3, "terminal_K", "z_only", p_grid, C_GRID, V_B_DEFAULT),
        ("surf_d3_K2_std_z", "surface_code:rotated_memory_z", 3, 2, "standard_K_plus_1", "z_only", p_grid, C_GRID, V_B_DEFAULT),
    ]
    heavy_jobs_meta = []
    if not args.quick:
        heavy_jobs_meta = [
            ("surf_d3_K4_term_z", "surface_code:rotated_memory_z", 3, 4, "terminal_K", "z_only", P_GRID_COMPACT, C_GRID, V_B_DEFAULT),
            ("surf_d3_K3_std_z", "surface_code:rotated_memory_z", 3, 3, "standard_K_plus_1", "z_only", P_GRID_COMPACT, C_GRID, V_B_DEFAULT),
        ]

    sweeps: dict[str, Any] = {}
    with ProcessPoolExecutor(max_workers=args.workers) as ex:
        futs_grid = [ex.submit(_eval_grid_worker, j) for j in jobs]
        heavy_point_jobs = []
        for label, task, dist, K, option, det_subset, pg, cg, vb in heavy_jobs_meta:
            for c_ratio in cg:
                for p in pg:
                    if (K + 1) * p < 0.95 and c_ratio * p < 0.45:
                        heavy_point_jobs.append((label, task, dist, K, option, det_subset, c_ratio, p, vb))
        futs_pts = [ex.submit(_eval_point_worker, j) for j in heavy_point_jobs]

        for f in futs_grid:
            res = f.result()
            sweeps[res["label"]] = res

        if heavy_jobs_meta:
            pt_results = [f.result() for f in futs_pts]
            for label, task, dist, K, option, det_subset, pg, cg, vb in heavy_jobs_meta:
                spec = extract_stim_circuit_spec(task, dist, K, option=option, det_subset=det_subset)
                by_c = []
                max_ind = 0.0
                for c_ratio in cg:
                    pts = [r["point"] for r in pt_results if r["label"] == label and abs(r["c_ratio"] - c_ratio) < 1e-12]
                    pts.sort(key=lambda x: -x["p"])
                    for pt in pts:
                        if pt["k_round_indist_err"] is not None:
                            max_ind = max(max_ind, pt["k_round_indist_err"])
                    by_c.append({"c_ratio": float(c_ratio), "points": pts})
                print(
                    f"  [{label:26s}] bits={spec['m_bits']:2d} cal={len(spec['cal_bits']):2d} "
                    f"bg_uniq={spec['n_bg_channels_unique']:3d} max_indist={max_ind:.2e} (parallelized)",
                    flush=True,
                )
                sweeps[label] = {
                    "label": label,
                    "task": task,
                    "distance": dist,
                    "K": K,
                    "option": option,
                    "det_subset": det_subset,
                    "m_bits": spec["m_bits"],
                    "num_detectors_full": spec["num_detectors_full"],
                    "n_cal_bits": len(spec["cal_bits"]),
                    "n_data": spec["n_data"],
                    "n_bg_channels_raw": spec["n_bg_channels_raw"],
                    "n_bg_channels_unique": spec["n_bg_channels_unique"],
                    "component_counts": spec["component_counts"],
                    "v_b": vb,
                    "max_k_round_indist_err": max_ind,
                    "by_c": by_c,
                }

    print("\nRunning circuit-level component ablations...", flush=True)
    ablation_rep = _run_component_ablation("repetition_code:memory", 3, 2, "standard_K_plus_1", "all")
    ablation_surf = _run_component_ablation("surface_code:rotated_memory_z", 3, 2, "terminal_K", "z_only")

    print("Running fine c_crit & high-vB scans...", flush=True)
    fine_ccrit = _run_fine_ccrit_scan()

    print("Running direct-convolution & 50-digit Decimal precision audits...", flush=True)
    precision_audit = _run_precision_audit()
    print(f"  Direct XOR conv vs FWHT max err: {precision_audit['direct_xor_conv_vs_fwht_max_err_p1e2_c1']:.3e}", flush=True)
    for dc in precision_audit["decimal50_vs_fwht_at_p1e5"]:
        print(
            f"  [Dec50 audit c={dc['c_ratio']:3.1f}] dec50={dc['rel_pct_decimal50']:.6f}% "
            f"ld={dc['rel_pct_longdouble']:.6f}% (diff={dc['abs_rel_diff_ld_vs_dec50_pp']:.2e} pp) "
            f"f64={dc['rel_pct_float64']:.6f}% (diff={dc['abs_rel_diff_64_vs_dec50_pp']:.2e} pp)",
            flush=True,
        )

    payload = {
        "metadata": {
            "script": "experiments/21_circuit_level_robustness.py",
            "precision": "80-bit np.longdouble FWHT with 50-digit Decimal & direct XOR-convolution audits",
            "v_b_default": V_B_DEFAULT,
            "elapsed_sec": float(time.time() - t0),
        },
        "precision_audit": precision_audit,
        "sweeps": sweeps,
        "component_ablation": {
            "rep_d3_K2_std": ablation_rep,
            "surf_d3_K2_term_z": ablation_surf,
        },
        "fine_ccrit_scan": fine_ccrit,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"\nSaved {args.out} ({time.time() - t0:.1f}s)", flush=True)


if __name__ == "__main__":
    main()
