#!/usr/bin/env python3
"""Experiment 20: Exact verification of noisy-syndrome and spatially correlated
extensions of logical non-identifiability (SI Sections A.5.1–A.5.3; Theorems S2-S4,
Corollary S3, Proposition S2).

Computes zero-variance exact logical-coset masses via MacWilliams Walsh-Hadamard
duality (``renewal_qec.noisy_correlated``) across:

- **Part A (Proportional noisy syndrome extraction, q = c * p):**
  Exact relative minimax excess risk on ``[[3,1,3]]`` (K=2,3,4; exact ``10/71``
  asymptotic plateau for ``K=2, c >= 1``), ``Steane [[7,1,3]]`` (K=2),
  ``Rotated surface [[9,1,3]]`` (K=2), and ``Repetition [[5,1,5]]`` (K=2),
  plus a brute-force cross-check of the FWHT engine to <1e-15.
- **Part B (Joint noise-scaling dichotomy, fixed-q disappearance, and Theorem S3):**
  Critical scaling ``kappa = q^{K * mu_min} / p`` on ``[[3,1,3]]`` (K=2,3,4;
  exact boundary ``kappa_c = 1``) and ``[[9,1,3]]`` (K=2), fixed-q global
  collapse (``q = 0.05, 0.25``) to identically zero minimax excess risk, and
  destructive terminal data-qubit readout error ``q_data = c_data * p``
  (Theorem S3).
- **Part C (Spatially correlated background faults, combined noise, and Prop. S2):**
  Weak (``p_2 = p^{2.5}``), critical quadratic (``p_2 = c_2 * p^2``, including
  arbitrarily large ``c_2`` sweep on ``Rep [[5,1,5]]``), linear distance-preserving
  (vertical pairs on ``[[9,1,3]]``, ``d_eff = 3``; Prop. S2(i)), linear
  distance-reducing witness collapse (``c = 1``, ``d_eff = 2``; Prop. S2(ii))
  AND the order-``Theta(p)`` global survival counterexample for
  ``1 - v_B < c < 1`` on both ``Rep [[3,1,3]]`` (single & symmetric pairs,
  approaching ``2/(3K+1) = 2/7``) and ``Surf [[9,1,3]]`` (parallel row pairs at
  ``c = 0.50``, including combined ``q = p``; Prop. S2(iii)), plus combined noisy
  syndrome extraction + spatially correlated pairs (Theorem S4).
- **Part D (CSS code-family noisy witness invariants):**
  Exact ``(d_X, N_0, N_L, v_*, mu_min, Q_ro(0), kappa_c)`` across seven canonical
  CSS codes (open-boundary ``mu_min = 1`` vs. periodic toric ``mu_min = 2``).
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import time
from typing import Any

import numpy as np

import renewal_qec as rq

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_OUT = ROOT / "results" / "noisy_and_correlated_theory.json"


def _brute_force_rep3_cosets(
    lz: np.ndarray,
    K: int,
    p: float,
    v: float,
    q_meas: float,
    pair_rate: float = 0.0,
) -> tuple[np.ndarray, np.ndarray]:
    """Direct trajectory enumeration for [[3,1,3]] to cross-check FWHT to <1e-15."""
    T = K + 1
    wp = np.zeros(1 << T, dtype=np.float64)
    wp[0] = 1.0 - T * p + p * v
    wp[1 << 0] = p * (1.0 - v)
    wp[1 << K] = p * (1.0 - v)
    for t in range(1, K):
        wp[1 << t] = p
    wp[(1 << 0) | (1 << K)] = p * v
    supp = np.where(wp > 0.0)[0]

    # Adjacent pairs on 3-qubit repetition code: (0,1) and (1,2)
    pair_masks = [(0, 1), (1, 2)]
    # Enumerate per-round background pair events (4^T outcomes when pair_rate > 0, else 1)
    if pair_rate > 0.0:
        bg_1r = [
            ((0, 0, 0), (1.0 - pair_rate) ** 2),
            ((1, 1, 0), pair_rate * (1.0 - pair_rate)),
            ((0, 1, 1), pair_rate * (1.0 - pair_rate)),
            ((1, 0, 1), pair_rate ** 2),
        ]
    else:
        bg_1r = [((0, 0, 0), 1.0)]

    n_syn = 1 << (2 * T)
    w_id = np.zeros((2, n_syn), dtype=np.float64)

    # Pre-enumerate background sequences over T rounds
    bg_seqs: list[tuple[list[tuple[int, int, int]], float]] = [([], 1.0)]
    for _ in range(T):
        nxt = []
        for seq, pr in bg_seqs:
            for vec, p1 in bg_1r:
                nxt.append((seq + [vec], pr * p1))
        bg_seqs = nxt

    for w0 in supp:
        for w1 in supp:
            for w2 in supp:
                p_ren = float(wp[w0] * wp[w1] * wp[w2])
                for bseq, p_bg in bg_seqs:
                    prob = p_ren * p_bg
                    c0 = c1 = c2 = 0
                    syn_int = 0
                    for t in range(T):
                        c0 ^= ((w0 >> t) & 1) ^ bseq[t][0]
                        c1 ^= ((w1 >> t) & 1) ^ bseq[t][1]
                        c2 ^= ((w2 >> t) & 1) ^ bseq[t][2]
                        st = (c0 ^ c1) | ((c1 ^ c2) << 1)
                        syn_int |= st << (2 * t)
                    cls = int((lz[0] * c0 + lz[1] * c1 + lz[2] * c2) & 1)
                    w_id[cls, syn_int] += prob

    # Apply independent intermediate check readout noise on rounds 0..K-1
    t1 = np.zeros((4, 4), dtype=np.float64)
    for s in range(4):
        for o in range(4):
            d = bin(s ^ o).count("1")
            t1[s, o] = (q_meas ** d) * ((1.0 - q_meas) ** (2 - d))

    # Reshape with round 0 in least-significant 2-bit slot => reverse reshape order
    arr = w_id.reshape((2,) + (4,) * T)
    # Axis (T) is round 0, axis (T-1) is round 1, ..., axis 1 is round K (ideal terminal)
    for t in range(K):
        ax = T - t
        arr = np.moveaxis(np.tensordot(arr, t1, axes=([ax], [0])), -1, ax)
    flat = arr.reshape(2, n_syn)
    return flat[0], flat[1]


def run_all(quick: bool = False) -> dict[str, Any]:
    t0 = time.perf_counter()

    rep3 = rq.repetition_code(3)
    rep5 = rq.repetition_code(5)
    steane = rq.steane_code()
    surf9 = rq.rotated_surface_d3_code()

    lz3 = rq.logical_z_basis(rep3)[0]
    lz5 = rq.logical_z_basis(rep5)[0]
    lz7 = rq.logical_z_basis(steane)[0]
    lz9 = rq.logical_z_basis(surf9)[0]

    # --- 0. Exact FWHT vs brute-force cross-check (noisy + correlated) ---
    w0_bf, w1_bf = _brute_force_rep3_cosets(lz3, K=2, p=0.01, v=0.75, q_meas=0.02, pair_rate=0.005)
    w0_fw, w1_fw = rq.exact_css_noisy_correlated_cosets(
        rep3.hz, lz3, K=2, p=0.01, v=0.75, q_meas=0.02,
        bg_hyperedges=[((0, 1), 0.005), ((1, 2), 0.005)],
    )
    fwht_err = float(max(np.max(np.abs(w0_bf - w0_fw)), np.max(np.abs(w1_bf - w1_fw))))
    assert fwht_err < 1e-14, f"FWHT mismatch: {fwht_err}"

    # Verify exact K-round indistinguishability under noisy readout + correlated pairs
    # by marginalizing out round K+1 (terminal round, top r bits)
    w_tot_a = (
        rq.exact_css_noisy_correlated_cosets(
            rep3.hz, lz3, K=2, p=0.01, v=0.01, q_meas=0.02,
            bg_hyperedges=[((0, 1), 0.005), ((1, 2), 0.005)],
        )
    )
    w_tot_b = (
        rq.exact_css_noisy_correlated_cosets(
            rep3.hz, lz3, K=2, p=0.01, v=0.75, q_meas=0.02,
            bg_hyperedges=[((0, 1), 0.005), ((1, 2), 0.005)],
        )
    )
    p_a_2r = (w_tot_a[0] + w_tot_a[1]).reshape(4, 16).sum(axis=0)
    p_b_2r = (w_tot_b[0] + w_tot_b[1]).reshape(4, 16).sum(axis=0)
    k_round_indist_err = float(np.max(np.abs(p_a_2r - p_b_2r)))
    assert k_round_indist_err < 1e-15, f"K-round marginal mismatch: {k_round_indist_err}"

    # --- Part A: Proportional noisy syndrome extraction q = c * p ---
    c_grid = [0.0, 0.5, 1.0, 2.0, 5.0] if quick else [0.0, 0.25, 0.5, 1.0, 2.0, 5.0, 10.0]
    p_grid_d3 = [1e-2, 1e-3, 1e-4] if quick else [1e-2, 3e-3, 1e-3, 3e-4, 1e-4]
    p_grid_d5 = [5e-3, 2e-3] if quick else [1e-2, 5e-3, 2e-3]

    part_a: dict[str, Any] = {}
    configs_a = [
        ("rep3_K2", rep3, lz3, 2, 0.75, p_grid_d3),
        ("rep3_K3", rep3, lz3, 3, 0.75, p_grid_d3),
        ("rep3_K4", rep3, lz3, 4, 0.75, p_grid_d3),
        ("steane_K2", steane, lz7, 2, 0.75, p_grid_d3),
        ("surf9_K2", surf9, lz9, 2, 0.75, p_grid_d3),
        ("rep5_K2", rep5, lz5, 2, 0.85, p_grid_d5),
    ]
    for tag, code, lz, K, vB, p_grid in configs_a:
        m = (code.verify_non_identifiability(max_d_search=5, run_exact_interior=False)["d_x"] - 1) // 2
        rows_by_c: dict[str, list[dict[str, Any]]] = {}
        for c in c_grid:
            rows = []
            for p in p_grid:
                q = c * p
                if q >= 0.45:
                    continue
                w0a, w1a = rq.exact_css_noisy_correlated_cosets(code.hz, lz, K, p, p, q_meas=q)
                w0b, w1b = rq.exact_css_noisy_correlated_cosets(code.hz, lz, K, p, vB, q_meas=q)
                st = rq.exact_minimax_relative_risk(w0a, w1a, w0b, w1b)
                rows.append({
                    "p": p,
                    "q": q,
                    "c": c,
                    "bayes_risk_a": st["bayes_risk_a"],
                    "bayes_risk_b": st["bayes_risk_b"],
                    "ra_over_p_mp1": st["bayes_risk_a"] / (p ** (m + 1)),
                    "rb_over_p_mp1": st["bayes_risk_b"] / (p ** (m + 1)),
                    "minimax_rel_excess_pct": 100.0 * st["minimax_rel_excess"],
                    "minimax_abs_excess_over_p_mp1": st["minimax_abs_excess"] / (p ** (m + 1)),
                    "n_reversing_records": st["n_reversing_records"],
                })
            rows_by_c[f"{c:g}"] = rows
        part_a[tag] = {
            "code": code.name,
            "K": K,
            "v_B": vB,
            "m": m,
            "ideal_exact_rep3_limit_pct": (100.0 * 10.0 / (21 * K - 7)) if tag.startswith("rep3") else None,
            "by_c": rows_by_c,
        }

    # --- Part B: Joint noise-scaling dichotomy (kappa = q^K / p), fixed q, and terminal q_data ---
    kappa_grid = [0.0, 0.25, 0.5, 0.75, 0.9, 1.0, 1.2, 1.5, 2.0] if quick else [
        0.0, 0.1, 0.25, 0.4, 0.5, 0.65, 0.75, 0.9, 0.95, 1.0, 1.1, 1.25, 1.5, 1.8, 1.9, 2.0, 2.1, 2.5
    ]
    kappa_sweeps: dict[str, Any] = {}
    for tag, code, lz, K, vB, p_eval in [
        ("rep3_K2", rep3, lz3, 2, 0.75, 1e-5),
        ("rep3_K3", rep3, lz3, 3, 0.75, 1e-6),
        ("rep3_K4", rep3, lz3, 4, 0.75, 1e-6),
        ("surf9_K2", surf9, lz9, 2, 0.75, 1e-4),
    ]:
        rows = []
        for kap in kappa_grid:
            q = (kap * p_eval) ** (1.0 / K) if kap > 0.0 else 0.0
            w0a, w1a = rq.exact_css_noisy_correlated_cosets(code.hz, lz, K, p_eval, p_eval, q_meas=q)
            w0b, w1b = rq.exact_css_noisy_correlated_cosets(code.hz, lz, K, p_eval, vB, q_meas=q)
            st = rq.exact_minimax_relative_risk(w0a, w1a, w0b, w1b)
            rows.append({
                "kappa": kap,
                "p": p_eval,
                "q": q,
                "bayes_risk_a": st["bayes_risk_a"],
                "bayes_risk_b": st["bayes_risk_b"],
                "minimax_rel_excess_pct": 100.0 * st["minimax_rel_excess"],
                "n_reversing_records": st["n_reversing_records"],
            })
        kappa_sweeps[tag] = {"code": code.name, "K": K, "p": p_eval, "v_B": vB, "rows": rows}

    # Fixed intermediate readout noise disappearance (q = 0.05 and q = 0.25)
    fixed_q_collapse: dict[str, Any] = {}
    for tag, code, lz, K, vB, q_vals, p_vals in [
        ("rep3_K2_q005", rep3, lz3, 2, 0.75, 0.05, [5e-2, 2e-2, 1e-2, 5e-3, 2e-3, 1e-3]),
        ("rep3_K3_q015", rep3, lz3, 3, 0.75, 0.15, [5e-2, 2e-2, 1e-2, 5e-3, 2e-3, 1e-3]),
        ("steane_K2_q025", steane, lz7, 2, 0.75, 0.25, [2e-2, 1e-2, 5e-3, 2e-3, 1e-3]),
        ("rep5_K2_q025", rep5, lz5, 2, 0.85, 0.25, [2e-2, 1e-2, 5e-3, 2e-3, 1e-3]),
        ("surf9_K2_q025", surf9, lz9, 2, 0.75, 0.25, [2e-2, 1e-2, 5e-3, 2e-3, 1e-3]),
    ]:
        rows = []
        for p in p_vals:
            w0a, w1a = rq.exact_css_noisy_correlated_cosets(code.hz, lz, K, p, p, q_meas=q_vals)
            w0b, w1b = rq.exact_css_noisy_correlated_cosets(code.hz, lz, K, p, vB, q_meas=q_vals)
            st = rq.exact_minimax_relative_risk(w0a, w1a, w0b, w1b)
            rows.append({
                "p": p,
                "q": q_vals,
                "q_K_over_p": (q_vals ** K) / p,
                "bayes_risk_a": st["bayes_risk_a"],
                "bayes_risk_b": st["bayes_risk_b"],
                "minimax_rel_excess_pct": 100.0 * st["minimax_rel_excess"],
                "n_reversing_records": st["n_reversing_records"],
            })
        fixed_q_collapse[tag] = {"code": code.name, "K": K, "q": q_vals, "v_B": vB, "rows": rows}

    # Terminal data-qubit readout error q_data = c_data * p (with q_meas = p)
    terminal_data_readout: dict[str, Any] = {}
    for tag, code, lz, K, vB, p_eval in [
        ("rep3_K2", rep3, lz3, 2, 0.75, 1e-4),
        ("surf9_K2", surf9, lz9, 2, 0.75, 1e-4),
        ("rep5_K2", rep5, lz5, 2, 0.85, 2e-3),
    ]:
        rows = []
        for cd in [0.0, 0.25, 0.5, 1.0, 1.5, 2.0, 3.0]:
            w0a, w1a = rq.exact_css_noisy_correlated_cosets(code.hz, lz, K, p_eval, p_eval, q_meas=p_eval, q_data_term=cd * p_eval)
            w0b, w1b = rq.exact_css_noisy_correlated_cosets(code.hz, lz, K, p_eval, vB, q_meas=p_eval, q_data_term=cd * p_eval)
            st = rq.exact_minimax_relative_risk(w0a, w1a, w0b, w1b)
            rows.append({
                "c_data": cd,
                "p": p_eval,
                "q_meas": p_eval,
                "q_data": cd * p_eval,
                "bayes_risk_a": st["bayes_risk_a"],
                "bayes_risk_b": st["bayes_risk_b"],
                "minimax_rel_excess_pct": 100.0 * st["minimax_rel_excess"],
                "n_reversing_records": st["n_reversing_records"],
            })
        terminal_data_readout[tag] = {"code": code.name, "K": K, "p": p_eval, "v_B": vB, "rows": rows}

    part_b = {
        "kappa_sweeps": kappa_sweeps,
        "fixed_q_collapse": fixed_q_collapse,
        "terminal_data_readout": terminal_data_readout,
    }

    # --- Part C: Spatially correlated background faults & combined noisy+correlated ---
    adj3 = [(0, 1), (1, 2)]
    adj5 = [(0, 1), (1, 2), (2, 3), (3, 4)]
    row_pairs_9 = [(0, 1), (1, 2), (3, 4), (4, 5), (6, 7), (7, 8)]
    col_pairs_9 = [(0, 3), (3, 6), (1, 4), (4, 7), (2, 5), (5, 8)]
    all_adj_9 = row_pairs_9 + col_pairs_9

    deff_summary = {
        "rep3_adj": rq.effective_hyperedge_distance(rep3, adj3, max_cost=4),
        "rep5_adj": rq.effective_hyperedge_distance(rep5, adj5, max_cost=5),
        "surf9_row_parallel": rq.effective_hyperedge_distance(surf9, row_pairs_9, max_cost=4),
        "surf9_col_perpendicular": rq.effective_hyperedge_distance(surf9, col_pairs_9, max_cost=4),
        "surf9_all_adj": rq.effective_hyperedge_distance(surf9, all_adj_9, max_cost=4),
    }

    # Evaluate regimes across decreasing p
    p_corr_d3 = [1e-2, 3e-3, 1e-3, 3e-4, 1e-4] if not quick else [1e-2, 1e-3, 1e-4]
    p_corr_d5 = [5e-3, 2e-3]

    corr_regimes: dict[str, Any] = {}
    regime_defs = [
        ("surf9_ideal", surf9, lz9, 2, 0.75, p_corr_d3, lambda p: 0.0, lambda p: []),
        ("surf9_noisy_q1p", surf9, lz9, 2, 0.75, p_corr_d3, lambda p: p, lambda p: []),
        ("surf9_weak_p25", surf9, lz9, 2, 0.75, p_corr_d3, lambda p: 0.0, lambda p: [(e, p ** 2.5) for e in all_adj_9]),
        ("surf9_quad_all_c2_1", surf9, lz9, 2, 0.75, p_corr_d3, lambda p: 0.0, lambda p: [(e, 1.0 * p ** 2) for e in all_adj_9]),
        ("surf9_quad_all_c2_5", surf9, lz9, 2, 0.75, p_corr_d3, lambda p: 0.0, lambda p: [(e, 5.0 * p ** 2) for e in all_adj_9]),
        ("surf9_lin_perp_c2_1", surf9, lz9, 2, 0.75, p_corr_d3, lambda p: 0.0, lambda p: [(e, 1.0 * p) for e in col_pairs_9]),
        ("surf9_lin_perp_c2_5", surf9, lz9, 2, 0.75, p_corr_d3, lambda p: 0.0, lambda p: [(e, 5.0 * p) for e in col_pairs_9]),
        ("surf9_lin_par_c2_025", surf9, lz9, 2, 0.75, p_corr_d3, lambda p: 0.0, lambda p: [(e, 0.25 * p) for e in row_pairs_9]),
        ("surf9_lin_par_c2_050", surf9, lz9, 2, 0.75, p_corr_d3, lambda p: 0.0, lambda p: [(e, 0.50 * p) for e in row_pairs_9]),
        ("surf9_lin_par_c2_075", surf9, lz9, 2, 0.75, p_corr_d3, lambda p: 0.0, lambda p: [(e, 0.75 * p) for e in row_pairs_9]),
        ("surf9_lin_par_c2_1", surf9, lz9, 2, 0.75, p_corr_d3, lambda p: 0.0, lambda p: [(e, 1.0 * p) for e in row_pairs_9]),
        ("surf9_combined_q1p_linpar050", surf9, lz9, 2, 0.75, p_corr_d3, lambda p: p, lambda p: [(e, 0.50 * p) for e in row_pairs_9]),
        ("surf9_combined_q1p_quad5", surf9, lz9, 2, 0.75, p_corr_d3, lambda p: p, lambda p: [(e, 5.0 * p ** 2) for e in all_adj_9]),
        ("surf9_combined_q1p_linperp1", surf9, lz9, 2, 0.75, p_corr_d3, lambda p: p, lambda p: [(e, 1.0 * p) for e in col_pairs_9]),
        ("surf9_combined_q1p_linperp5", surf9, lz9, 2, 0.75, p_corr_d3, lambda p: p, lambda p: [(e, 5.0 * p) for e in col_pairs_9]),
        ("rep3_quad_adj_c2_5", rep3, lz3, 2, 0.75, p_corr_d3, lambda p: 0.0, lambda p: [(e, 5.0 * p ** 2) for e in adj3]),
        ("rep3_lin_single_c2_025", rep3, lz3, 2, 0.75, p_corr_d3, lambda p: 0.0, lambda p: [((0, 1), 0.25 * p)]),
        ("rep3_lin_single_c2_050", rep3, lz3, 2, 0.75, p_corr_d3, lambda p: 0.0, lambda p: [((0, 1), 0.50 * p)]),
        ("rep3_lin_single_c2_075", rep3, lz3, 2, 0.75, p_corr_d3, lambda p: 0.0, lambda p: [((0, 1), 0.75 * p)]),
        ("rep3_lin_single_c2_090", rep3, lz3, 2, 0.75, p_corr_d3, lambda p: 0.0, lambda p: [((0, 1), 0.90 * p)]),
        ("rep3_lin_single_c2_100", rep3, lz3, 2, 0.75, p_corr_d3, lambda p: 0.0, lambda p: [((0, 1), 1.00 * p)]),
        ("rep3_lin_single_c2_050_q1p", rep3, lz3, 2, 0.75, p_corr_d3, lambda p: p, lambda p: [((0, 1), 0.50 * p)]),
        ("rep3_lin_adj_c2_050", rep3, lz3, 2, 0.75, p_corr_d3, lambda p: 0.0, lambda p: [(e, 0.50 * p) for e in adj3]),
        ("rep3_lin_adj_c2_1", rep3, lz3, 2, 0.75, p_corr_d3, lambda p: 0.0, lambda p: [(e, 1.0 * p) for e in adj3]),
        ("rep3_combined_q1p_quad5", rep3, lz3, 2, 0.75, p_corr_d3, lambda p: p, lambda p: [(e, 5.0 * p ** 2) for e in adj3]),
        ("rep5_ideal", rep5, lz5, 2, 0.85, p_corr_d5, lambda p: 0.0, lambda p: []),
        ("rep5_quad_adj_c2_2", rep5, lz5, 2, 0.85, p_corr_d5, lambda p: 0.0, lambda p: [(e, 2.0 * p ** 2) for e in adj5]),
        ("rep5_combined_q1p_quad2", rep5, lz5, 2, 0.85, p_corr_d5, lambda p: p, lambda p: [(e, 2.0 * p ** 2) for e in adj5]),
        ("rep5_lin_adj_c2_1", rep5, lz5, 2, 0.85, p_corr_d5, lambda p: 0.0, lambda p: [(e, 1.0 * p) for e in adj5]),
    ]
    for rname, code, lz, K, vB, plist, qfn, bgfn in regime_defs:
        rows = []
        for p in plist:
            q = qfn(p)
            bg = bgfn(p)
            w0a, w1a = rq.exact_css_noisy_correlated_cosets(code.hz, lz, K, p, p, q_meas=q, bg_hyperedges=bg)
            w0b, w1b = rq.exact_css_noisy_correlated_cosets(code.hz, lz, K, p, vB, q_meas=q, bg_hyperedges=bg)
            st = rq.exact_minimax_relative_risk(w0a, w1a, w0b, w1b)
            rows.append({
                "p": p,
                "q": q,
                "bayes_risk_a": st["bayes_risk_a"],
                "bayes_risk_b": st["bayes_risk_b"],
                "minimax_abs_excess": st["minimax_abs_excess"],
                "minimax_rel_excess_pct": 100.0 * st["minimax_rel_excess"],
                "n_reversing_records": st["n_reversing_records"],
            })
        corr_regimes[rname] = {"code": code.name, "K": K, "v_B": vB, "rows": rows}

    # Distance-five arbitrarily large symmetric quadratic pair sweep (Theorem S4(iii) on Rep [[5,1,5]])
    rep5_quad_sweep_rows = []
    p_rep5_sweep = 2e-3
    for c2 in ([0.0, 1.0, 5.0, 50.0] if quick else [0.0, 0.5, 1.0, 2.0, 5.0, 10.0, 25.0, 50.0]):
        bg = [(e, c2 * p_rep5_sweep ** 2) for e in adj5] if c2 > 0.0 else []
        w0a, w1a = rq.exact_css_noisy_correlated_cosets(rep5.hz, lz5, 2, p_rep5_sweep, p_rep5_sweep, q_meas=0.0, bg_hyperedges=bg)
        w0b, w1b = rq.exact_css_noisy_correlated_cosets(rep5.hz, lz5, 2, p_rep5_sweep, 0.85, q_meas=0.0, bg_hyperedges=bg)
        st = rq.exact_minimax_relative_risk(w0a, w1a, w0b, w1b)
        rep5_quad_sweep_rows.append({
            "c2": c2,
            "p": p_rep5_sweep,
            "bayes_risk_a": st["bayes_risk_a"],
            "bayes_risk_b": st["bayes_risk_b"],
            "minimax_abs_excess": st["minimax_abs_excess"],
            "minimax_rel_excess_pct": 100.0 * st["minimax_rel_excess"],
            "n_reversing_records": st["n_reversing_records"],
        })

    part_c = {
        "effective_distances": deff_summary,
        "regimes": corr_regimes,
        "rep5_quad_c2_sweep": {
            "code": rep5.name,
            "K": 2,
            "p": p_rep5_sweep,
            "v_B": 0.85,
            "rows": rep5_quad_sweep_rows,
        },
    }

    # --- Part D: Exact noisy-witness invariants across 7 canonical CSS codes ---
    canonical_codes = [
        rep3,
        rep5,
        steane,
        rq.shor_code("x"),
        rq.shor_code("z"),
        surf9,
        rq.toric_code(3),
    ]
    part_d = [rq.noisy_witness_invariants(c, max_d_search=5, horizons=(2, 3, 4)) for c in canonical_codes]

    return {
        "metadata": {
            "script": "experiments/20_noisy_and_correlated_theory.py",
            "quick": quick,
            "fwht_vs_bruteforce_max_err": fwht_err,
            "k_round_indistinguishability_max_err": k_round_indist_err,
            "elapsed_sec": round(time.perf_counter() - t0, 3),
        },
        "part_a_proportional_noisy_readout": part_a,
        "part_b_joint_scaling_and_disappearance": part_b,
        "part_c_spatially_correlated_and_combined": part_c,
        "part_d_css_noisy_witness_invariants": part_d,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=DEFAULT_OUT)
    parser.add_argument("--quick", action="store_true")
    args = parser.parse_args()

    payload = run_all(quick=args.quick)
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

    meta = payload["metadata"]
    print(f"Saved {args.out} in {meta['elapsed_sec']:.2f}s "
          f"(FWHT err={meta['fwht_vs_bruteforce_max_err']:.2e}, "
          f"K-indist err={meta['k_round_indistinguishability_max_err']:.2e})")
    for item in payload["part_d_css_noisy_witness_invariants"]:
        k2 = item["by_horizon"]["2"]
        print(f"  {item['name']:34s} d={item['d_x']} N0={item['N0']:2d} NL={item['N_lbar']:2d} "
              f"v*={item['v_star']:.4f} mu_min={item['mu_min']} Q_ro(0)[K=2]={k2['Q_ro_0']:2d} kc={k2['kappa_c']:.3f}")


if __name__ == "__main__":
    main()
