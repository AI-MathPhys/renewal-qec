"""Unit tests for noisy syndrome extraction and spatially correlated background
fault extensions (SI Sections A.5.1–A.5.3: Theorems S2-S4, Corollary S3, Proposition S2).
"""

from __future__ import annotations

import numpy as np
import pytest

import renewal_qec as rq


def _brute_force_rep3(
    lz: np.ndarray,
    K: int,
    p: float,
    v: float,
    q_meas: float,
    pair_rate: float = 0.0,
) -> tuple[np.ndarray, np.ndarray]:
    """Direct trajectory sum on [[3,1,3]] to cross-check MacWilliams FWHT."""
    T = K + 1
    wp = np.zeros(1 << T, dtype=np.float64)
    wp[0] = 1.0 - T * p + p * v
    wp[1 << 0] = p * (1.0 - v)
    wp[1 << K] = p * (1.0 - v)
    for t in range(1, K):
        wp[1 << t] = p
    wp[(1 << 0) | (1 << K)] = p * v
    supp = np.where(wp > 0.0)[0]

    bg_1r = (
        [
            ((0, 0, 0), (1.0 - pair_rate) ** 2),
            ((1, 1, 0), pair_rate * (1.0 - pair_rate)),
            ((0, 1, 1), pair_rate * (1.0 - pair_rate)),
            ((1, 0, 1), pair_rate ** 2),
        ]
        if pair_rate > 0.0
        else [((0, 0, 0), 1.0)]
    )
    bg_seqs: list[tuple[list[tuple[int, int, int]], float]] = [([], 1.0)]
    for _ in range(T):
        bg_seqs = [(seq + [vec], pr * p1) for seq, pr in bg_seqs for vec, p1 in bg_1r]

    w_id = np.zeros((2, 1 << (2 * T)), dtype=np.float64)
    for w0 in supp:
        for w1 in supp:
            for w2 in supp:
                p_ren = float(wp[w0] * wp[w1] * wp[w2])
                for bseq, p_bg in bg_seqs:
                    c0 = c1 = c2 = 0
                    syn = 0
                    for t in range(T):
                        c0 ^= ((w0 >> t) & 1) ^ bseq[t][0]
                        c1 ^= ((w1 >> t) & 1) ^ bseq[t][1]
                        c2 ^= ((w2 >> t) & 1) ^ bseq[t][2]
                        st = (c0 ^ c1) | ((c1 ^ c2) << 1)
                        syn |= st << (2 * t)
                    cls = int((lz[0] * c0 + lz[1] * c1 + lz[2] * c2) & 1)
                    w_id[cls, syn] += p_ren * p_bg

    t1 = np.zeros((4, 4), dtype=np.float64)
    for s in range(4):
        for o in range(4):
            d = bin(s ^ o).count("1")
            t1[s, o] = (q_meas ** d) * ((1.0 - q_meas) ** (2 - d))
    arr = w_id.reshape((2,) + (4,) * T)
    for t in range(K):
        ax = T - t
        arr = np.moveaxis(np.tensordot(arr, t1, axes=([ax], [0])), -1, ax)
    flat = arr.reshape(2, 1 << (2 * T))
    return flat[0], flat[1]


def test_fwht_matches_brute_force_noisy_and_correlated() -> None:
    rep3 = rq.repetition_code(3)
    lz3 = rq.logical_z_basis(rep3)[0]
    w0_bf, w1_bf = _brute_force_rep3(lz3, K=2, p=0.01, v=0.75, q_meas=0.02, pair_rate=0.005)
    w0_fw, w1_fw = rq.exact_css_noisy_correlated_cosets(
        rep3.hz, lz3, K=2, p=0.01, v=0.75, q_meas=0.02,
        bg_hyperedges=[((0, 1), 0.005), ((1, 2), 0.005)],
    )
    assert np.max(np.abs(w0_bf - w0_fw)) < 1e-14
    assert np.max(np.abs(w1_bf - w1_fw)) < 1e-14
    assert abs(float(np.sum(w0_fw + w1_fw)) - 1.0) < 1e-14


def test_k_round_indistinguishability_under_combined_relaxations() -> None:
    rep3 = rq.repetition_code(3)
    lz3 = rq.logical_z_basis(rep3)[0]
    bg = [((0, 1), 0.004), ((1, 2), 0.006)]
    w0a, w1a = rq.exact_css_noisy_correlated_cosets(
        rep3.hz, lz3, K=2, p=0.01, v=0.01, q_meas=0.03, bg_hyperedges=bg, q_data_term=0.02,
    )
    w0b, w1b = rq.exact_css_noisy_correlated_cosets(
        rep3.hz, lz3, K=2, p=0.01, v=0.80, q_meas=0.03, bg_hyperedges=bg, q_data_term=0.02,
    )
    # Marginalize out terminal round (top 2 syndrome bits)
    pa_2r = (w0a + w1a).reshape(4, 16).sum(axis=0)
    pb_2r = (w0b + w1b).reshape(4, 16).sum(axis=0)
    assert np.max(np.abs(pa_2r - pb_2r)) < 1e-15


def test_noisy_witness_invariants_across_canonical_css_codes() -> None:
    rep3 = rq.noisy_witness_invariants(rq.repetition_code(3))
    steane = rq.noisy_witness_invariants(rq.steane_code())
    surf9 = rq.noisy_witness_invariants(rq.rotated_surface_d3_code())
    toric = rq.noisy_witness_invariants(rq.toric_code(3))

    assert rep3["mu_min"] == 1 and rep3["by_horizon"]["2"]["kappa_c"] == pytest.approx(1.0)
    assert steane["mu_min"] == 1 and steane["by_horizon"]["2"]["kappa_c"] == pytest.approx(1.0 / 3.0)
    assert surf9["mu_min"] == 1 and surf9["by_horizon"]["2"]["kappa_c"] == pytest.approx(0.5)
    # Periodic toric code has Z-check degree 2 on every qubit => mu_min = 2
    assert toric["mu_min"] == 2
    assert toric["by_horizon"]["2"]["kappa_c"] == pytest.approx(1.0 / 3.0)
    assert toric["by_horizon"]["3"]["kappa_c"] == pytest.approx(0.25)


def test_theorem_s6_proportional_plateau_and_corollary_s3_dichotomy() -> None:
    rep3 = rq.repetition_code(3)
    lz3 = rq.logical_z_basis(rep3)[0]

    # Proportional q = c * p converges to exact 10/71 = 14.0845% plateau for c >= 1
    p = 1e-4
    w0a, w1a = rq.exact_css_noisy_correlated_cosets(rep3.hz, lz3, 2, p, p, q_meas=p)
    w0b, w1b = rq.exact_css_noisy_correlated_cosets(rep3.hz, lz3, 2, p, 0.75, q_meas=p)
    st = rq.exact_minimax_relative_risk(w0a, w1a, w0b, w1b)
    assert abs(100.0 * st["minimax_rel_excess"] - 1000.0 / 71.0) < 0.02

    # Joint scaling dichotomy along q = sqrt(kappa * p): positive at kappa=0.5, zero at kappa=1.0
    p_kap = 1e-5
    q_sub = (0.5 * p_kap) ** 0.5
    q_crit = (1.0 * p_kap) ** 0.5
    st_sub = rq.exact_minimax_relative_risk(
        *rq.exact_css_noisy_correlated_cosets(rep3.hz, lz3, 2, p_kap, p_kap, q_meas=q_sub),
        *rq.exact_css_noisy_correlated_cosets(rep3.hz, lz3, 2, p_kap, 0.75, q_meas=q_sub),
    )
    st_crit = rq.exact_minimax_relative_risk(
        *rq.exact_css_noisy_correlated_cosets(rep3.hz, lz3, 2, p_kap, p_kap, q_meas=q_crit),
        *rq.exact_css_noisy_correlated_cosets(rep3.hz, lz3, 2, p_kap, 0.75, q_meas=q_crit),
    )
    assert 5.5 < 100.0 * st_sub["minimax_rel_excess"] < 6.5
    assert st_crit["minimax_rel_excess"] == 0.0 and st_crit["n_reversing_records"] == 0

    # Fixed intermediate readout noise global disappearance (Corollary S3(iii))
    st_fixed = rq.exact_minimax_relative_risk(
        *rq.exact_css_noisy_correlated_cosets(rep3.hz, lz3, 2, 1e-3, 1e-3, q_meas=0.05),
        *rq.exact_css_noisy_correlated_cosets(rep3.hz, lz3, 2, 1e-3, 0.75, q_meas=0.05),
    )
    assert st_fixed["minimax_rel_excess"] == 0.0 and st_fixed["n_reversing_records"] == 0

    # Theorem S3: destructive terminal data-qubit readout q_data = 3p with q_meas = p survives
    st_term = rq.exact_minimax_relative_risk(
        *rq.exact_css_noisy_correlated_cosets(rep3.hz, lz3, 2, p, p, q_meas=p, q_data_term=3.0 * p),
        *rq.exact_css_noisy_correlated_cosets(rep3.hz, lz3, 2, p, 0.75, q_meas=p, q_data_term=3.0 * p),
    )
    assert 10.0 < 100.0 * st_term["minimax_rel_excess"] < 14.0


def test_proposition_s4_geometric_dichotomy_and_order_p_counterexample() -> None:
    rep3 = rq.repetition_code(3)
    lz3 = rq.logical_z_basis(rep3)[0]
    surf9 = rq.rotated_surface_d3_code()
    lz9 = rq.logical_z_basis(surf9)[0]
    row_pairs = [(0, 1), (1, 2), (3, 4), (4, 5), (6, 7), (7, 8)]
    col_pairs = [(0, 3), (3, 6), (1, 4), (4, 7), (2, 5), (5, 8)]

    assert rq.effective_hyperedge_distance(surf9, col_pairs, max_cost=4) == 3
    assert rq.effective_hyperedge_distance(surf9, row_pairs, max_cost=4) == 2

    p = 1e-4
    # Prop. S2(i): Perpendicular linear pairs (d_eff = 3) + noisy readout q = p survives
    st_perp = rq.exact_minimax_relative_risk(
        *rq.exact_css_noisy_correlated_cosets(
            surf9.hz, lz9, 2, p, p, q_meas=p, bg_hyperedges=[(e, p) for e in col_pairs]
        ),
        *rq.exact_css_noisy_correlated_cosets(
            surf9.hz, lz9, 2, p, 0.75, q_meas=p, bg_hyperedges=[(e, p) for e in col_pairs]
        ),
    )
    # Prop. S2(ii): Parallel linear pairs at c = 1 (outside (1 - v_B, 1)) collapse as O(p)
    st_par = rq.exact_minimax_relative_risk(
        *rq.exact_css_noisy_correlated_cosets(
            surf9.hz, lz9, 2, p, p, q_meas=0.0, bg_hyperedges=[(e, p) for e in row_pairs]
        ),
        *rq.exact_css_noisy_correlated_cosets(
            surf9.hz, lz9, 2, p, 0.75, q_meas=0.0, bg_hyperedges=[(e, p) for e in row_pairs]
        ),
    )
    assert 11.0 < 100.0 * st_perp["minimax_rel_excess"] < 12.0
    assert 100.0 * st_par["minimax_rel_excess"] < 0.02
    assert st_par["bayes_risk_a"] > 1e-3  # O(p) instead of O(p^2)

    # Prop. S2(iii): Order-Theta(p) counterexample when 1 - v_B < c < 1 despite d_eff = 2
    st_rep3_ce = rq.exact_minimax_relative_risk(
        *rq.exact_css_noisy_correlated_cosets(
            rep3.hz, lz3, 2, p, p, q_meas=0.0, bg_hyperedges=[((0, 1), 0.5 * p)]
        ),
        *rq.exact_css_noisy_correlated_cosets(
            rep3.hz, lz3, 2, p, 0.75, q_meas=0.0, bg_hyperedges=[((0, 1), 0.5 * p)]
        ),
    )
    assert abs(st_rep3_ce["minimax_abs_excess"] / p - 1.0 / 3.0) < 1e-3
    assert abs(100.0 * st_rep3_ce["minimax_rel_excess"] - 200.0 / 7.0) < 0.05

    st_surf9_ce = rq.exact_minimax_relative_risk(
        *rq.exact_css_noisy_correlated_cosets(
            surf9.hz, lz9, 2, p, p, q_meas=p, bg_hyperedges=[(e, 0.5 * p) for e in row_pairs]
        ),
        *rq.exact_css_noisy_correlated_cosets(
            surf9.hz, lz9, 2, p, 0.75, q_meas=p, bg_hyperedges=[(e, 0.5 * p) for e in row_pairs]
        ),
    )
    assert 28.0 < 100.0 * st_surf9_ce["minimax_rel_excess"] < 29.0


def test_theorem_s8_rep5_arbitrarily_large_quadratic_pairs() -> None:
    rep5 = rq.repetition_code(5)
    lz5 = rq.logical_z_basis(rep5)[0]
    adj5 = [(0, 1), (1, 2), (2, 3), (3, 4)]
    p = 2e-3
    st = rq.exact_minimax_relative_risk(
        *rq.exact_css_noisy_correlated_cosets(
            rep5.hz, lz5, 2, p, p, q_meas=0.0, bg_hyperedges=[(e, 50.0 * p ** 2) for e in adj5]
        ),
        *rq.exact_css_noisy_correlated_cosets(
            rep5.hz, lz5, 2, p, 0.85, q_meas=0.0, bg_hyperedges=[(e, 50.0 * p ** 2) for e in adj5]
        ),
    )
    assert 19.0 < 100.0 * st["minimax_rel_excess"] < 20.5
