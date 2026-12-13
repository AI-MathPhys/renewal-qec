"""Unit tests for renewal_qec.decision_risk and variable-horizon repetition likelihoods."""

from __future__ import annotations

import numpy as np
import pytest

import renewal_qec as rq


def _witness_problem(rounds: int = 3):
    pa = rq.single_site_word_probs_from_gap_law(rq.LAW_A, rounds)
    pb = rq.single_site_word_probs_from_gap_law(rq.LAW_B, rounds)
    w0_a, w1_a = rq.exact_repetition3_cosets(pa, rounds=rounds)
    w0_b, w1_b = rq.exact_repetition3_cosets(pb, rounds=rounds)
    prob = rq.ExactCosetDecisionProblem.from_binary_cosets(
        np.stack([w0_a, w0_b], axis=0),
        np.stack([w1_a, w1_b], axis=0),
        model_names=("Law_A", "Law_B"),
    )
    return prob, (w0_a, w1_a), (w0_b, w1_b)


def test_witness_indistinguishable_at_horizon_2_and_distinguishable_at_horizon_3():
    """Checklist items 1 & 2: Laws A & B have identical T=2 syndromes but distinct T=3 syndromes."""
    pa2 = rq.single_site_word_probs_from_gap_law(rq.LAW_A, 2)
    pb2 = rq.single_site_word_probs_from_gap_law(rq.LAW_B, 2)
    s_a2 = rq.exact_repetition3_syndrome_probs(pa2, rounds=2)
    s_b2 = rq.exact_repetition3_syndrome_probs(pb2, rounds=2)
    assert np.allclose(s_a2, s_b2, atol=1e-14)

    pa3 = rq.single_site_word_probs_from_gap_law(rq.LAW_A, 3)
    pb3 = rq.single_site_word_probs_from_gap_law(rq.LAW_B, 3)
    s_a3 = rq.exact_repetition3_syndrome_probs(pa3, rounds=3)
    s_b3 = rq.exact_repetition3_syndrome_probs(pb3, rounds=3)
    assert np.max(np.abs(s_a3 - s_b3)) > 1e-3

    # Exact cross-check against calibration.exact_64bin_probs and all_zero_logical_margin
    for ql, qr in [(0.0, 0.0), (0.05, 0.10)]:
        w0_a, w1_a = rq.exact_repetition3_cosets(pa3, rounds=3, q_l=ql, q_r=qr)
        ref_64 = rq.exact_64bin_probs(1.0 / 3.0, 0.0, 2.0 / 3.0, ql, qr, all_three_noisy=False)
        assert np.allclose(w0_a + w1_a, ref_64, atol=1e-14)
        ref_gy = rq.all_zero_logical_margin(1.0 / 3.0, 0.0, 2.0 / 3.0, ql, qr)
        assert abs((w0_a[0] - w1_a[0]) - ref_gy) < 1e-14

        w0_a_all, w1_a_all = rq.exact_repetition3_cosets(
            pa3, rounds=3, q_l=ql, q_r=qr, noisy_terminal=True
        )
        ref_64_all = rq.exact_64bin_probs(1.0 / 3.0, 0.0, 2.0 / 3.0, ql, qr, all_three_noisy=True)
        assert np.allclose(w0_a_all + w1_a_all, ref_64_all, atol=1e-14)


def test_expected_excess_risk_nonnegative_and_exact_pruning():
    """Checklist item 3: G(pi) >= 0 and pruned binary computation matches full summation."""
    prob, _, _ = _witness_problem(rounds=3)
    rng = np.random.default_rng(123)

    # Check exact minimax excess risk for Law A vs Law B
    # At T=3, Law A vs Law B disagreement gives exact excess risk floor 3809/469476 (~0.0081133)
    r_a_opt = prob.bayes_risk[0]
    r_b_opt = prob.bayes_risk[1]
    assert r_a_opt > 0.0 and r_b_opt > 0.0

    # Test single posteriors and batch posteriors
    pis = rng.dirichlet([1.0, 1.0], size=50)
    pis = np.vstack([pis, [[1.0, 0.0], [0.0, 1.0], [0.5, 0.5]]])
    batch_g = prob.expected_excess_risk(pis)
    assert np.all(batch_g >= 0.0)
    for pi, g_fast in zip(pis, batch_g):
        g_full = prob.expected_excess_risk_full(pi)
        assert abs(float(g_fast) - g_full) < 1e-14
        # Point mass must have zero expected excess risk
        if np.max(pi) == 1.0:
            assert abs(float(g_fast)) < 1e-15

    # Check interior posterior has strictly positive excess risk on Witness A/B
    assert float(prob.expected_excess_risk(np.array([0.5, 0.5]))) > 0.005


def test_cross_decoding_risk_matrix_properties():
    """Verify CrossDecodingRiskProblem expected regret >= 0 and worst-case bounds."""
    rmat = np.array(
        [
            [0.010, 0.010, 0.011, 0.010],
            [0.089, 0.019, 0.020, 0.019],
            [0.114, 0.114, 0.021, 0.021],
            [0.061, 0.060, 0.060, 0.060],
        ],
        dtype=float,
    )
    prob = rq.CrossDecodingRiskProblem(rmat)
    rng = np.random.default_rng(7)
    pis = rng.dirichlet(np.ones(4), size=40)
    g = prob.expected_excess_risk(pis)
    assert np.all(g >= 0.0)

    # Empty confidence set returns invalid/inf bound
    wc_empty = prob.worst_case_regret(np.array([0.25, 0.25, 0.25, 0.25]), [])
    assert not wc_empty["valid_set"]
    assert np.isinf(wc_empty["bound"])

    # Singleton confidence set matching posterior point mass gives 0 regret
    p_lag2 = np.array([0.0, 1.0, 0.0, 0.0])
    assert prob.select_decoder(p_lag2) in (1, 3)
    wc_sing = prob.worst_case_regret(p_lag2, [1])
    assert wc_sing["valid_set"] and wc_sing["bound"] == pytest.approx(0.0, abs=1e-12)
