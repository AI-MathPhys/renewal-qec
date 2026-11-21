"""Unit and verification tests for all exact rational-arithmetic theoretical results."""

from __future__ import annotations

from fractions import Fraction as F

from renewal_qec.exact import (
    Band,
    LAW_A,
    LAW_B,
    NOISY_READOUT_RATES,
    audit_noisy_law,
    cross_check_moments,
    outer_margin,
    two_round_difference_table,
    verify_all_exact_claims,
    verify_all_identification,
    verify_calibration_and_regret,
    verify_two_round_switch,
    witness_all_zero_posteriors,
)


def test_two_round_switching_theorem() -> None:
    """Verify Theorem 1 and Table 3 exact rational risks and nonzero-syndrome flip."""
    res = verify_two_round_switch()
    assert res["matched_risk"] == "3/8"
    assert res["iid_risk"] == "5/12"
    assert res["excess_risk"] == "1/24"
    assert res["disagreement_records"] == 3
    assert res["persistent_masses_4096"] == {"iid": [90, 54], "persistent": [14, 66]}


def test_three_round_ambiguity_witness() -> None:
    """Verify Proposition 1 and Figure 1 three-round ambiguity witness."""
    t_a = two_round_difference_table(LAW_A)
    t_b = two_round_difference_table(LAW_B)
    assert t_a == t_b
    assert len(t_a) == 7 and all(len(row) == 7 for row in t_a)

    m_a, c_a = cross_check_moments(LAW_A)
    m_b, c_b = cross_check_moments(LAW_B)
    assert m_a == m_b == F(1, 9)
    assert c_a[1] == c_b[1] == F(-1, 27)
    assert c_a[2] == F(5, 81)
    assert c_b[2] == F(23, 243)

    post_a = witness_all_zero_posteriors(LAW_A)
    post_b = witness_all_zero_posteriors(LAW_B)
    assert post_a["p_X123"] == F(29, 45)
    assert post_b["p_I"] == F(1024, 1755)

    id_res = verify_all_identification()
    assert id_res["law_a"]["winner"] == "X1X2X3"
    assert id_res["law_b"]["winner"] == "I"


def test_regret_floor_and_noisy_readout_certification() -> None:
    """Verify Corollary 1 regret floor, Proposition 2 noisy cancellation, and Theorem 2 Band."""
    cal = verify_calibration_and_regret()
    assert cal["minimax_regret_floor"] == "3809/469476"
    assert abs(cal["minimax_regret_percentage_points"] - 0.81132999) < 1e-6

    moments_a, margin_a = audit_noisy_law(LAW_A, NOISY_READOUT_RATES)
    moments_b, margin_b = audit_noisy_law(LAW_B, NOISY_READOUT_RATES)
    assert margin_a == F(-494141, 29160000)
    assert margin_b == F(8124157, 787320000)

    band_a = outer_margin(moments_a, F(1, 1250))
    band_b = outer_margin(moments_b, F(1, 1250))
    assert band_a.hi < 0
    assert band_b.lo > 0
    assert isinstance(band_a, Band)


def test_consolidated_exact_claims_report() -> None:
    """Verify the top-level consolidated exact verification dictionary."""
    report = verify_all_exact_claims()
    assert report["three_round_witness"]["two_round_tables_equal"] is True
    assert report["three_round_witness"]["hoeffding_shots_5pct"] == 22112
