"""End-to-end verification of every headline result reported in the manuscript."""

from __future__ import annotations

import json
from pathlib import Path

import renewal_qec as rq

ROOT = Path(__file__).resolve().parents[1]
RESULTS = ROOT / "results"
DATA = ROOT / "data"


def test_general_theory_and_calibration_results() -> None:
    d = json.loads((RESULTS / "general_theory_and_calibration.json").read_text())
    r15 = [r for r in d["part_a_refractory_dw"]["15"]["7"] if abs(r["p"] - 0.01) < 1e-9][0]
    assert 0.57 < r15["ratio_to_p"] < 0.59

    mm = d["part_b_arbitrary_horizon_K"]["d3_unconditional_minimax_vA_p_vB_075"]
    for k in (2, 3, 4, 5, 6):
        row = [r for r in mm[str(k)] if abs(r["p"] - 0.001) < 1e-9][0]
        assert row["max_k_round_marginal_diff"] < 1e-15
        assert abs(row["minimax_rel_excess"] - 10.0 / (21 * k - 7)) < 0.002

    cal = d["part_d_calibration_complexity"]
    assert cal["hoeffding_outer_box_N"] == 66228968
    assert cal["laws"]["law_a"]["full_mle_5param_n_5pct_crlb"] == 195
    assert cal["laws"]["law_b"]["full_mle_5param_n_5pct_crlb"] == 395


def test_multilogical_css_qldpc_results() -> None:
    d = json.loads((RESULTS / "multilogical_css_qldpc.json").read_text())
    meta = d["meta"]
    summ = d["summary"]
    assert meta["n_standard_codes"] == 12
    assert meta["n_random_codes"] == 60
    assert meta["combined_with_single_logical_audit_total"] == 199
    assert meta["violations"] == 0
    assert summ["overall_exact_max_abs_diff_p1e4"] < 1e-4
    assert summ["max_other_class_ratio_p1e4"] < 5e-4
    for rec in d["standard_codes"] + d["random_codes"]:
        assert rec["k"] >= 2 and rec["d_x"] % 2 == 1 and rec["n_other_nontrivial_leading"] == 0


def test_exact_bayes_d3_results() -> None:
    d = json.loads((RESULTS / "exact_bayes_d3_validation.json").read_text())
    pa = d["part_a_exact_bayes_d3"]
    assert pa["fwht_vs_bruteforce_max_err"] < 1e-14
    paired = pa["paired_16384_shots"]
    assert len(paired) == 11
    for key, entry in paired.items():
        dec = entry["decomposition"]
        assert dec["fe_approx_gap_full"]["delta_pp"] > 0.0
        assert dec["paired_inference_gap_full_pp"] == dec["fe_approx_gap_full"]["delta_pp"]
        assert 0.0 < dec["fe_share_intrinsic_pct"] < 100.0
        expected_share = round(
            100.0 * dec["fe_trunc_m1_minus_full_samp"]["delta_pp"] / dec["intrinsic_trunc_m1_minus_full_exact_pp"],
            2,
        )
        assert dec["fe_share_intrinsic_pct"] == expected_share
        if key.startswith(("lag2_", "lag3_")):
            assert (
                dec["intrinsic_trunc_m1_minus_full_exact_pp"]
                > dec["fe_trunc_m1_minus_full_samp"]["delta_pp"]
                > 0.0
            )
    d_iz4 = paired["lag2_indep_z_t4_q002"]["decomposition"]
    assert d_iz4["intrinsic_trunc_m1_over_full_exact"] > 3.0
    assert d_iz4["fe_share_intrinsic_pct"] == 22.26
    assert d_iz4["fe_minus_bayes_full_pop_table_s5_pp"] == 1.58
    assert d_iz4["paired_inference_gap_full_pp"] == 1.5503
    for lname in ("law_a", "law_b"):
        for row in d["part_c_renewal_cone_mle_audit"][lname]:
            assert row["frac_exact_renewal_cone"] == 1.0


def test_memory_hierarchy_and_fss_thresholds() -> None:
    mh = json.loads((RESULTS / "memory_hierarchy_summary.json").read_text())
    assert mh["shots_per_cell"] == 2048
    assert mh["regimes"]["lag2_shared_x"]["distances"]["11"]["contrasts"]["markov1_minus_oracle"]["lo_pp"] > 5.0
    assert mh["regimes"]["lag3_shared_x"]["distances"]["11"]["contrasts"]["markov2_minus_markov3"]["lo_pp"] > 8.0

    fss = json.loads((RESULTS / "threshold_fss_validation.json").read_text())
    for reg in ("shared_x", "indep_z"):
        rv = fss["regimes"][reg]
        for tag in ("d5_15", "d7_15", "d9_15"):
            fm1 = rv["fss"]["markov_1"][tag]["logistic_quad"]
            ffu = rv["fss"]["full_renewal"][tag]["logistic_quad"]
            rat = rv["fss"]["ratio"][tag]
            assert ffu["p_c"] > fm1["p_c"] and rat["ci95"][0] > 1.4
            assert fm1["chi2_per_dof"] < 3.0 and ffu["chi2_per_dof"] < 3.0
    cats = fss["phase_diagram_bootstrap"]["category_counts"]
    assert sum(cats.values()) == 36
    assert cats["memory_stabilized_confirmed"] == 5
    assert cats["memory_stabilized_confirmed"] + cats["memory_stabilized_uncertain"] == 11
    assert "paired_joint_bootstrap_audit" in fss
    assert fss["paired_joint_bootstrap_audit"]["regimes"]["shared_x"]["fss_logistic_quad"]["d5_15"]["paired_joint_points"] == 0
    assert fss["paired_joint_bootstrap_audit"]["regimes"]["indep_z"]["fss_logistic_quad"]["d5_15"]["paired_joint_points"] == 6

    spd = json.loads((RESULTS / "scaling_phase_diagram.json").read_text())
    eps = spd["sweep_c_fixed_d7_duration"]["eps_per_round"]
    assert eps["markov_1"]["eps_per_round_pct"] / eps["full_renewal"]["eps_per_round_pct"] > 4.0


def test_hardware_and_replay_archives() -> None:
    # Verify repetition-code summary (and raw blocks directly if Zenodo data/ archive is unpacked)
    hw_rep = (
        rq.summarize_hardware_archive(DATA / "hardware_replay")
        if (DATA / "hardware_replay").is_dir()
        else json.loads((RESULTS / "hardware_transfer_summary.json").read_text())
    )
    assert abs(hw_rep["static_logloss"] - 0.196280) < 1e-6
    assert abs(hw_rep["age_logloss"] - 0.179660) < 1e-6
    assert hw_rep["subcode_d5"]["static_errors"] == 1671
    assert hw_rep["subcode_d5"]["age_errors"] == 1674

    # Verify Willow 2024/2026 joint temporal + 2x2 factorial + burst sweep JSONs
    hw_j = json.loads((RESULTS / "hardware_joint_temporal.json").read_text())
    assert hw_j["part_a_willow_105q"]["pooled"]["all_12_memories"]["n_shots"] == 300000
    assert hw_j["part_b_willow_2026_rl"]["pooled"]["all_4_2026_rl"]["si1000"]["n_shots"] == 200000

    val = json.loads((RESULTS / "validation_css_burst_bootstrap.json").read_text())
    assert val["part1_css_audit"]["n_random_codes"] == 120
    assert val["part1_css_audit"]["n_violations"] == 0
    fac = val["part3_hardware_bootstrap_factorial"]["factorial_2x2"]["pooled_contrasts_b512"]
    assert fac["A_minus_C_hyperedge_bp"]["boot_ci95_pp"][0] > 0.2
    assert abs(fac["C_minus_D_tls_in_bm"]["delta_pp"]) < 0.05

    # Verify matched 4-arm replay & expanded 48,640-circuit replay
    mr = json.loads((RESULTS / "matched_replay_summary.json").read_text())
    assert mr["7"]["arms"]["renewal"]["errors"] == 241
    assert mr["11"]["arms"]["renewal"]["errors"] == 172
    er = json.loads((RESULTS / "expanded_replay_summary.json").read_text())
    assert er["total_paired_circuits"] == 48640

    # Verify extended Willow forecasting / sliding-window & geometry summary JSONs
    eh = json.loads((RESULTS / "extended_hardware_summary.json").read_text())
    assert eh["repetition_d29"]["sliding_25_d5_windows_2048"]["n_windows"] == 25
    assert eh["willow_surface_code"]["d7_at_q6_7_X_r70"]["forecast"]["lag1_share_pct"] > 99.0
    et = json.loads((RESULTS / "extended_theory_summary.json").read_text())
    assert len(et["surface_code_geometry"]) == 6
    sc = json.loads((RESULTS / "scaling_summary.json").read_text())
    assert sc["total_test_circuits"] == 276480 and len(sc["cells"]) == 36
