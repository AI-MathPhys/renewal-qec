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


def test_adaptive_repetition_and_robustness_results() -> None:
    rep = json.loads((RESULTS / "adaptive_repetition.json").read_text())
    # Witness Laws A & B sanity check: T=2 uninformative, T=3 resolves immediately
    wit_id = rep["witness_sanity_check"]["ideal"]
    assert wit_id["max_abs_diff_T2_syndrome"] == 0.0
    assert wit_id["exact_1shot_utility_T2"]["utility_per_cost"] < 1e-12
    assert wit_id["exact_1shot_utility_T3"]["utility_per_cost"] > 1e-4
    for law in ("Law_A", "Law_B"):
        assert wit_id["laws"][law]["decision_oriented"]["certified_rate"] == 1.0
        assert wit_id["laws"][law]["fixed_short"]["certified_rate"] == 0.0
        assert wit_id["laws"][law]["decision_oriented"]["coverage_rate"] >= 0.95

    # Primary multi-lag T=6: decision-oriented stopping beats statistical param-stop by >= 3x on lag2/3/5
    p3 = rep["primary_multilag_p003"]
    for lk, min_speedup in [("lag2_v75", 3.0), ("lag3_v75", 3.5), ("lag5_v75", 9.0)]:
        pols = p3[lk]["policies"]
        assert pols["decision_oriented"]["certified_rate"] == 1.0
        assert pols["decision_oriented"]["mean_rel_excess_pct"] < 1.0
        assert pols["fixed_short"]["certified_rate"] < 0.02
        speedup = pols["info_gain_param_stop"]["median_cost"] / pols["decision_oriented"]["median_cost"]
        assert speedup >= min_speedup

    # Robustness: optional-stopping empirical coverage exceeds nominal 1-alpha across all 9 cells
    rob = json.loads((RESULTS / "adaptive_robustness.json").read_text())
    c8 = rob["check8_optional_stopping_coverage"]
    for akey, nom in [("alpha_10", 0.90), ("alpha_05", 0.95), ("alpha_01", 0.99)]:
        for pol in ("decision_oriented", "info_gain", "fixed_full"):
            m = c8[f"{akey}__{pol}"]
            assert m["replicates"] == 1000
            assert m["coverage_rate"] >= nom
            assert m["cert_error_rate"] <= 0.01

    # Check 9: horizon-capped abstention never produces high false certification
    c9 = rob["check9_max_horizon_abstention"]
    assert c9["witness_T2_only"]["certified_rate"] == 0.0
    assert c9["witness_T2_only"]["stop_reasons"]["no_informative_action"] == 200
    assert c9["lag3_capped_Tmax2"]["certified_rate"] <= 0.02
    assert c9["lag3_capped_Tmax3"]["certified_rate"] <= 0.02


def test_cross_hardware_validation_results() -> None:
    xhw = json.loads((RESULTS / "cross_hardware_validation.json").read_text())
    meta = xhw["metadata"]
    assert meta["n_conditions"] == 46
    assert set(meta["manufacturers"]) == {"IBM", "Rigetti", "Google"}
    assert meta["total_heldout_shots"] == 2506528

    # Rigetti reset intervention collapses lag-2 gain by >5x
    rig = xhw["interventions"]["rigetti_reset_intervention"]
    assert rig["without_resets_mean_lag2_gain_pp"] > 1.0
    assert rig["with_resets_mean_lag2_gain_pp"] < 0.25
    assert rig["without_resets_mean_r2"] > 1.8 * rig["with_resets_mean_r2"]

    # Renewal outperforms MLE 2-state HMM on >= 44/46 conditions
    wins = sum(
        1 for c in xhw["conditions"]
        if c["temporal_stats"]["ll_renewal"] < c["temporal_stats"]["ll_hmm"]
    )
    assert wins >= 44

    # Predictive indicator ranking: predictive_logloss_gain leads across 46 conditions
    inds = xhw["predictive_indicator_analysis"]["indicators"]
    assert inds["predictive_logloss_gain"]["spearman_rho_abs_pp"] > 0.75
    assert inds["predictive_logloss_gain"]["pearson_r_abs_pp"] > 0.75
    assert inds["lag2_autocorr"]["spearman_rho_abs_pp"] > 0.70
    assert inds["estimated_logical_regret_pp"]["spearman_rho_abs_pp"] > 0.55


def test_adaptive_hardware_results() -> None:
    hw = json.loads((RESULTS / "adaptive_hardware.json").read_text())
    w24 = hw["willow2024"]
    assert w24["n_memories"] == 12
    assert w24["total_heldout_shots"] == 300000
    assert w24["pooled_data_saving_ratio"] > 8.0
    assert abs(w24["pooled_adaptive_vs_static"]["delta_pp"]) < 0.02
    assert w24["selected_model_counts"]["static"] == 8

    w26 = hw["willow2026"]
    assert w26["SI1000"]["total_heldout_shots"] == 200000
    assert w26["Freq"]["total_heldout_shots"] == 200000
    assert w26["Freq"]["pooled_data_saving_ratio"] > 10.0

    rep = hw["rep_d29"]
    assert rep["n_test"] == 8192
    assert rep["trajectory"][0]["n_cal_shots"] == 256
    assert rep["trajectory"][0]["chosen_temporal_order"] == "lag1"
    assert rep["trajectory"][0]["val_lag1_share_of_age_gain"] > 0.94


def test_adaptive_surface_code_results() -> None:
    surf = json.loads((RESULTS / "adaptive_surface_code.json").read_text())
    sa = surf["stage_a_exact_d3"]
    assert len(sa) == 6
    # Exact d=3 p=0.01, q=0.002: >= 6x savings on lag2_v75_coupled over stat param stop
    p10q2 = sa["p10_q02"]["targets"]["lag2_v75_coupled"]["policies"]
    assert p10q2["decision_oriented"]["certified_rate"] == 1.0
    assert p10q2["decision_oriented"]["coverage_rate"] >= 0.95
    assert p10q2["info_gain_param_stop"]["median_cost"] / p10q2["decision_oriented"]["median_cost"] > 7.5
    assert sa["p30_q02"]["targets"]["lag2_v75_indep"]["policies"]["fixed_short"]["certified_rate"] <= 0.05

    sb = surf["stage_b_scalable"]
    assert set(sb.keys()) == {"5", "7", "9", "11"}
    for d_str in ("5", "7", "9", "11"):
        targs = sb[d_str]["targets"]
        # Decision-equivalent nominal_shared achieves >= 3.5x savings over stat param stop
        nom = targs["nominal_shared"]["policies"]
        assert nom["decision_oriented"]["certified_rate"] == 1.0
        assert nom["info_gain_param_stop"]["median_cost"] / nom["decision_oriented"]["median_cost"] > 3.5
        # Delayed lag2_indep achieves 100% cert and matches best-in-library held-out error
        l2 = targs["lag2_indep"]["policies"]["decision_oriented"]
        assert l2["certified_rate"] == 1.0
        assert l2["mean_rel_excess_pct"] < 1.0
    # Distance-11 lag2_indep held-out error drops below 0.5% under matched calibration vs >5% under fixed-short
    d11_l2 = sb["11"]["targets"]["lag2_indep"]
    assert d11_l2["heldout_best_in_library_pct"] < 0.5
    assert d11_l2["policies"]["decision_oriented"]["mean_deployed_risk_pct"] < 0.5
    assert d11_l2["policies"]["fixed_short"]["mean_deployed_risk_pct"] > 5.0


def test_consolidation_experiments_15_to_19_results() -> None:
    """Verify key quantitative claims across consolidation Experiments 15-19."""
    # Experiment 15: misspecification rescue, conventional stopping baselines, & hardware safety guards
    r15 = json.loads((RESULTS / "robust_adaptive_calibration.json").read_text())
    syn = r15["part_a_b_synthetic_robustness"]
    for gname in ("nonrenewal_regime_hmm", "persistent_burst_hmm", "mixture_mem_lag3", "noisy_readout_005_010"):
        assert syn[gname]["v0_renewal_unguarded"]["spurious_cert_rate"] >= 0.70
        assert syn[gname]["v2_heterogeneous_lowdim_guard"]["spurious_cert_rate"] <= 0.02
    assert syn["withheld_extreme_noisy_readout"]["v2_heterogeneous_lowdim_guard"]["spurious_cert_rate"] == 0.0
    assert syn["withheld_extreme_noisy_readout"]["v2_heterogeneous_lowdim_guard"]["inadequate_rate"] >= 0.95
    assert syn["withheld_3state_cyclic_hmm"]["v2_heterogeneous_lowdim_guard"]["certified_rate"] >= 0.95
    assert syn["infamily_lag3_v75"]["v2_heterogeneous_lowdim_guard"]["certified_rate"] == 1.0
    conv_l5 = r15["part_d_conventional_stopping_baselines"]["lag5_v75"]
    assert conv_l5["info_gain_tv_001"]["median_cost"] / conv_l5["decision_oriented"]["median_cost"] >= 9.0
    assert conv_l5["info_gain_kl_5e4"]["median_cost"] / conv_l5["decision_oriented"]["median_cost"] >= 9.0
    assert conv_l5["info_gain_param_tol_15"]["median_cost"] / conv_l5["decision_oriented"]["median_cost"] >= 9.0
    hw15 = r15["part_c_hardware_safety_guards"]["vendor_summary"]
    assert hw15["Google_Willow2026"]["mean_unlabeled_eps10_gain_pp"] == 0.0
    assert hw15["Google_Willow2026"]["mean_unprotected_gain_pp"] < -0.25

    # Experiment 16: Theorem S14 paired vs marginal risk-matrix audit & Theorem S13 KL lower bounds (alpha=beta=0.05)
    r16 = json.loads((RESULTS / "risk_matrix_and_info_bounds.json").read_text())
    pa = r16["part_a_risk_matrix_certification_audit"]
    d5_8k = pa["d5"]["ladder"]["8192"]["adaptive_episodes"]
    d5_32k = pa["d5"]["ladder"]["32768"]["adaptive_episodes"]
    for reg in ("lag2_indep", "lag2_shared", "lag3_shared"):
        assert d5_8k[reg]["marginal_rel10"]["certified_rate"] == 0.0
        assert d5_8k[reg]["paired_rel10"]["certified_rate"] == 1.0
    assert d5_32k["nominal_shared"]["marginal_rel10"]["certified_rate"] == 0.0
    assert d5_32k["nominal_shared"]["paired_rel10"]["certified_rate"] == 1.0
    pb = r16["part_b_information_lower_bounds"]
    assert pb["witness_laws_AB"]["ideal"]["alpha"] == 0.05
    assert pb["witness_laws_AB"]["ideal"]["beta"] == 0.05
    assert pb["witness_laws_AB"]["ideal"]["T2_only_kl_nats"] == 0.0
    assert abs(pb["witness_laws_AB"]["ideal"]["Law_A"]["lower_bound_rounds"] - 26.97) < 0.02
    assert abs(pb["witness_laws_AB"]["ideal"]["Law_B"]["lower_bound_rounds"] - 32.24) < 0.02
    assert abs(pb["witness_laws_AB"]["noisy_005_010"]["Law_A"]["lower_bound_rounds"] - 63.90) < 0.02
    assert abs(pb["witness_laws_AB"]["noisy_005_010"]["Law_B"]["lower_bound_rounds"] - 68.47) < 0.02
    assert abs(pb["multilag_T6_hardest_rival"]["0.030"]["lag3_v75"]["exact_kl_lower_bound_rounds"] - 69.86) < 0.02
    assert abs(pb["multilag_T6_hardest_rival"]["0.030"]["lag5_v75"]["exact_kl_lower_bound_rounds"] - 61.19) < 0.02
    assert pb["witness_laws_AB"]["noisy_005_010"]["Law_B"]["ratio_mean_to_lb"] < 2.5
    assert pb["multilag_T6_hardest_rival"]["0.030"]["lag3_v75"]["ratio_do_mean_to_lb"] < 4.0

    # Witness tolerance check (Section E.5 & Table S9)
    wt = json.loads((RESULTS / "witness_tolerance_check.json").read_text())["results"]
    assert abs(wt["ideal"]["initial_equal_prior_worst_rel_excess_pct"] - 6.682) < 0.002
    assert abs(wt["ideal"]["randomized_minimax_rel_excess_pct"] - 3.863) < 0.002
    assert wt["ideal"]["tolerances"]["10pct"]["Law_A"]["mean_rounds"] == 0.0
    assert wt["ideal"]["tolerances"]["2pct"]["Law_A"]["mean_rounds"] == 112.64
    assert wt["ideal"]["tolerances"]["2pct"]["Law_B"]["mean_rounds"] == 110.08
    assert wt["noisy_005_010"]["tolerances"]["2pct"]["Law_A"]["mean_rounds"] == 169.60
    assert wt["noisy_005_010"]["tolerances"]["2pct"]["Law_B"]["mean_rounds"] == 173.44

    # Experiment 17: Nested 40/20/40 cross-hardware evaluation & untouched confirmatory IBM configs
    r17 = json.loads((RESULTS / "nested_cross_hardware.json").read_text())
    s17 = r17["summary"]
    assert s17["ibm_untouched_confirmatory_9c"]["n_conditions"] == 9
    assert s17["ibm_untouched_confirmatory_9c"]["cluster_ci_positive_count_unlabeled"] == 6
    assert s17["ibm_untouched_confirmatory_9c"]["mean_frozen_val_labeled_gain_pp"] > 0.25
    assert s17["rigetti_nested_10c"]["without_resets_mean_unlabeled_pp"] > 1.0
    assert s17["rigetti_nested_10c"]["with_resets_mean_unlabeled_pp"] == 0.0
    assert abs(s17["google_nested"]["mean_frozen_unlabeled_gain_pp"]) < 0.01

    # Experiment 18: Rigetti Ankaa-2 unpaired-between-arms reset interaction & soft-IQ control
    r18 = json.loads((RESULTS / "rigetti_reset_intervention.json").read_text())
    p18 = r18["hard_interaction_50k"]["pooled"]
    assert 0.95 <= p18["delta_reset_pp"] <= 1.10
    assert p18["delta_reset_ci95_pp"][0] > 0.80
    assert r18["hard_interaction_50k"]["duration_trend_slope_pp_per_round"]["delta_reset_slope_pp_per_r"] > 0.02
    assert r18["soft_controlled_interaction"]["pooled"]["no_reset_mean_gain_pp"] < 0.0

    # Experiment 19: Within-vendor, LOPO/LOCFO transfer, dynamic phase & capacity-matched HMMs
    r19 = json.loads((RESULTS / "conditional_hardware_prediction.json").read_text())
    cp = r19["conditional_prediction"]
    assert cp["vendor_demeaned_pooled"]["lag2_autocorr"]["spearman_rho_best_ext"] < 0.45
    assert cp["lopo_device_best_ext"]["models"]["univariate_predictive_logloss_gain"]["oof_auroc_gt_0p1pp"] > 0.98
    assert cp["locfo_family_best_ext"]["models"]["univariate_predictive_logloss_gain"]["oof_auroc_gt_0p1pp"] > 0.98
    hmm_wins = sum(1 for row in r19["capacity_matched_hmm_comparison"] if not row["renewal_beats_best_hmm"])
    assert hmm_wins == 4


def test_noisy_and_correlated_theory_results() -> None:
    """SI Sections A.5.1–A.5.3: Theorems S2-S4, Corollary S3, Proposition S2 (Fig. S3)."""
    d = json.loads((RESULTS / "noisy_and_correlated_theory.json").read_text())
    meta = d["metadata"]
    assert meta["fwht_vs_bruteforce_max_err"] < 1e-14
    assert meta["k_round_indistinguishability_max_err"] < 1e-15

    # Part A: proportional q = c * p plateaus
    pa = d["part_a_proportional_noisy_readout"]
    r_rep3_c1 = next(r for r in pa["rep3_K2"]["by_c"]["1"] if abs(r["p"] - 1e-4) < 1e-12)
    r_surf9_c5 = next(r for r in pa["surf9_K2"]["by_c"]["5"] if abs(r["p"] - 1e-4) < 1e-12)
    r_steane_c1 = next(r for r in pa["steane_K2"]["by_c"]["1"] if abs(r["p"] - 1e-4) < 1e-12)
    assert abs(r_rep3_c1["minimax_rel_excess_pct"] - 14.08) < 0.02
    assert abs(r_surf9_c5["minimax_rel_excess_pct"] - 10.46) < 0.02
    assert abs(r_steane_c1["minimax_rel_excess_pct"] - 16.46) < 0.02

    # Part B: kappa_c = 1.0 collapse, fixed-q disappearance, and terminal data readout survival
    pb = d["part_b_joint_scaling_and_disappearance"]
    k_sub = next(r for r in pb["kappa_sweeps"]["rep3_K2"]["rows"] if abs(r["kappa"] - 0.5) < 1e-12)
    k_crit = next(r for r in pb["kappa_sweeps"]["rep3_K2"]["rows"] if abs(r["kappa"] - 1.0) < 1e-12)
    assert abs(k_sub["minimax_rel_excess_pct"] - 6.07) < 0.02
    assert k_crit["minimax_rel_excess_pct"] == 0.0 and k_crit["n_reversing_records"] == 0
    for tag in ("rep3_K2_q005", "steane_K2_q025", "rep5_K2_q025", "surf9_K2_q025"):
        row_1e3 = next(r for r in pb["fixed_q_collapse"][tag]["rows"] if abs(r["p"] - 1e-3) < 1e-12)
        assert row_1e3["minimax_rel_excess_pct"] == 0.0 and row_1e3["n_reversing_records"] == 0
    tr_rep3 = next(r for r in pb["terminal_data_readout"]["rep3_K2"]["rows"] if abs(r["c_data"] - 3.0) < 1e-12)
    assert abs(tr_rep3["minimax_rel_excess_pct"] - 11.86) < 0.02

    # Part C: spatially correlated & combined noise + d_eff dichotomy & order-Theta(p) counterexample
    pc = d["part_c_spatially_correlated_and_combined"]
    assert pc["effective_distances"]["surf9_col_perpendicular"] == 3
    assert pc["effective_distances"]["surf9_row_parallel"] == 2
    r_comb_perp = next(r for r in pc["regimes"]["surf9_combined_q1p_linperp1"]["rows"] if abs(r["p"] - 1e-4) < 1e-12)
    r_lin_par = next(r for r in pc["regimes"]["surf9_lin_par_c2_1"]["rows"] if abs(r["p"] - 1e-4) < 1e-12)
    r_lin_par_05 = next(r for r in pc["regimes"]["surf9_lin_par_c2_050"]["rows"] if abs(r["p"] - 1e-4) < 1e-12)
    r_comb_par_05 = next(r for r in pc["regimes"]["surf9_combined_q1p_linpar050"]["rows"] if abs(r["p"] - 1e-4) < 1e-12)
    r_rep3_05 = next(r for r in pc["regimes"]["rep3_lin_single_c2_050"]["rows"] if abs(r["p"] - 1e-4) < 1e-12)
    assert abs(r_comb_perp["minimax_rel_excess_pct"] - 11.41) < 0.02
    assert r_lin_par["minimax_rel_excess_pct"] < 0.01
    assert abs(r_lin_par_05["minimax_rel_excess_pct"] - 28.52) < 0.02
    assert abs(r_comb_par_05["minimax_rel_excess_pct"] - 28.49) < 0.02
    assert abs(r_rep3_05["minimax_rel_excess_pct"] - 28.55) < 0.02
    r_rep5_c50 = next(r for r in pc["rep5_quad_c2_sweep"]["rows"] if abs(r["c2"] - 50.0) < 1e-12)
    assert 19.0 < r_rep5_c50["minimax_rel_excess_pct"] < 20.5

    # Part D: 7 canonical CSS codes, Toric [[18,2,3]] has mu_min = 2
    pd_inv = d["part_d_css_noisy_witness_invariants"]
    assert len(pd_inv) == 7
    toric = next(item for item in pd_inv if "Toric" in item["name"])
    assert toric["mu_min"] == 2 and abs(toric["by_horizon"]["2"]["kappa_c"] - 1.0 / 3.0) < 1e-9
