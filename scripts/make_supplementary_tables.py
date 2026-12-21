#!/usr/bin/env python3
"""Generate all fifteen supplementary manuscript tables directly from
``results/*.json``.

Outputs Markdown tables (and optional LaTeX ``.tex`` tables with ``--latex``)
matching Tables S1–S15 of the revised manuscript:
  - Table S1:  Multi-logical CSS & qLDPC code verification (Theorem 2; 72 multi-logical / 199 sectors)
  - Table S2:  Noisy-readout calibration sample-complexity ladder (Propositions S2–S3)
  - Table S3:  Exact Bayesian vs. FastExchange logical-coset decoding on [[9, 1, 3]]
  - Table S4:  Logical error across temporal model orders, regimes, and distances (40,960 paired circuits)
  - Table S5:  Effective crossover sensitivity across FSS models & distance cutoffs
  - Table S6:  Adaptive repetition-code calibration & conventional stopping baselines
  - Table S7:  Adaptive surface-code calibration (Stage A exact d = 3 & Stage B d = 5..11)
  - Table S8:  Sequential KL calibration cost lower bounds (Theorem S7, alpha = beta = 0.05)
  - Table S9:  Uncertainty-aware cross-decoding risk-matrix certification (Theorem S8, d = 5, 7)
  - Table S10: Misspecification stress tests & reference fallback across V0–V3 (Proposition S4)
  - Table S11: Nested 40/20/40 cross-hardware evaluation & nine untouched IBM Heron benchmarks
  - Table S12: Circuit-native (86.7% share) & matched 20k soft-readout controls on Rigetti Ankaa-2
  - Table S13: Paired advantage of unlabeled decision-sensitive edge selection on IBM (10% & 20% budget)
  - Table S14: Summary of matched Google logical decoding contrasts (72Q rep, 2024/2026 Willow, 2x2 factorial)
  - Table S15: Deployment rules under two indistinguishable calibration laws
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_RESULTS_DIR = ROOT / "results"


def _md_table(headers: list[str], rows: list[list[str]]) -> str:
    lines = ["| " + " | ".join(headers) + " |", "| " + " | ".join(["---"] * len(headers)) + " |"]
    for row in rows:
        lines.append("| " + " | ".join(row) + " |")
    return "\n".join(lines)


def _tex_table(caption: str, label: str, headers: list[str], rows: list[list[str]]) -> str:
    spec = "l" + "c" * (len(headers) - 1)
    lines = [
        r"\begin{table}[!tbp]",
        r"\centering",
        f"\\caption{{{caption}}}",
        f"\\label{{{label}}}",
        f"\\begin{{tabular}}{{{spec}}}",
        r"\toprule",
        " & ".join(headers) + r" \\",
        r"\midrule",
    ]
    for row in rows:
        lines.append(" & ".join(row) + r" \\")
    lines.extend([r"\bottomrule", r"\end{tabular}", r"\end{table}"])
    return "\n".join(lines)


def build_all_tables(results_dir: Path) -> dict[str, tuple[str, str, list[str], list[list[str]]]]:
    """Return mapping ``table_id -> (caption, latex_label, headers, rows)`` for Tables S1–S15 when available."""
    tables: dict[str, tuple[str, str, list[str], list[list[str]]]] = {}

    # Table S1: Multi-logical CSS & qLDPC verification (Theorem 2)
    ml = json.loads((results_dir / "multilogical_css_qldpc.json").read_text())
    rows_s1 = []
    for c in ml["standard_codes"]:
        ex = c.get("exact_all_interior")
        dv_str = (
            f"{ex['diff_exact_K2_p1e4']:+.2e}, {ex['diff_exact_K3_p1e4']:+.2e}"
            if ex
            else "--"
        )
        wo_str = f"{ex['max_other_class_ratio_K2_p1e4']:.2e}" if ex else "--"
        rows_s1.append([
            c["name"],
            f"{c['rate']:.3f}",
            f"({c['max_hx_weight']}, {c['max_hz_weight']})",
            f"{c['N0']}/{c['N_lbar']}",
            f"{c['v_star']:.4f}",
            dv_str,
            wo_str,
        ])
    tables["S1"] = (
        "Multi-logical CSS and quantum LDPC verification of Theorem 2 (72 multi-logical codes; 199 CSS sectors combined).",
        "tab:supp_multilogical_css",
        ["Code family & parameters", "Rate", "Wt (X, Z)", "N_0/N_L", "v_*", "dv (K=2,3)", "Max W_other/W_0"],
        rows_s1,
    )

    # Table S2: Calibration sample sizes under distinct statistical criteria (Propositions S2-S3)
    gen = json.loads((results_dir / "general_theory_and_calibration.json").read_text())["part_d_calibration_complexity"]
    n_hoeff = gen["hoeffding_outer_box_N"]
    la, lb = gen["laws"]["law_a"], gen["laws"]["law_b"]
    rows_s2 = [
        ["Hoeffding outer box", "Distribution-free (Thm. S5)", f"{n_hoeff:,}", f"{n_hoeff:,}", f"{n_hoeff:,}", f"{n_hoeff:,}"],
        ["5-moment plug-in", "CLT (Prop. S3)", f"{la['moment_5_n_5pct_clt']:,}", f"{la['moment_5_n_95cert_clt']:,}", f"{lb['moment_5_n_5pct_clt']:,}", f"{lb['moment_5_n_95cert_clt']:,}"],
        ["64-bin MLE (2 noisy rds)", "Local Fisher CRLB", f"{la['full_mle_5param_n_5pct_crlb']:,}", f"{la['full_mle_5param_n_95cert_crlb']:,}", f"{lb['full_mle_5param_n_5pct_crlb']:,}", f"{lb['full_mle_5param_n_95cert_crlb']:,}"],
        ["64-bin MLE (all 3 noisy)", "Local Fisher CRLB", f"{gen['all3_noisy_crlb']['law_a']['n_5pct_crlb']:,}", "--", f"{gen['all3_noisy_crlb']['law_b']['n_5pct_crlb']:,}", "--"],
    ]
    tables["S2"] = (
        "Calibration sample sizes under distinct statistical criteria (q_L=0.05, q_R=0.10).",
        "tab:supp_calibration_ladder",
        ["Estimator", "Criterion", "A (5% err.)", "A (95% cert.)", "B (5% err.)", "B (95% cert.)"],
        rows_s2,
    )

    # Table S3: Exact Bayesian vs. FastExchange on [[9,1,3]]
    ex = json.loads((results_dir / "exact_bayes_d3_validation.json").read_text())["part_a_exact_bayes_d3"]
    rows_s3 = []
    for cname, entry in ex["paired_16384_shots"].items():
        arms, dec = entry["arms"], entry["decomposition"]
        m1_b, fu_b = arms["markov_1"]["exact_bayes_pop_pct"], arms["full"]["exact_bayes_pop_pct"]
        m1_f, fu_f = arms["markov_1"]["fast_exchange_pct"], arms["full"]["fast_exchange_pct"]
        rows_s3.append([
            cname,
            f"{m1_b:.2f} / {fu_b:.2f}",
            f"{dec['intrinsic_trunc_m1_over_full_exact']:.2f}x",
            f"{m1_f:.2f} / {fu_f:.2f}",
            f"{dec['intrinsic_trunc_m1_minus_full_exact_pp']:+.2f}",
            f"{dec['fe_trunc_m1_minus_full_samp']['delta_pp']:+.2f}",
            f"{dec['fe_minus_bayes_full_pop_table_s5_pp']:+.2f}",
            f"{dec['paired_inference_gap_full_pp']:+.2f}",
            f"{dec['fe_share_intrinsic_pct']:.2f}%" if dec["fe_share_intrinsic_pct"] is not None else "--",
        ])
    tables["S3"] = (
        "Exact Bayesian and approximate logical-coset decoding on the distance-three rotated surface code (16,384 paired shots).",
        "tab:supp_exact_bayes",
        ["Condition", "Bayes M1/Full", "Ratio", "FE M1/Full", "dBayes", "dFE", "FE-Bayes(pop)", "FE-Bayes(paired)", "FE share"],
        rows_s3,
    )

    # Table S4: Controlled memory-length hierarchy across distances (40,960 paired circuits)
    mh = json.loads((results_dir / "memory_hierarchy_summary.json").read_text())["regimes"]
    rows_s4 = []
    for rkey, reg in mh.items():
        for d in reg["spec"]["distances"]:
            er = reg["distances"][str(d)]["error_rate_pct"]
            m1 = er["markov_1"]["mean_pp"]
            rf = er["renewal_fit"]["mean_pp"]
            sp = f"{er['spatial_only']['mean_pp']:.2f}%" if "spatial_only" in er else "--"
            m3 = f"{er['markov_3']['mean_pp']:.2f}%" if "markov_3" in er else "--"
            rows_s4.append([
                f"{rkey} (d={d})",
                f"{er['independent']['mean_pp']:.2f}%",
                sp,
                f"{m1:.2f}%",
                f"{er['markov_2']['mean_pp']:.2f}%",
                m3,
                f"{rf:.2f}%",
                f"{er['hmm_fit']['mean_pp']:.2f}%",
                f"{er['oracle']['mean_pp']:.2f}%",
                f"{m1 / max(rf, 1e-9):.2f}x",
            ])
    tables["S4"] = (
        "Logical error across temporal model orders, recurrence regimes, and code distances (40,960 paired circuits).",
        "tab:supp_memory_hierarchy",
        ["Regime (d)", "Ind.", "Spat.", "M1", "M2", "M3", "Ren.", "HMM", "Mod. or.", "M1/Ren."],
        rows_s4,
    )

    # Table S5: FSS crossover sensitivity
    fss = json.loads((results_dir / "threshold_fss_validation.json").read_text())["regimes"]
    rows_s5 = []
    for reg, rlbl in (("indep_z", "Indep. Z"), ("shared_x", "Coupled X")):
        rv = fss[reg]
        for model, mlbl in (("logistic_quad", "Log.-quad"), ("poly_quad", "Poly.-quad")):
            for tag, tlbl in (("d5_15", "5-15"), ("d7_15", "7-15"), ("d9_15", "9-15")):
                m1 = rv["fss"]["markov_1"][tag][model]
                fu = rv["fss"]["full_renewal"][tag][model]
                rat_pt = fu["p_c"] / m1["p_c"]
                rat_str = (
                    f"{rat_pt:.2f} [{rv['fss']['ratio'][tag]['ci95'][0]:.2f}, {rv['fss']['ratio'][tag]['ci95'][1]:.2f}]"
                    if model == "logistic_quad"
                    else f"{rat_pt:.2f}"
                )
                rows_s5.append([
                    rlbl,
                    f"{mlbl} ({tlbl})",
                    f"{100*m1['p_c']:.2f}% [{100*m1['p_c_ci95'][0]:.2f}, {100*m1['p_c_ci95'][1]:.2f}]",
                    f"{m1['chi2_per_dof']:.2f}",
                    f"{100*fu['p_c']:.2f}% [{100*fu['p_c_ci95'][0]:.2f}, {100*fu['p_c_ci95'][1]:.2f}]",
                    f"{fu['chi2_per_dof']:.2f}",
                    rat_str,
                ])
        for tag, tlbl in (("d5_15", "5-15"), ("d7_15", "7-15"), ("d9_15", "9-15")):
            m1 = rv["lambda_crossings"]["markov_1"][tag]["unweighted"]
            fu = rv["lambda_crossings"]["full_renewal"][tag]["unweighted"]
            lr = rv["lambda_ratios"][tag]
            rows_s5.append([
                rlbl,
                f"Lambda=1 ({tlbl})",
                f"{100*m1['p_th']:.2f}% [{100*m1['ci95_lo']:.2f}, {100*m1['ci95_hi']:.2f}]",
                "--",
                f"{100*fu['p_th']:.2f}% [{100*fu['ci95_lo']:.2f}, {100*fu['ci95_hi']:.2f}]",
                "--",
                f"{lr['unweighted_pt']:.2f} [{lr['unweighted_ci95'][0]:.2f}, {lr['unweighted_ci95'][1]:.2f}]",
            ])
    tables["S5"] = (
        "Sensitivity of the effective decoding crossover to finite-size fitting.",
        "tab:supp_fss",
        ["Regime", "Model (d range)", "M1 (%)", "chi2/dof", "Full (%)", "chi2/dof", "Ratio (95% CI)"],
        rows_s5,
    )

    # Table S6: Adaptive repetition-code calibration & conventional stopping baselines
    rep = json.loads((results_dir / "adaptive_repetition.json").read_text())
    rac = json.loads((results_dir / "robust_adaptive_calibration.json").read_text())
    pr_rep = rep["primary_multilag_p003"]
    pd_rac = rac["part_d_conventional_stopping_baselines"]
    rows_s6 = []
    for rkey, rlbl in [
        ("memoryless", "Memoryless"),
        ("lag2_v75", "Lag 2 (v=0.75)"),
        ("lag3_v75", "Lag 3 (v=0.75)"),
        ("lag4_v75", "Lag 4 (v=0.75)"),
        ("lag5_v75", "Lag 5 (v=0.75)"),
    ]:
        ps = pr_rep[rkey]["policies"]
        cb = pd_rac[rkey]
        rows_s6.append([
            rlbl,
            f"{int(round(ps['decision_oriented']['median_cost'])):,}",
            f"{int(round(ps['info_gain']['median_cost'])):,}",
            f"{int(round(ps['fixed_full']['median_cost'])):,}",
            f"{int(round(ps['fixed_short']['median_cost'])):,}",
            f"{int(round(ps['info_gain_param_stop']['median_cost'])):,}",
            f"{int(round(cb['info_gain_tv_001']['median_cost'])):,}",
            f"{int(round(cb['info_gain_param_tol_15']['median_cost'])):,}",
            f"{ps['decision_oriented']['mean_rel_excess_pct']:.2f}%",
            f"{ps['decision_oriented']['mean_final_entropy']:.2f}",
        ])
    tables["S6"] = (
        "Exact three-qubit repetition-code adaptive calibration (T_deploy=6, p=0.03, alpha=0.05, eps=10%, 300 runs).",
        "tab:supp_adaptive_rep",
        ["True law", "DO", "IG", "FF", "Short", "IG_stat", "IG(TV<=0.01)", "IG(param<=0.15)", "DO excess", "DO H (nats)"],
        rows_s6,
    )

    # Table S7: Adaptive surface-code calibration
    asc = json.loads((results_dir / "adaptive_surface_code.json").read_text())
    rows_s7 = []
    d3p = asc["stage_a_exact_d3"]["p10_q02"]["targets"]["lag2_v75_coupled"]["policies"]
    rows_s7.append([
        "d=3 exact FWHT (Stage A)",
        "Lag-2 coupled (p=1%, q=0.2%)",
        f"{int(round(d3p['decision_oriented']['median_cost'])):,}",
        f"{int(round(d3p['fixed_full']['median_cost'])):,}",
        f"{int(round(d3p['info_gain_param_stop']['median_cost'])):,}",
        f"{int(round(d3p['fixed_short']['median_cost'])):,}",
        f"{d3p['decision_oriented']['mean_rel_excess_pct']:.2f}% rel.",
    ])
    for d in ["5", "7", "9", "11"]:
        tg = asc["stage_b_scalable"][d]["targets"]["lag2_indep"]["policies"]
        rows_s7.append([
            f"d={d} FastExchange (Stage B)",
            "Lag-2 independent",
            f"{int(round(tg['decision_oriented']['median_cost'])):,}",
            f"{int(round(tg['fixed_full']['median_cost'])):,}",
            f"{int(round(tg['info_gain_param_stop']['median_cost'])):,}",
            f"{int(round(tg['fixed_short']['median_cost'])):,}",
            f"{tg['decision_oriented']['mean_deployed_risk_pct']:.2f}% vs {tg['fixed_short']['mean_deployed_risk_pct']:.2f}%",
        ])
    tables["S7"] = (
        "Adaptive calibration in exact d=3 FWHT (Stage A, T=4) and plug-in d=5..11 FastExchange (Stage B, T=d).",
        "tab:supp_adaptive_surface",
        ["Code / stage", "True regime", "DO", "FF", "IG_stat", "Short", "DO vs Short risk"],
        rows_s7,
    )

    # Table S8: Sequential KL calibration cost lower bounds (Theorem S7, alpha=beta=0.05)
    rmb = json.loads((results_dir / "risk_matrix_and_info_bounds.json").read_text())
    pb = rmb["part_b_information_lower_bounds"]
    rows_s8 = []
    for mode, mlbl in (("ideal", "Witness Ideal"), ("noisy_005_010", "Witness Noisy")):
        for law in ("Law_A", "Law_B"):
            e = pb["witness_laws_AB"][mode][law]
            rows_s8.append([
                mlbl,
                law.replace("_", " "),
                f"{e['lower_bound_rounds']:.2f}",
                f"{e['observed_do_mean_rounds']:.2f}",
                f"{e['ratio_mean_to_lb']:.2f}x",
            ])
    for pv in ("0.005", "0.010", "0.030", "0.050"):
        for lg in ("lag3_v75", "lag5_v75"):
            e = pb["multilag_T6_hardest_rival"][pv][lg]
            rows_s8.append([
                f"Multi-lag p={pv}",
                lg,
                f"{e['exact_kl_lower_bound_rounds']:.2f}",
                f"{e['observed_do_mean_rounds']:.2f}",
                f"{e['ratio_do_mean_to_lb']:.2f}x",
            ])
    tables["S8"] = (
        "Sequential information bounds at matched logical-risk tolerances (Theorem S7, alpha=beta=0.05).",
        "tab:supp_kl_bounds",
        ["Setting", "True law / disjoint rival", "Lower bound (rds)", "Policy mean (rds)", "Mean / LB"],
        rows_s8,
    )

    # Table S9: Uncertainty-aware library certification (Theorem S8)
    pa_rmb = rmb["part_a_risk_matrix_certification_audit"]
    rows_s9 = []
    for dk, nks in (("d5", ("2048", "8192", "32768")), ("d7", ("2048", "8192"))):
        for tk in ("nominal_shared", "lag2_indep", "lag2_shared", "lag3_shared"):
            p2k = pa_rmb[dk]["ladder"]["2048"]["adaptive_episodes"][tk]
            p8k = pa_rmb[dk]["ladder"]["8192"]["adaptive_episodes"][tk]
            p32k_str = (
                f"{100*pa_rmb[dk]['ladder']['32768']['adaptive_episodes'][tk]['paired_rel10']['certified_rate']:.1f}%"
                if "32768" in nks
                else "--"
            )
            rows_s9.append([
                dk,
                tk,
                f"{100*p2k['plugin_rel10']['certified_rate']:.1f}%",
                f"{100*p2k['marginal_rel10']['certified_rate']:.1f}%",
                f"{100*p2k['paired_rel10']['certified_rate']:.1f}%",
                f"{100*p8k['paired_rel10']['certified_rate']:.1f}%",
                p32k_str,
                f"{int(round(p8k['paired_rel10']['median_cost'])):,}",
            ])
    tables["S9"] = (
        "Uncertainty-aware library certification (Theorem S8; 10% relative criterion, 40 calibration repetitions).",
        "tab:supp_risk_matrix",
        ["Distance", "Regime", "Plug-in (2k)", "Marginal (2k)", "Paired (2k)", "Paired (8k)", "Paired (32k)", "Rounds (8k)"],
        rows_s9,
    )

    # Table S10: Misspecification stress tests & reference fallback (Proposition S4)
    pab = rac["part_a_b_synthetic_robustness"]
    rows_s10 = []
    for rk, rv in pab.items():
        v3 = rv["v3_heterogeneous_plus_ref_guard"]
        rows_s10.append([
            rk,
            f"{100*rv['v0_renewal_unguarded']['spurious_cert_rate']:.1f}%",
            f"{100*rv['v1_renewal_lowdim_guard']['spurious_cert_rate']:.1f}%",
            f"{100*rv['v2_heterogeneous_lowdim_guard']['spurious_cert_rate']:.1f}%",
            f"{100*v3['spurious_cert_rate']:.1f}%",
            f"{100*v3['fallback_to_ref_rate']:.1f}%",
            f"{-v3['mean_deterioration_vs_ref_pp']:+.3f} pp",
            f"{v3['mean_rel_excess_pct']:.1f}%",
        ])
    tables["S10"] = (
        "Misspecification stress tests and reference fallback across V0-V3 (Proposition S4, 200 repetitions per generator).",
        "tab:supp_robust_and_bounds",
        ["True generator", "V0 spur.", "V1 spur.", "V2 spur.", "V3 spur.", "V3 fallback", "V3 gain vs ref", "V3 rel. excess"],
        rows_s10,
    )

    # Table S11: Nested 40/20/40 cross-hardware evaluation & nine untouched IBM benchmarks
    nested = json.loads((results_dir / "nested_cross_hardware.json").read_text())
    rows_s11 = []
    for c in nested["ibm_conditions"]:
        if c["split_role"] != "nested_retrospective":
            ci_k = "block_ci95_pp" if c["device"] == "ibm_fez" else "cluster_ci95_pp"
            u = c["frozen_unlabeled_vs_order1"]
            v = c["frozen_val_labeled_vs_order1"]
            rows_s11.append([
                c["condition_id"],
                f"{c['n_final_test_shots']:,}",
                f"{u['gain_pp']:+.3f} [{u[ci_k][0]:+.3f}, {u[ci_k][1]:+.3f}]",
                f"{v['gain_pp']:+.3f} [{v[ci_k][0]:+.3f}, {v[ci_k][1]:+.3f}]",
                f"{c['retrospective_oracle_gain_pp']:+.3f}",
            ])
    tables["S11"] = (
        "Nested 40/20/40 cross-hardware evaluation and previously untouched IBM Heron benchmarks.",
        "tab:supp_xhw_nested",
        ["Suite / config", "Held-out shots", "Frozen unlab. (95% CI)", "Frozen val-lab. (95% CI)", "Best fixed (pp)"],
        rows_s11,
    )

    # Table S12: Circuit-native and soft-readout controls in Rigetti stability circuits
    rig = json.loads((results_dir / "rigetti_reset_intervention.json").read_text())
    cmap_rig = {(c["use_resets"], c["rounds"]): c for c in rig["circuits"]}
    rows_s12 = []
    for r in (8, 12, 16, 20, 24):
        c_nr = cmap_rig[(False, r)]
        c_rs = cmap_rig[(True, r)]
        h_full = c_nr["hard_contrasts_full50k"]["order1_vs_order2"]["delta_pp"]
        h_nat = c_nr["hard_contrasts_full50k"]["order1_vs_circuit_native"]["delta_pp"]
        sh = 100.0 * h_nat / h_full
        rows_s12.append([
            str(r),
            f"{h_full:.3f}",
            f"{h_nat:.3f}",
            f"{sh:.1f}",
            f"{c_nr['soft_readout_control']['hard_lag1_vs_lag2']['delta_pp']:+.3f}",
            f"{c_nr['soft_readout_control']['lag2_beyond_soft_s1_vs_s2']['delta_pp']:+.3f}",
            f"{c_rs['soft_readout_control']['hard_lag1_vs_lag2']['delta_pp']:+.3f}",
            f"{c_rs['soft_readout_control']['lag2_beyond_soft_s1_vs_s2']['delta_pp']:+.3f}",
        ])
    m_full = sum(cmap_rig[(False, r)]["hard_contrasts_full50k"]["order1_vs_order2"]["delta_pp"] for r in (8, 12, 16, 20, 24)) / 5.0
    m_nat = sum(cmap_rig[(False, r)]["hard_contrasts_full50k"]["order1_vs_circuit_native"]["delta_pp"] for r in (8, 12, 16, 20, 24)) / 5.0
    rows_s12.append([
        "Matched mean",
        f"{m_full:.3f}",
        f"{m_nat:.3f}",
        f"{100.0 * m_nat / m_full:.1f}",
        f"{sum(cmap_rig[(False, r)]['soft_readout_control']['hard_lag1_vs_lag2']['delta_pp'] for r in (8, 12, 16, 20, 24)) / 5.0:+.3f}",
        f"{sum(cmap_rig[(False, r)]['soft_readout_control']['lag2_beyond_soft_s1_vs_s2']['delta_pp'] for r in (8, 12, 16, 20, 24)) / 5.0:+.3f}",
        f"{sum(cmap_rig[(True, r)]['soft_readout_control']['hard_lag1_vs_lag2']['delta_pp'] for r in (8, 12, 16, 20, 24)) / 5.0:+.3f}",
        f"{sum(cmap_rig[(True, r)]['soft_readout_control']['lag2_beyond_soft_s1_vs_s2']['delta_pp'] for r in (8, 12, 16, 20, 24)) / 5.0:+.3f}",
    ])
    tables["S12"] = (
        "Circuit-native and soft-readout controls in Rigetti Ankaa-2 stability circuits (pp).",
        "tab:supp_rigetti_mechanisms",
        ["Rounds", "Hard full", "Native", "Share (%)", "Hard no reset", "Soft no reset", "Hard reset", "Soft reset"],
        rows_s12,
    )

    # Table S13: Paired advantage of unlabeled decision-sensitive edge selection on IBM (10% & 20% budget)
    gs = json.loads((results_dir / "hardware_geometry_selection.json").read_text())
    ibm_gs = {c["condition_id"]: c for c in gs["ibm_conditions"]}
    rows_s13 = []
    ibm_specs = [
        ("ibm_pittsburgh_d7_r7", "Pittsburgh d=7"),
        ("ibm_pittsburgh_d9_r9", "Pittsburgh d=9"),
        ("ibm_kingston_d7_r7", "Kingston d=7"),
        ("ibm_kingston_d9_r9", "Kingston d=9"),
        ("ibm_fez_d7_r7", "Fez d=7"),
    ]
    for cid, lbl in ibm_specs:
        b10 = ibm_gs[cid]["budget_sweep"]["10pct"]
        b20 = ibm_gs[cid]["budget_sweep"]["20pct"]
        d10, d20 = b10["unlab_loo_vs_corr"], b20["unlab_loo_vs_corr"]
        rows_s13.append([
            lbl,
            f"{b10['unlab_loo_decision']['gain_pp']:.3f}",
            f"{b10['strongest_corr']['gain_pp']:.3f}",
            f"{d10['advantage_pp']:.3f} [{d10['ci95_pp'][0]:.3f}, {d10['ci95_pp'][1]:.3f}]",
            f"{b20['unlab_loo_decision']['gain_pp']:.3f}",
            f"{b20['strongest_corr']['gain_pp']:.3f}",
            f"{d20['advantage_pp']:.3f} [{d20['ci95_pp'][0]:.3f}, {d20['ci95_pp'][1]:.3f}]",
        ])
    agg = gs["part_b_aggregate_budget_curves"]["ibm_5_swept_configs"]
    rows_s13.append([
        "Configuration mean",
        f"{agg['10pct']['unlab_loo_decision']['mean_gain_pp']:.3f}",
        f"{agg['10pct']['strongest_corr']['mean_gain_pp']:.3f}",
        f"{agg['10pct']['mean_unlab_loo_adv_over_corr_pp']:.3f}",
        f"{agg['20pct']['unlab_loo_decision']['mean_gain_pp']:.3f}",
        f"{agg['20pct']['strongest_corr']['mean_gain_pp']:.3f}",
        f"{agg['20pct']['mean_unlab_loo_adv_over_corr_pp']:.3f}",
    ])
    tables["S13"] = (
        "Paired advantage of unlabeled decision-sensitive edge selection on IBM (10% and 20% budget; snapshot-cluster 95% CIs).",
        "tab:supp_hw_readout_geometry",
        ["Configuration", "10% LOO", "10% Prob.", "10% Diff [95% CI]", "20% LOO", "20% Prob.", "20% Diff [95% CI]"],
        rows_s13,
    )

    # Table S14: Summary of matched Google logical decoding contrasts
    p3 = json.loads((results_dir / "validation_css_burst_bootstrap.json").read_text())["part3_hardware_bootstrap_factorial"]
    b24, b26, fac = p3["boot_2024"], p3["boot_2026"], p3["factorial_2x2"]["pooled_contrasts_b512"]
    google_entries = [
        ("2024 Willow, 12m (300k)", "Spitz lag 2-3 edges", b24["all_12_300k"]["lag23_corr_b500"]),
        ("2024 Willow, d=7 (100k)", "Spitz lag 2-3 edges", b24["d7_4_100k"]["lag23_corr_b500"]),
        ("2024 Willow, 12m (300k)", "Causal TLS (shrunk)", b24["all_12_300k"]["tls_shrunk_corr_b500"]),
        ("2024 Willow, Z (150k)", "Causal TLS (shrunk)", b24["Z_basis_150k"]["tls_shrunk_corr_b500"]),
        ("2024 Willow, d=7 (100k)", "Causal TLS (unshrunk)", b24["d7_4_100k"]["tls_unshrunk_corr_b500"]),
        ("2026 RL, SI1000 (200k)", "Causal TLS (shrunk)", b26["all_4_200k"]["si1000_tls_shrunk_b500"]),
        ("2026 RL, SI1000 (200k)", "Causal TLS (unshrunk)", b26["all_4_200k"]["si1000_tls_unshrunk_b500"]),
        ("2026 RL, Freq. (200k)", "Causal TLS (shrunk)", b26["all_4_200k"]["freq_cal_tls_shrunk_b500"]),
        ("2024 4m, 2x2 (32,768)", "A-B: TLS in PyMatching", fac["A_minus_B_tls_in_pm"]),
        ("2024 4m, 2x2 (32,768)", "A-C: Static BP (BM)", fac["A_minus_C_hyperedge_bp"]),
        ("2024 4m, 2x2 (32,768)", "C-D: TLS in BP", fac["C_minus_D_tls_in_bm"]),
        ("2024 4m, 2x2 (32,768)", "A-D: BP + TLS combined", fac["A_minus_D_combined"]),
    ]
    rows_s14 = []
    for ds_lbl, arm_lbl, st in google_entries:
        rows_s14.append([
            ds_lbl,
            arm_lbl,
            f"{st['delta_pp']:+.3f}",
            f"[{st['boot_ci95_pp'][0]:+.3f}, {st['boot_ci95_pp'][1]:+.3f}]",
            f"{st['boot_p_two']:.4f}",
            f"{st['mcnemar_z']:+.2f}",
        ])
    tables["S14"] = (
        "Summary of matched Google logical decoding contrasts (500- and 512-shot contiguous block bootstraps).",
        "tab:supp_hardware_summary",
        ["Dataset (held-out shots)", "Contrast / arm", "Delta (pp)", "Block 95% CI", "p_boot", "z_McN"],
        rows_s14,
    )

    # Older archives predate experiment 25 and still support tables S1-S14.
    path = results_dir / "distance_readout.json"
    if path.is_file():
        policies = json.loads(path.read_text(encoding="utf-8"))["results"]
        rows = []
        for row in policies:
            code = "R" if row["task"] == "repetition_code:memory" else "Z"
            condition = row["noise"].capitalize()
            if row["noise"] == "readout":
                condition += f" {row['rate']}"
            values = [f"{100*row[h][policy+'_excess']:.2f}" for h in "AB"
                      for policy in ("markov", "select", "mixture")]
            rows.append([code + str(row["d"]), condition, *values])
        tables["S15"] = (
            "Relative excess over each oracle in percent. M is Markov, S selects a law, "
            "Mix averages laws. R is repetition, Z is rotated surface memory. "
            "Circuit rows use background rate 0.002.",
            "tab:distance_policies",
            ["Code", "Condition", "A M", "A S", "A Mix", "B M", "B S", "B Mix"],
            rows,
        )
    return tables


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--results-dir", type=Path, default=DEFAULT_RESULTS_DIR)
    parser.add_argument("--out-dir", type=Path, default=None, help="Directory to write generated Markdown/LaTeX tables")
    parser.add_argument("--latex", action="store_true", help="Also write LaTeX .tex tables when --out-dir is given")
    parser.add_argument("--tables", nargs="*", default=None, help="Subset of table IDs (e.g. S1 S3 S13)")
    args = parser.parse_args()

    tables = build_all_tables(args.results_dir)
    selected = args.tables or list(tables.keys())
    md_sections = []
    for tid in selected:
        caption, label, headers, rows = tables[tid]
        md = f"### Table {tid}: {caption}\n\n{_md_table(headers, rows)}\n"
        md_sections.append(md)
        if args.out_dir:
            args.out_dir.mkdir(parents=True, exist_ok=True)
            (args.out_dir / f"table_{tid}.md").write_text(md, encoding="utf-8")
            if args.latex:
                tex = _tex_table(caption, label, headers, rows) + "\n"
                (args.out_dir / f"table_{tid}.tex").write_text(tex, encoding="utf-8")
    if args.out_dir:
        (args.out_dir / "all_supplementary_tables.md").write_text("\n".join(md_sections), encoding="utf-8")
        print(f"Generated {len(selected)} tables -> {args.out_dir}")
    else:
        print("\n".join(md_sections))


if __name__ == "__main__":
    main()
