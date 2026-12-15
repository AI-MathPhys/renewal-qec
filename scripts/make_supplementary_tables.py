#!/usr/bin/env python3
"""Generate quantitative supplementary manuscript tables directly from
``results/*.json`` and ``renewal_qec.exact``.

Outputs Markdown tables (and optional LaTeX ``.tex`` tables with ``--latex``)
covering the principal numerical tables in the finalized manuscript:
  - Table S2:  Multi-logical CSS & qLDPC code verification (12 canonical + 60 random)
  - Table S3:  Noisy-readout calibration sample-complexity ladder
  - Table S4:  600-trial 64-bin MLE constrained vs. unconstrained boundary & Wald coverage
  - Table S6:  Exact Bayesian vs. FastExchange logical-coset decoding ([[9, 1, 3]])
  - Table S7:  Controlled 7/8-arm memory-length hierarchy (d = 3..11)
  - Table S8:  Effective crossover sensitivity across FSS models & distance cutoffs
  - Table S9:  Expanded 19-condition matched replay contrasts (Bonferroni-3 CIs)
  - Table S12: Adaptive repetition-code calibration & conventional stopping baselines
  - Table S13: Adaptive surface-code calibration (d = 3 exact Bayes & d = 5..11 scalable)
  - Table S14: Sequential KL calibration cost lower bounds (witness & multi-lag)
  - Table S15: Uncertainty-aware cross-decoding risk-matrix audit (d = 5, 7, 11)
  - Table S17: Misspecification rescue across V0-V3 and reference-decoder safety guard
  - Table S18: Capacity-matched HMM vs. renewal and phase-conditioned detector forecasting
  - Table S20: Nested cross-hardware evaluation and untouched IBM Heron confirmation
  - Table S21: Rigetti reset intervention and soft-readout controls
  - Table S23: Experimental Willow hardware subgroup & block-length sensitivity
  - Table S25: Matched 2x2 factorial on 32,768 identical Willow shots
  - Table S28: Conditional cross-hardware prediction (pooled, vendor-demeaned, LOPO, LOCFO)
  - Table S30: Exact MacWilliams FWHT verification of noisy-syndrome & spatially correlated theory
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
    """Return mapping ``table_id -> (caption, latex_label, headers, rows)``."""
    tables: dict[str, tuple[str, str, list[str], list[list[str]]]] = {}

    # Table S2: Multi-logical CSS & qLDPC verification
    ml = json.loads((results_dir / "multilogical_css_qldpc.json").read_text())
    rows_s2 = []
    for c in ml["standard_codes"]:
        rows_s2.append([
            c["name"],
            f"{c['n']}",
            f"{c['k']}",
            f"{c['d_x']}",
            f"{c['rate']:.3f}",
            f"{c['N0']}/{c['N_lbar']}",
            f"{c['v_star']:.4f}",
        ])
    tables["S2"] = (
        "Canonical multi-logical CSS and quantum LDPC code verification (Theorem 2).",
        "tab:supp_multilogical_css",
        ["Code", "n", "k", "d_X", "Rate", "N_0/N_L", "v_*"],
        rows_s2,
    )

    # Table S3: Calibration complexity ladder
    gen = json.loads((results_dir / "general_theory_and_calibration.json").read_text())["part_d_calibration_complexity"]
    n_hoeff = gen["hoeffding_outer_box_N"]
    la, lb = gen["laws"]["law_a"], gen["laws"]["law_b"]
    rows_s3 = [
        ["Hoeffding outer box (dist.-free)", f"{n_hoeff:,}", f"{n_hoeff:,}"],
        ["5-moment plug-in (5% error, CLT)", f"{la['moment_5_n_5pct_clt']:,}", f"{lb['moment_5_n_5pct_clt']:,}"],
        ["5-moment Wald (95% cert., CLT)", f"{la['moment_5_n_95cert_clt']:,}", f"{lb['moment_5_n_95cert_clt']:,}"],
        ["64-bin MLE (5% error, CRLB)", f"{la['full_mle_5param_n_5pct_crlb']:,}", f"{lb['full_mle_5param_n_5pct_crlb']:,}"],
        ["64-bin MLE (95% cert., CRLB)", f"{la['full_mle_5param_n_95cert_crlb']:,}", f"{lb['full_mle_5param_n_95cert_crlb']:,}"],
        ["64-bin MLE all-3-noisy (5% CRLB)", f"{gen['all3_noisy_crlb']['law_a']['n_5pct_crlb']:,}", f"{gen['all3_noisy_crlb']['law_b']['n_5pct_crlb']:,}"],
    ]
    tables["S3"] = (
        "Noisy-readout calibration sample-complexity ladder (q_L=0.05, q_R=0.10).",
        "tab:supp_calibration_ladder",
        ["Calibration procedure", "Law A (shots)", "Law B (shots)"],
        rows_s3,
    )

    # Table S4: 600-trial 64-bin MLE boundary audit
    p4 = json.loads((results_dir / "validation_css_burst_bootstrap.json").read_text())["part4_mle_boundary_audit"]
    rows_s4 = []
    for lname, lbl in (("law_a", "Law A"), ("law_b", "Law B")):
        for r in p4["empirical_600trials"][lname]:
            rows_s4.append([
                f"{lbl} (N={r['N']:,})",
                f"{100*r['err_con']:.2f}% [{100*r['err_con_cp95'][0]:.2f}, {100*r['err_con_cp95'][1]:.2f}]",
                f"{100*r['err_unc']:.2f}% [{100*r['err_unc_cp95'][0]:.2f}, {100*r['err_unc_cp95'][1]:.2f}]",
                f"{100*r['frac_r1_at_boundary']:.1f}%",
                f"{100*r['wald95_cov_con']:.1f}%",
                f"{100*r['wald95_cov_unc']:.1f}%",
            ])
    tables["S4"] = (
        "Finite-sample 64-bin MLE at the r_1=0 renewal boundary (600 trials per row).",
        "tab:supp_mle_boundary",
        ["Law (N)", "Con. err [CP 95%]", "Unc. err [CP 95%]", "r_1=0 (%)", "Cov. con.", "Cov. unc."],
        rows_s4,
    )

    # Table S6: Exact Bayesian vs FastExchange on [[9,1,3]]
    ex = json.loads((results_dir / "exact_bayes_d3_validation.json").read_text())["part_a_exact_bayes_d3"]
    rows_s6 = []
    for cname, entry in ex["paired_16384_shots"].items():
        arms, dec = entry["arms"], entry["decomposition"]
        m1_b, fu_b = arms["markov_1"]["exact_bayes_pop_pct"], arms["full"]["exact_bayes_pop_pct"]
        m1_f, fu_f = arms["markov_1"]["fast_exchange_pct"], arms["full"]["fast_exchange_pct"]
        rows_s6.append([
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
    tables["S6"] = (
        "Exact Bayesian vs. FastExchange logical-coset decoding on [[9,1,3]] (16,384 paired shots).",
        "tab:supp_exact_bayes",
        ["Condition", "Bayes M1/Full", "Ratio", "FE M1/Full", "dBayes", "dFE", "FE-Bayes(pop)", "FE-Bayes(paired)", "FE share"],
        rows_s6,
    )

    # Table S7: Memory hierarchy summary (d=11)
    mh = json.loads((results_dir / "memory_hierarchy_summary.json").read_text())["regimes"]
    rows_s7 = []
    for rkey, reg in mh.items():
        d11 = reg["distances"]["11"]["error_rate_pct"]
        m1 = d11["markov_1"]["mean_pp"]
        rf = d11["renewal_fit"]["mean_pp"]
        hf = d11["hmm_fit"]["mean_pp"]
        ora = d11["oracle"]["mean_pp"]
        rows_s7.append([rkey, f"{m1:.2f}%", f"{rf:.2f}%", f"{hf:.2f}%", f"{ora:.2f}%", f"{m1 / max(rf, 1e-9):.2f}x"])
    tables["S7"] = (
        "Controlled memory-length hierarchy at d=11 (2,048 paired circuits per cell).",
        "tab:supp_memory_hierarchy",
        ["Regime", "Markov-1", "Renewal fit", "HMM fit", "Oracle", "M1/Ren."],
        rows_s7,
    )

    # Table S8: FSS crossover sensitivity
    fss = json.loads((results_dir / "threshold_fss_validation.json").read_text())["regimes"]
    rows_s8 = []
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
                rows_s8.append([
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
            rows_s8.append([
                rlbl,
                f"Lambda=1 ({tlbl})",
                f"{100*m1['p_th']:.2f}% [{100*m1['ci95_lo']:.2f}, {100*m1['ci95_hi']:.2f}]",
                "--",
                f"{100*fu['p_th']:.2f}% [{100*fu['ci95_lo']:.2f}, {100*fu['ci95_hi']:.2f}]",
                "--",
                f"{lr['unweighted_pt']:.2f} [{lr['unweighted_ci95'][0]:.2f}, {lr['unweighted_ci95'][1]:.2f}]",
            ])
    tables["S8"] = (
        "Sensitivity of the effective decoding crossover to finite-size scaling assumptions.",
        "tab:supp_fss",
        ["Regime", "Model (d)", "M1 (%)", "chi2/dof", "Full (%)", "chi2/dof", "Ratio (95% CI)"],
        rows_s8,
    )

    # Table S9: Expanded 19-condition replay Bonferroni-3 contrasts
    exp = json.loads((results_dir / "expanded_replay_summary.json").read_text())["conditions"]
    rows_s9 = []
    for k, v in exp.items():
        ct = v["contrasts"]
        def _fc(name: str) -> str:
            c = ct[name]["ci_bonf3"]
            return f"{c['mean_pp']:+.2f} [{c['lo_pp']:+.2f}, {c['hi_pp']:+.2f}]"
        rows_s9.append([
            k,
            _fc("renewal_off_minus_renewal"),
            _fc("hmm_off_minus_hmm"),
            _fc("hmm_minus_renewal"),
            _fc("archived_hmm_minus_hmm"),
        ])
    tables["S9"] = (
        "Paired logical-error contrasts across all 19 matched conditions (48,640 circuits; Bonferroni-3 95% CIs).",
        "tab:supp_expanded_replay_contrasts",
        ["Condition", "Ren_off - Ren", "HMM_off - HMM", "HMM - Ren", "Arch. - HMM"],
        rows_s9,
    )

    # Table S12: Adaptive repetition-code calibration & conventional stopping baselines
    rep = json.loads((results_dir / "adaptive_repetition.json").read_text())
    rac = json.loads((results_dir / "robust_adaptive_calibration.json").read_text())
    pr_rep = rep["primary_multilag_p003"]
    pd_rac = rac["part_d_conventional_stopping_baselines"]
    rows_s12 = []
    for rkey, rlbl in [
        ("memoryless", "Memoryless"),
        ("lag2_v75", "Lag 2 (v=0.75)"),
        ("lag3_v75", "Lag 3 (v=0.75)"),
        ("lag4_v75", "Lag 4 (v=0.75)"),
        ("lag5_v75", "Lag 5 (v=0.75)"),
    ]:
        ps = pr_rep[rkey]["policies"]
        cb = pd_rac[rkey]
        rows_s12.append([
            rlbl,
            f"{int(round(ps['decision_oriented']['median_cost'])):,}",
            f"{int(round(ps['info_gain']['median_cost'])):,}",
            f"{int(round(ps['fixed_full']['median_cost'])):,}",
            f"{int(round(ps['info_gain_param_stop']['median_cost'])):,}",
            f"{int(round(cb['info_gain_tv_001']['median_cost'])):,}",
            f"{int(round(cb['info_gain_param_tol_15']['median_cost'])):,}",
            f"{ps['decision_oriented']['mean_rel_excess_pct']:.2f}%",
            f"{ps['decision_oriented']['mean_final_entropy']:.2f}",
        ])
    tables["S12"] = (
        "Adaptive repetition-code calibration costs (median rounds) and conventional stopping baselines (p=0.03, T=6).",
        "tab:supp_adaptive_rep",
        ["Regime", "DO", "IG (dec)", "Full (dec)", "IG (single)", "IG (TV<=0.01)", "IG (param<=0.15)", "DO excess", "DO H (nats)"],
        rows_s12,
    )

    # Table S13: Adaptive surface-code calibration
    asc = json.loads((results_dir / "adaptive_surface_code.json").read_text())
    rows_s13 = []
    d3p = asc["stage_a_exact_d3"]["p10_q02"]["targets"]["lag2_v75_coupled"]["policies"]
    rows_s13.append([
        "d=3 exact Bayes (p=1%, q=0.2%, coupled)",
        f"{int(round(d3p['decision_oriented']['median_cost'])):,}",
        f"{int(round(d3p['info_gain_param_stop']['median_cost'])):,}",
        f"{int(round(d3p['fixed_short']['median_cost'])):,}",
        f"{d3p['decision_oriented']['mean_rel_excess_pct']:.2f}% rel.",
    ])
    for d in ["5", "7", "9", "11"]:
        tg = asc["stage_b_scalable"][d]["targets"]["lag2_indep"]["policies"]
        rows_s13.append([
            f"d={d} scalable FastExchange (lag-2 indep.)",
            f"{int(round(tg['decision_oriented']['median_cost'])):,}",
            f"{int(round(tg['info_gain_param_stop']['median_cost'])):,}",
            f"{int(round(tg['fixed_short']['median_cost'])):,}",
            f"{tg['decision_oriented']['mean_deployed_risk_pct']:.2f}% vs {tg['fixed_short']['mean_deployed_risk_pct']:.2f}%",
        ])
    tables["S13"] = (
        "Decision-oriented adaptive calibration on rotated surface codes (exact Bayes d=3 and FastExchange d=5..11).",
        "tab:supp_adaptive_surface",
        ["Configuration", "DO rounds", "Single-law rounds", "Short rounds", "Deployed risk (DO vs Short)"],
        rows_s13,
    )

    # Table S14: Sequential KL calibration cost lower bounds (Theorem S2, alpha=beta=0.05)
    rmb = json.loads((results_dir / "risk_matrix_and_info_bounds.json").read_text())
    pb = rmb["part_b_information_lower_bounds"]
    rows_s14 = []
    for mode, mlbl in (("ideal", "Witness Ideal"), ("noisy_005_010", "Witness Noisy")):
        for law in ("Law_A", "Law_B"):
            e = pb["witness_laws_AB"][mode][law]
            rows_s14.append([
                f"{mlbl} ({law.replace('_', ' ')})",
                f"{e['lower_bound_rounds']:.2f}",
                f"{e['observed_do_mean_rounds']:.2f}",
                f"{e['ratio_mean_to_lb']:.2f}x",
            ])
    for pv in ("0.005", "0.010", "0.030", "0.050"):
        for lg in ("lag3_v75", "lag5_v75"):
            e = pb["multilag_T6_hardest_rival"][pv][lg]
            rows_s14.append([
                f"Multi-lag p={pv} {lg}",
                f"{e['exact_kl_lower_bound_rounds']:.2f}",
                f"{e['observed_do_mean_rounds']:.2f}",
                f"{e['ratio_do_mean_to_lb']:.2f}x",
            ])
    tables["S14"] = (
        "Sequential KL lower bounds on decision-oriented calibration cost (Theorem S2, alpha=beta=0.05).",
        "tab:supp_kl_bounds",
        ["Condition", "KL lower bound (rds)", "Observed DO mean (rds)", "Mean / LB"],
        rows_s14,
    )

    # Table S15: Uncertainty-aware risk-matrix certification audit (Theorem S5)
    pa_rmb = rmb["part_a_risk_matrix_certification_audit"]
    rows_s15 = []
    for dk, nks in (("d5", ("2048", "8192", "32768")), ("d7", ("2048", "8192"))):
        for nk in nks:
            ep = pa_rmb[dk]["ladder"][nk]["adaptive_episodes"]
            for tk in ("nominal_shared", "lag2_indep", "lag2_shared", "lag3_shared"):
                rows_s15.append([
                    f"{dk} (N={int(nk):,})",
                    tk,
                    f"{100*ep[tk]['plugin_rel10']['certified_rate']:.1f}%",
                    f"{100*ep[tk]['marginal_rel10']['certified_rate']:.1f}%",
                    f"{100*ep[tk]['paired_rel10']['certified_rate']:.1f}%",
                    f"{int(round(ep[tk]['paired_rel10']['median_cost'])):,}",
                ])
    tables["S15"] = (
        "Uncertainty-aware cross-decoding risk-matrix certification audit at d=5 and d=7 (Theorem S5, 40 episodes/cell).",
        "tab:supp_risk_matrix",
        ["Code / Risk Shots", "Target", "Plug-in (%)", "Marginal (%)", "Paired (%)", "Paired med. rds"],
        rows_s15,
    )

    # Table S17: Misspecification rescue across V0-V3 and reference-decoder safety guard (Proposition S3)
    pab = rac["part_a_b_synthetic_robustness"]
    rows_s17 = []
    for rk, rv in pab.items():
        v3 = rv["v3_heterogeneous_plus_ref_guard"]
        rows_s17.append([
            rk,
            f"{100*rv['v0_renewal_unguarded']['spurious_cert_rate']:.1f}%",
            f"{100*rv['v1_renewal_lowdim_guard']['spurious_cert_rate']:.1f}%",
            f"{100*rv['v2_heterogeneous_lowdim_guard']['spurious_cert_rate']:.1f}%",
            f"{100*v3['spurious_cert_rate']:.1f}%",
            f"{100*v3['fallback_to_ref_rate']:.1f}%",
            f"{-v3['mean_deterioration_vs_ref_pp']:+.3f} pp",
            f"{v3['mean_rel_excess_pct']:.1f}%",
        ])
    tables["S17"] = (
        "Robust adaptive calibration under model misspecification across V0-V3 (200 episodes per generator).",
        "tab:supp_robust_and_bounds",
        ["Generator", "V0 spur.", "V1 spur.", "V2 spur.", "V3 spur.", "V3 fallback", "V3 gain vs ref", "V3 rel. excess"],
        rows_s17,
    )

    # Table S18: Capacity-matched HMM vs renewal & phase-conditioned forecasting
    cond = json.loads((results_dir / "conditional_hardware_prediction.json").read_text())
    rows_s18 = []
    for row in cond["capacity_matched_hmm_comparison"]:
        ms = row["models"]
        base = ms["lag1_markov"]["nll"]
        rows_s18.append([
            row["condition_id"],
            f"{1e3*(base - ms['renewal_age']['nll']):+.2f}",
            f"{1e3*(base - ms['phase2_lag1_markov']['nll']):+.2f}",
            f"{1e3*(base - ms['phase2_lag2_markov']['nll']):+.2f}",
            f"{1e3*(base - ms['hmm_k2']['nll']):+.2f}",
            f"{1e3*(base - ms['hmm_k4']['nll']):+.2f}",
            f"{1e3*(base - ms['hmm_k8']['nll']):+.2f}",
            row["best_model"],
        ])
    tables["S18"] = (
        "Held-out detector forecasting log-loss reduction vs. lag-1 Markov (millinats per bit).",
        "tab:supp_hmm_capacity",
        ["Condition", "Renewal", "Phase-L1", "Phase-L2", "HMM-2", "HMM-4", "HMM-8", "Best"],
        rows_s18,
    )

    # Table S20: Nested cross-hardware evaluation and untouched IBM Heron confirmation
    nested = json.loads((results_dir / "nested_cross_hardware.json").read_text())
    rows_s20 = []
    for c in nested["ibm_conditions"]:
        if c["split_role"] != "nested_retrospective":
            ci_k = "block_ci95_pp" if c["device"] == "ibm_fez" else "cluster_ci95_pp"
            u = c["frozen_unlabeled_vs_order1"]
            v = c["frozen_val_labeled_vs_order1"]
            rows_s20.append([
                c["condition_id"],
                f"{c['n_final_test_shots']:,}",
                f"{u['gain_pp']:+.3f} [{u[ci_k][0]:+.3f}, {u[ci_k][1]:+.3f}]",
                f"{v['gain_pp']:+.3f} [{v[ci_k][0]:+.3f}, {v[ci_k][1]:+.3f}]",
                f"{c['retrospective_oracle_gain_pp']:+.3f}",
            ])
    tables["S20"] = (
        "Untouched IBM Heron confirmation across nine configurations (frozen selectors; 95% snapshot/block CIs).",
        "tab:supp_xhw_nested",
        ["Condition", "Held-out shots", "Unlabeled (pp)", "Validation-labeled (pp)", "Test oracle (pp)"],
        rows_s20,
    )

    # Table S21: Rigetti reset intervention and soft-readout controls
    rig = json.loads((results_dir / "rigetti_reset_intervention.json").read_text())
    rows_s21 = []
    for r in ("8", "12", "16", "20", "24"):
        h = rig["hard_interaction_50k"]["per_round"][r]
        s = rig["soft_controlled_interaction"]["per_round"][r]
        rows_s21.append([
            f"r={r}",
            f"{h['no_reset_gain_pp']:+.3f} [{h['no_reset_ci95_pp'][0]:+.3f}, {h['no_reset_ci95_pp'][1]:+.3f}]",
            f"{h['with_reset_gain_pp']:+.3f} [{h['with_reset_ci95_pp'][0]:+.3f}, {h['with_reset_ci95_pp'][1]:+.3f}]",
            f"{h['delta_reset_pp']:+.3f} [{h['delta_reset_ci95_pp'][0]:+.3f}, {h['delta_reset_ci95_pp'][1]:+.3f}]",
            f"{s['delta_reset_pp']:+.3f} [{s['delta_reset_ci95_pp'][0]:+.3f}, {s['delta_reset_ci95_pp'][1]:+.3f}]",
        ])
    ph = rig["hard_interaction_50k"]["pooled"]
    ps_rig = rig["soft_controlled_interaction"]["pooled"]
    rows_s21.append([
        "Pooled mean",
        f"{ph['no_reset_mean_gain_pp']:+.3f} [{ph['no_reset_ci95_pp'][0]:+.3f}, {ph['no_reset_ci95_pp'][1]:+.3f}]",
        f"{ph['with_reset_mean_gain_pp']:+.3f} [{ph['with_reset_ci95_pp'][0]:+.3f}, {ph['with_reset_ci95_pp'][1]:+.3f}]",
        f"{ph['delta_reset_pp']:+.3f} [{ph['delta_reset_ci95_pp'][0]:+.3f}, {ph['delta_reset_ci95_pp'][1]:+.3f}]",
        f"{ps_rig['delta_reset_pp']:+.3f} [{ps_rig['delta_reset_ci95_pp'][0]:+.3f}, {ps_rig['delta_reset_ci95_pp'][1]:+.3f}]",
    ])
    tables["S21"] = (
        "Rigetti Ankaa-2 reset intervention interaction across circuit durations (hard 50k and soft-readout 20k controls).",
        "tab:supp_rigetti_mechanisms",
        ["Rounds", "Hard no-reset (pp)", "Hard reset (pp)", "Hard Delta_reset (pp)", "Soft Delta_reset (pp)"],
        rows_s21,
    )

    # Table S23: Experimental Willow hardware subgroup & bootstrap block-length sensitivity
    p3 = json.loads((results_dir / "validation_css_burst_bootstrap.json").read_text())["part3_hardware_bootstrap_factorial"]
    b24, b26 = p3["boot_2024"], p3["boot_2026"]
    hw_entries = [
        ("2024 all 12 (300k), lag 2-3", b24["all_12_300k"]["lag23_corr_b500"], b24["all_12_300k"]["lag23_corr_b1000"]),
        ("2024 d=7 (100k), lag 2-3", b24["d7_4_100k"]["lag23_corr_b500"], b24["d7_4_100k"]["lag23_corr_b1000"]),
        ("2024 all 12 (300k), seq. rate shr.", b24["all_12_300k"]["tls_shrunk_corr_b500"], b24["all_12_300k"]["tls_shrunk_corr_b1000"]),
        ("2024 Z-basis (150k), seq. rate shr.", b24["Z_basis_150k"]["tls_shrunk_corr_b500"], b24["Z_basis_150k"]["tls_shrunk_corr_b1000"]),
        ("2024 d=7 (100k), seq. rate unshr.", b24["d7_4_100k"]["tls_unshrunk_corr_b500"], b24["d7_4_100k"]["tls_unshrunk_corr_b1000"]),
        ("2026 SI1000 all 4 (200k), shr.", b26["all_4_200k"]["si1000_tls_shrunk_b500"], b26["all_4_200k"]["si1000_tls_shrunk_b1000"]),
        ("2026 SI1000 Trad. (100k), shr.", b26["trad_2_100k"]["si1000_tls_shrunk_b500"], b26["trad_2_100k"]["si1000_tls_shrunk_b1000"]),
        ("2026 SI1000 RL (100k), shr.", b26["rl_2_100k"]["si1000_tls_shrunk_b500"], b26["rl_2_100k"]["si1000_tls_shrunk_b1000"]),
        ("2026 SI1000 all 4 (200k), unshr.", b26["all_4_200k"]["si1000_tls_unshrunk_b500"], b26["all_4_200k"]["si1000_tls_unshrunk_b1000"]),
        ("2026 Freq.-cal. all 4 (200k), shr.", b26["all_4_200k"]["freq_cal_tls_shrunk_b500"], b26["all_4_200k"]["freq_cal_tls_shrunk_b1000"]),
    ]
    rows_s23 = []
    for lbl, s500, s1000 in hw_entries:
        rows_s23.append([
            lbl,
            f"{s500['delta_pp']:+.3f}",
            f"[{s500['boot_ci95_pp'][0]:+.3f}, {s500['boot_ci95_pp'][1]:+.3f}] (p={s500['boot_p_two']:.4f})",
            f"[{s1000['boot_ci95_pp'][0]:+.3f}, {s1000['boot_ci95_pp'][1]:+.3f}] (p={s1000['boot_p_two']:.4f})",
            f"{s500['mcnemar_z']:+.2f}",
        ])
    tables["S23"] = (
        "Sensitivity of pooled Willow hardware contrasts to subgroup and bootstrap block length (b=500 vs. b=1000).",
        "tab:supp_willow_12",
        ["Pooled hardware contrast", "Delta (pp)", "b=500 95% CI (p)", "b=1000 95% CI (p)", "z_McN"],
        rows_s23,
    )

    # Table S25: Matched 2x2 factorial (32,768 identical Willow shots)
    fac = p3["factorial_2x2"]["pooled_contrasts_b512"]
    rows_s25 = []
    for ck, lbl in [
        ("A_minus_B_tls_in_pm", "A - B: Seq. rate tracking in MWPM"),
        ("A_minus_C_hyperedge_bp", "A - C: Static BP hyperedges (BM)"),
        ("C_minus_D_tls_in_bm", "C - D: Additional rate tracking after BP"),
        ("A_minus_D_combined", "A - D: Combined BP + rate tracking"),
    ]:
        c = fac[ck]
        rows_s25.append([
            lbl,
            f"{c['delta_pp']:+.3f}",
            f"[{c['boot_ci95_pp'][0]:+.3f}, {c['boot_ci95_pp'][1]:+.3f}]",
            f"{c['boot_p_two']:.4f}",
            f"{c['rescued']}/{c['spoiled']}",
        ])
    tables["S25"] = (
        "Matched 2x2 factorial contrasts on 32,768 identical 2024 Willow shots (b=512 block bootstrap).",
        "tab:supp_willow_joint",
        ["Contrast", "Delta (pp)", "95% CI (pp)", "p-value", "Resc./Spoil."],
        rows_s25,
    )

    # Table S28: Conditional cross-hardware prediction across 46 conditions
    xhw = json.loads((results_dir / "cross_hardware_validation.json").read_text())
    cp = cond["conditional_prediction"]
    rows_s28 = []
    for ik, ilbl in [
        ("predictive_logloss_gain", "Held-out log-loss gain"),
        ("lag2_autocorr", "Lag-2 correlation |r(2)|"),
        ("integrated_autocorr", "Integrated correlation"),
        ("adaptive_acquisition_utility", "Adaptive utility"),
        ("estimated_logical_regret_pp", "Synthetic regret"),
    ]:
        pooled_be = xhw["predictive_indicator_analysis"]["indicators"][ik]["spearman_rho_abs_pp"]
        vd = cp["vendor_demeaned_pooled"][ik]
        lopo_l2 = cp["lopo_device_fixed_lag2"]["models"][f"univariate_{ik}"]["oof_spearman_rho"]
        locfo_l2 = cp["locfo_family_fixed_lag2"]["models"][f"univariate_{ik}"]["oof_spearman_rho"]
        rows_s28.append([
            ilbl,
            f"{pooled_be:+.3f}",
            f"{vd['spearman_rho_fixed_lag2']:+.3f}",
            f"{lopo_l2:+.3f}",
            f"{locfo_l2:+.3f}",
        ])
    tables["S28"] = (
        "Conditional cross-hardware prediction across 46 conditions (Spearman rho: pooled, vendor-demeaned, LOPO, LOCFO).",
        "tab:supp_xhw_predictors",
        ["Indicator", "Pooled (best ext.)", "Vendor-demeaned (L2)", "Hold out device (L2)", "Hold out family (L2)"],
        rows_s28,
    )

    # Table S30: Exact MacWilliams FWHT verification of Theorems S6-S8, Corollary S3, Proposition S4
    nc = json.loads((results_dir / "noisy_and_correlated_theory.json").read_text())
    pa = nc["part_a_proportional_noisy_readout"]
    pb_nc = nc["part_b_joint_scaling_and_disappearance"]
    pc_nc = nc["part_c_spatially_correlated_and_combined"]["regimes"]

    def _row_by(rows_list: list[dict], key: str, val: float) -> dict:
        return next(r for r in rows_list if abs(r[key] - val) < 1e-12)

    def _fsci(x: float) -> str:
        return "0" if x == 0.0 else f"{x:.2e}"

    def _frel(x: float) -> str:
        return f"{x:.3f}%" if 0.0 < x < 0.1 else f"{x:.2f}%"

    rows_s30: list[list[str]] = []
    panel_a_specs = [
        ("Rep. [[3,1,3]]", "Ideal (c=0)", _row_by(pa["rep3_K2"]["by_c"]["0"], "p", 1e-4), "Survives (2/7)"),
        ("Rep. [[3,1,3]]", "Proportional (c=1)", _row_by(pa["rep3_K2"]["by_c"]["1"], "p", 1e-4), "Survives (10/71)"),
        ("Rep. [[3,1,3]]", "Proportional (c=10)", _row_by(pa["rep3_K2"]["by_c"]["10"], "p", 1e-4), "Survives (10/71)"),
        ("Rep. [[3,1,3]]", "Terminal readout (c=1, c_data=3)", _row_by(pb_nc["terminal_data_readout"]["rep3_K2"]["rows"], "c_data", 3.0), "Survives (Thm. S7)"),
        ("Steane [[7,1,3]]", "Proportional (c=1)", _row_by(pa["steane_K2"]["by_c"]["1"], "p", 1e-4), "Survives (Thm. S6)"),
        ("Surf. [[9,1,3]]", "Ideal (c=0)", _row_by(pa["surf9_K2"]["by_c"]["0"], "p", 1e-4), "Survives"),
        ("Surf. [[9,1,3]]", "Proportional (c=1)", _row_by(pa["surf9_K2"]["by_c"]["1"], "p", 1e-4), "Survives (Thm. S6)"),
        ("Surf. [[9,1,3]]", "Proportional (c=5)", _row_by(pa["surf9_K2"]["by_c"]["5"], "p", 1e-4), "Survives (Thm. S6)"),
        ("Surf. [[9,1,3]]", "Terminal readout (c=1, c_data=3)", _row_by(pb_nc["terminal_data_readout"]["surf9_K2"]["rows"], "c_data", 3.0), "Survives (Thm. S7)"),
        ("Rep. [[5,1,5]]", "Proportional (c=1)", _row_by(pa["rep5_K2"]["by_c"]["1"], "p", 2e-3), "Survives (Thm. S6)"),
    ]
    panel_b_specs = [
        ("Rep. [[3,1,3]]", "Subcritical (kappa=0.50)", _row_by(pb_nc["kappa_sweeps"]["rep3_K2"]["rows"], "kappa", 0.5), "Survives (kappa<kappa_c)"),
        ("Rep. [[3,1,3]]", "Critical (kappa=1.00)", _row_by(pb_nc["kappa_sweeps"]["rep3_K2"]["rows"], "kappa", 1.0), "Disappears (0 rev.)"),
        ("Rep. [[3,1,3]]", "Fixed q=0.05", _row_by(pb_nc["fixed_q_collapse"]["rep3_K2_q005"]["rows"], "p", 1e-3), "Global 0 (Cor. S3(iii))"),
        ("Steane [[7,1,3]]", "Fixed q=0.25", _row_by(pb_nc["fixed_q_collapse"]["steane_K2_q025"]["rows"], "p", 1e-3), "Global 0 (Cor. S3(iii))"),
        ("Rep. [[5,1,5]]", "Fixed q=0.25", _row_by(pb_nc["fixed_q_collapse"]["rep5_K2_q025"]["rows"], "p", 1e-3), "Global 0 (Cor. S3(iii))"),
        ("Surf. [[9,1,3]]", "Fixed q=0.25", _row_by(pb_nc["fixed_q_collapse"]["surf9_K2_q025"]["rows"], "p", 1e-3), "Global 0 (Cor. S3(iii))"),
    ]
    panel_c_specs = [
        ("Surf. [[9,1,3]]", "Weak all-adj. (p2=p^2.5)", _row_by(pc_nc["surf9_weak_p25"]["rows"], "p", 1e-4), "Survives (Thm. S8)"),
        ("Surf. [[9,1,3]]", "Quad. all-adj. (p2=5p^2)", _row_by(pc_nc["surf9_quad_all_c2_5"]["rows"], "p", 1e-4), "Survives (Thm. S8)"),
        ("Surf. [[9,1,3]]", "Combined (q=p, p2=5p^2)", _row_by(pc_nc["surf9_combined_q1p_quad5"]["rows"], "p", 1e-4), "Survives (Thm. S8)"),
        ("Surf. [[9,1,3]]", "Linear perp. (p2=p, d_eff=3)", _row_by(pc_nc["surf9_lin_perp_c2_1"]["rows"], "p", 1e-4), "Survives (Prop. S4(i))"),
        ("Surf. [[9,1,3]]", "Combined (q=p, perp. p2=p)", _row_by(pc_nc["surf9_combined_q1p_linperp1"]["rows"], "p", 1e-4), "Survives (Prop. S4(i))"),
        ("Surf. [[9,1,3]]", "Linear parallel (p2=p, d_eff=2)", _row_by(pc_nc["surf9_lin_par_c2_1"]["rows"], "p", 1e-4), "Collapses (O(p), S4(ii))"),
        ("Surf. [[9,1,3]]", "Linear parallel (p2=0.5p, d_eff=2)", _row_by(pc_nc["surf9_lin_par_c2_050"]["rows"], "p", 1e-4), "Survives (Theta(p), S4(iii))"),
        ("Surf. [[9,1,3]]", "Combined (q=p, par. p2=0.5p)", _row_by(pc_nc["surf9_combined_q1p_linpar050"]["rows"], "p", 1e-4), "Survives (Theta(p), S4(iii))"),
        ("Rep. [[3,1,3]]", "Linear pair (0,1) (p2=0.5p, d_eff=2)", _row_by(pc_nc["rep3_lin_single_c2_050"]["rows"], "p", 1e-4), "Survives (2/7, S4(iii))"),
        ("Rep. [[5,1,5]]", "Quad. adj. (p2=2p^2)", _row_by(pc_nc["rep5_quad_adj_c2_2"]["rows"], "p", 2e-3), "Survives (Thm. S8(iii))"),
        ("Rep. [[5,1,5]]", "Combined (q=p, p2=2p^2)", _row_by(pc_nc["rep5_combined_q1p_quad2"]["rows"], "p", 2e-3), "Survives (Thm. S8)"),
    ]
    for code_lbl, regime_lbl, r, status in panel_a_specs + panel_b_specs + panel_c_specs:
        q_val = r.get("q", r.get("q_meas", 0.0))
        rows_s30.append([
            code_lbl,
            regime_lbl,
            f"{r['p']:g}",
            _fsci(q_val) if q_val < 0.01 else f"{q_val:g}",
            _fsci(r["bayes_risk_a"]),
            _frel(r["minimax_rel_excess_pct"]),
            status,
        ])
    tables["S30"] = (
        "Exact MacWilliams FWHT verification of Theorems S6-S8, Corollary S3, and Proposition S4 (K=2).",
        "tab:supp_noisy_corr_theory",
        ["Code", "Noise regime", "p", "q", "R_A*", "Rel. minimax", "Status"],
        rows_s30,
    )

    # Table S31: Experiment 21 — Exact Stim circuit-level robustness & component ablation
    cl_path = results_dir / "circuit_level_robustness.json"
    if cl_path.is_file():
        cl = json.loads(cl_path.read_text())
        rows_s31: list[list[str]] = []
        sweep_specs = [
            ("rep_d3_K2_std", "Rep. [[3,1,3]] (std.)", "2"),
            ("rep_d3_K3_std", "Rep. [[3,1,3]] (std.)", "3"),
            ("rep_d3_K4_std", "Rep. [[3,1,3]] (std.)", "4"),
            ("rep_d3_K2_term", "Rep. [[3,1,3]] (term.)", "2"),
            ("surf_d3_K2_term_all", "Surf. [[9,1,3]] (term., full Z+X)", "2"),
            ("surf_d3_K2_term_z", "Surf. [[9,1,3]] (term., Z-marg.)", "2"),
            ("surf_d3_K3_term_z", "Surf. [[9,1,3]] (term., Z-marg.)", "3"),
            ("surf_d3_K4_term_z", "Surf. [[9,1,3]] (term., Z-marg.)", "4"),
            ("surf_d3_K2_std_z", "Surf. [[9,1,3]] (std., Z-marg.)", "2"),
            ("surf_d3_K3_std_z", "Surf. [[9,1,3]] (std., Z-marg.)", "3"),
        ]
        for sk, lbl, k_str in sweep_specs:
            sw = cl["sweeps"][sk]
            by_c = {round(r["c_ratio"], 2): r["points"][-1]["minimax_rel_excess_pct"] for r in sw["by_c"]}
            rows_s31.append([
                lbl,
                k_str,
                f"{by_c[0.0]:.2f}%",
                f"{by_c[0.1]:.2f}%",
                f"{by_c[0.5]:.2f}%",
                f"{by_c[1.0]:.2f}%",
                f"{by_c[2.0]:.3f}%" if by_c[2.0] < 1.0 else f"{by_c[2.0]:.2f}%",
                f"{by_c[5.0]:.3f}%",
                f"{sw['max_k_round_indist_err']:.1e}",
            ])
        tables["S31"] = (
            "Exact Stim circuit-level robustness (p_base = c*p, p = 1e-5, v_B = 0.75, 80-bit FWHT).",
            "tab:supp_circuit_level_robustness",
            ["Circuit family", "K", "c=0", "c=0.1", "c=0.5", "c=1.0", "c=2.0", "c=5.0", "Max K-indist."],
            rows_s31,
        )

    # Table S32: Experiment 22 — Spatial-correlation mechanism transition & asymptotic scaling exponents
    sm_path = results_dir / "spatial_mechanism_transition.json"
    if sm_path.is_file():
        sm = json.loads(sm_path.read_text())
        rows_s32: list[list[str]] = []
        sm_specs = [
            ("rep3_single_pair", "Rep. [[3,1,3]] pair {0,1} (d_eff=2)", [0.0, 0.1, 0.25, 0.35, 0.5, 0.75, 1.0]),
            ("surf9_parallel_pairs", "Surf. [[9,1,3]] parallel (d_eff=2)", [0.0, 0.1, 0.25, 0.35, 0.5, 0.75, 1.0]),
            ("surf9_parallel_pairs_q1p", "Surf. [[9,1,3]] par. + q=p (d_eff=2)", [0.0, 0.25, 0.5, 0.75, 1.0]),
            ("surf9_perp_pairs_control", "Surf. [[9,1,3]] perp. ctrl (d_eff=3)", [0.0, 0.25, 0.5, 1.0]),
        ]
        for fk, flbl, lams in sm_specs:
            sc_map = {round(r["lambda"], 2): r for r in sm["families"][fk]["scaling_exponents"]}
            for lam in lams:
                r = sc_map[round(lam, 2)]
                eo = f"{r['exponent_orig_witness_abs']:.2f}" if r["exponent_orig_witness_abs"] is not None else "--"
                rows_s32.append([
                    flbl,
                    f"{lam:.2f}",
                    f"{r['rel_pct_at_p1e5']:.3f}%" if r["rel_pct_at_p1e5"] < 0.1 else f"{r['rel_pct_at_p1e5']:.2f}%",
                    f"{r['orig_rel_pct_at_p1e5']:.3f}%" if r["orig_rel_pct_at_p1e5"] < 0.1 else f"{r['orig_rel_pct_at_p1e5']:.2f}%",
                    f"{r['new_rel_pct_at_p1e5']:.3f}%" if r["new_rel_pct_at_p1e5"] < 0.1 else f"{r['new_rel_pct_at_p1e5']:.2f}%",
                    f"{r['exponent_bayes_a']:.2f}",
                    f"{r['exponent_global_abs_minimax']:.2f}",
                    eo,
                ])
        tables["S32"] = (
            "Spatial-correlation mechanism transition (p_pair = lambda*p, K=2, v_B=0.75, p=1e-5) and scaling exponents.",
            "tab:supp_spatial_transition",
            ["Code & pair geometry", "lambda", "Global rel.", "Orig. witness", "New Theta(p)", "alpha(R_A*)", "alpha(Delta_abs)", "alpha(Delta_orig)"],
            rows_s32,
        )

    # Table S33: Experiments 23-24 — Controlled hardware readout degradation & geometry-aware edge selection
    rd_path = results_dir / "hardware_readout_degradation.json"
    gs_path = results_dir / "hardware_geometry_selection.json"
    if rd_path.is_file() and gs_path.is_file():
        rd = json.loads(rd_path.read_text())
        gs = json.loads(gs_path.read_text())
        rows_s33: list[list[str]] = []
        s_rd = rd["summary"]
        for lbl, key in [
            ("IBM Heron order-3 (5 reset configs)", "ibm_o3_curve"),
            ("IBM Heron order-2 (5 reset configs)", "ibm_o2_curve"),
            ("Rigetti w/ resets (5 configs, r=8..24)", "rigetti_with_reset_curve"),
            ("Rigetti w/o resets (5 configs, r=8..24)", "rigetti_no_reset_curve"),
            ("Google Willow (6 reset circuits)", "google_curve"),
        ]:
            by_q = {round(r["q_add_pct"], 2): r for r in s_rd[key]}
            rows_s33.append([
                "Readout degr.",
                lbl,
                f"{by_q[0.0]['mean_gain_pp']:+.3f} pp",
                f"{by_q[1.0]['mean_gain_pp']:+.3f} pp",
                f"{by_q[5.0]['mean_gain_pp']:+.3f} pp",
                f"{by_q[10.0]['mean_gain_pp']:+.3f} pp",
            ])
        inter_q = {round(r["q_add_pct"], 2): r["delta_reset_pp"] for r in s_rd["rigetti_reset_interaction_curve"]}
        rows_s33.append([
            "Readout degr.",
            "Rigetti interaction Delta_reset(q_add)",
            f"{inter_q[0.0]:+.3f} pp",
            f"{inter_q[1.0]:+.3f} pp",
            f"{inter_q[5.0]:+.3f} pp",
            f"{inter_q[10.0]:+.3f} pp",
        ])
        b_ibm = gs["part_b_aggregate_budget_curves"]["ibm_5_swept_configs"]
        for mk, mlbl in [
            ("unlab_loo_decision", "Unlabeled decision-LOO (IBM 5 configs)"),
            ("unlab_add_decision", "Unlabeled decision-Add (IBM 5 configs)"),
            ("val_labeled_decision", "Validation-labeled decision (IBM 5 configs)"),
            ("strongest_corr", "Strongest correlation (IBM 5 configs)"),
            ("random_matched", "Random matched control (IBM 5 configs)"),
        ]:
            rows_s33.append([
                "Edge budget",
                mlbl,
                f"{b_ibm['10pct'][mk]['mean_gain_pp']:+.3f} pp",
                f"{b_ibm['20pct'][mk]['mean_gain_pp']:+.3f} pp",
                f"{b_ibm['50pct'][mk]['mean_gain_pp']:+.3f} pp",
                f"{b_ibm['100pct'][mk]['mean_gain_pp']:+.3f} pp",
            ])
        tables["S33"] = (
            "Controlled hardware readout degradation (Exp. 23: q_add = 0, 1, 5, 10%) and budget-matched temporal edge selection (Exp. 24: 10, 20, 50, 100% budget).",
            "tab:supp_hw_readout_geometry",
            ["Experiment", "Arm / selector", "0% / 10% bud.", "1% / 20% bud.", "5% / 50% bud.", "10% / 100% bud."],
            rows_s33,
        )

    return tables


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--results-dir", type=Path, default=DEFAULT_RESULTS_DIR)
    parser.add_argument("--out-dir", type=Path, default=None, help="Directory to write generated Markdown/LaTeX tables")
    parser.add_argument("--latex", action="store_true", help="Also write LaTeX .tex tables when --out-dir is given")
    parser.add_argument("--tables", nargs="*", default=None, help="Subset of table IDs (e.g. S4 S5 S7)")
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
