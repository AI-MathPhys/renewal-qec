#!/usr/bin/env python3
"""Generate companion analysis tables for all sixteen supplementary tables from
``results/*.json``.

Outputs Markdown tables (and optional LaTeX ``.tex`` tables with ``--latex``)
indexed by Tables S1–S16 of the manuscript:
  - Table S1:  Multi-logical CSS & qLDPC code verification (Theorem 2; 72 multi-logical / 199 sectors)
  - Table S2:  Noisy-readout calibration sample-complexity ladder (Propositions S7–S8)
  - Table S3: Deployment rules under two indistinguishable calibration laws
  - Table S4:  Exact Bayesian vs. FastExchange logical-coset decoding on [[9, 1, 3]]
  - Table S5:  Logical error across temporal model orders, regimes, and distances (40,960 paired circuits)
  - Table S6:  Effective crossover sensitivity across FSS models & distance cutoffs
  - Table S7:  Adaptive repetition-code calibration & conventional stopping baselines
  - Table S8:  Adaptive surface-code calibration (Stage A exact d = 3 & Stage B d = 5..11)
  - Table S9:  Sequential KL calibration cost lower bounds (Theorem S13, alpha = beta = 0.05)
  - Table S10:  Uncertainty-aware cross-decoding risk-matrix certification (Theorem S14, d = 5, 7)
  - Table S11: Misspecification stress tests & reference fallback across V0–V3 (Proposition S9)
  - Table S12: Nested 40/20/40 cross-hardware evaluation & nine untouched IBM Heron benchmarks
  - Table S13: Circuit-native (86.7% share) & matched 20k soft-readout controls on Rigetti Ankaa-2
  - Table S14: Paired advantage of unlabeled decision-sensitive edge selection on IBM (10% & 20% budget)
  - Table S15: Five-round IBM transfer at a fixed 20% edge budget
  - Table S16: Summary of matched Google logical decoding contrasts (72Q rep, 2024/2026 Willow, 2x2 factorial)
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
    # Generator strings are plain text, including percentages and labels such as v_*.
    def escape(text: str) -> str:
        return "".join("\\" + c if c in "&%$#_{}" else c for c in text)
    caption = escape(caption)
    headers = [escape(h) for h in headers]
    rows = [[escape(v) for v in row] for row in rows]
    spec = "l" + "c" * (len(headers) - 1)
    lines = [
        r"\begin{table}[!tbp]",
        r"\centering",
        f"\\caption{{{caption}}}",
        f"\\label{{{label}}}",
        r"\resizebox{\linewidth}{!}{%",
        f"\\begin{{tabular}}{{{spec}}}",
        r"\toprule",
        " & ".join(headers) + r" \\",
        r"\midrule",
    ]
    for row in rows:
        lines.append(" & ".join(row) + r" \\")
    lines.extend([r"\bottomrule", r"\end{tabular}}", r"\end{table}"])
    return "\n".join(lines)


def build_all_tables(results_dir: Path) -> dict[str, tuple[str, str, list[str], list[list[str]]]]:
    """Return mapping ``table_id -> (caption, latex_label, headers, rows)`` for Tables S1–S16 when available."""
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

    # Table S2: Calibration sample sizes under distinct statistical criteria (Propositions S7-S8)
    gen = json.loads((results_dir / "general_theory_and_calibration.json").read_text())["part_d_calibration_complexity"]
    n_hoeff = gen["hoeffding_outer_box_N"]
    la, lb = gen["laws"]["law_a"], gen["laws"]["law_b"]
    rows_s2 = [
        ["Hoeffding outer box", "Distribution-free (Thm. S11)", "--", f"{n_hoeff:,}", "--", f"{n_hoeff:,}"],
        ["5-moment plug-in", "Asymptotic CLT", f"{la['moment_5_n_5pct_clt']:,}", f"{la['moment_5_n_95cert_clt']:,}", f"{lb['moment_5_n_5pct_clt']:,}", f"{lb['moment_5_n_95cert_clt']:,}"],
        ["64-bin MLE (all 3 noisy)", "Local Fisher CRLB", f"{gen['all3_noisy_crlb']['law_a']['n_5pct_crlb']:,}", f"{gen['all3_noisy_crlb']['law_a']['n_95cert_crlb']:,}", f"{gen['all3_noisy_crlb']['law_b']['n_5pct_crlb']:,}", f"{gen['all3_noisy_crlb']['law_b']['n_95cert_crlb']:,}"],
        ["64-bin MLE (2 noisy rds)", "Local Fisher CRLB", f"{la['full_mle_5param_n_5pct_crlb']:,}", f"{la['full_mle_5param_n_95cert_crlb']:,}", f"{lb['full_mle_5param_n_5pct_crlb']:,}", f"{lb['full_mle_5param_n_95cert_crlb']:,}"],
    ]
    tables["S2"] = (
        "Calibration sample sizes under distinct statistical criteria (q_L=0.05, q_R=0.10).",
        "tab:supp_calibration_ladder",
        ["Estimator", "Criterion", "A (5% err.)", "A (95% cert.)", "B (5% err.)", "B (95% cert.)"],
        rows_s2,
    )

    # Table S4: Exact Bayesian vs. FastExchange on [[9,1,3]]
    ex = json.loads((results_dir / "exact_bayes_d3_validation.json").read_text())["part_a_exact_bayes_d3"]
    rows_s4 = []
    for cname, entry in ex["paired_16384_shots"].items():
        arms, dec = entry["arms"], entry["decomposition"]
        m1_b, fu_b = arms["markov_1"]["exact_bayes_pop_pct"], arms["full"]["exact_bayes_pop_pct"]
        m1_f, fu_f = arms["markov_1"]["fast_exchange_pct"], arms["full"]["fast_exchange_pct"]
        rows_s4.append([
            cname,
            f"{m1_b:.2f} / {fu_b:.2f}",
            f"{dec['intrinsic_trunc_m1_over_full_exact']:.2f}x",
            f"{m1_f:.2f} / {fu_f:.2f}",
            f"{dec['intrinsic_trunc_m1_minus_full_exact_pp']:+.2f}",
            f"{dec['fe_trunc_m1_minus_full_samp']['delta_pp']:+.2f}",
            f"{dec['fe_minus_bayes_full_pop_table_s5_pp']:+.2f}",
            f"{dec['paired_inference_gap_full_pp']:+.2f}",
            f"{dec['fe_share_intrinsic_pct']:.2f}%" if dec["fe_share_intrinsic_pct"] is not None else "--", "--",
        ])
    for cname, e in ex["exact_t5_checks"].items():
        rows_s4.append([
            cname, f"{e['markov_1_pct']:.2f} / {e['full_pct']:.2f}",
            f"{e['m1_over_full']:.2f}x", "--", f"{e['m1_minus_full_pp']:+.2f}",
            "--", "--", "--", "--", f"{e['markov_2_pct']:.2f}",
        ])
    tables["S4"] = (
        "Exact Bayesian and approximate logical-coset decoding on the distance-three rotated surface code (16,384 paired shots and exact-only T=5).",
        "tab:supp_exact_bayes",
        ["Condition", "Bayes M1/Full", "Ratio", "FE M1/Full", "dBayes", "dFE", "FE-Bayes(pop)", "FE-Bayes(paired)", "FE share", "Exact M2"],
        rows_s4,
    )

    # Table S5: Controlled memory-length hierarchy across distances (40,960 paired circuits)
    mh = json.loads((results_dir / "memory_hierarchy_summary.json").read_text())["regimes"]
    rows_s5 = []
    for rkey, reg in mh.items():
        for d in (3, 7, 11):
            gain = reg["distances"][str(d)]["contrasts"]["markov1_minus_oracle"]
            er = reg["distances"][str(d)]["error_rate_pct"]
            m1 = er["markov_1"]["mean_pp"]
            rf = er["renewal_fit"]["mean_pp"]
            sp = f"{er['spatial_only']['mean_pp']:.2f}%" if "spatial_only" in er else "--"
            m3 = f"{er['markov_3']['mean_pp']:.2f}%" if "markov_3" in er else "--"
            rows_s5.append([
                f"{rkey} (d={d})",
                f"{er['independent']['mean_pp']:.2f}%",
                sp,
                f"{m1:.2f}%",
                f"{er['markov_2']['mean_pp']:.2f}%",
                m3,
                f"{rf:.2f}%",
                f"{er['hmm_fit']['mean_pp']:.2f}%",
                f"{er['oracle']['mean_pp']:.2f}%",
                f"{gain['mean_pp']:+.2f} [{gain['lo_pp']:+.2f}, {gain['hi_pp']:+.2f}]",
            ])
    tables["S5"] = (
        "Logical error across temporal model orders, recurrence regimes, and code distances (40,960 paired circuits).",
        "tab:supp_memory_hierarchy",
        ["Regime (d)", "Ind.", "Spat.", "M1", "M2", "M3", "Ren.", "HMM", "Mod. or.", "M1 - Mod. or. (pp, 95% CI)"],
        rows_s5,
    )

    # Table S6: FSS crossover sensitivity
    archive = json.loads((results_dir / "threshold_fss_validation.json").read_text())
    fss = archive["regimes"]
    paired = archive["paired_joint_bootstrap_audit"]["regimes"]
    rows_s6 = []
    for reg, rlbl in (("indep_z", "Indep. Z"), ("shared_x", "Coupled X")):
        rv = fss[reg]
        for model, mlbl in (("logistic_quad", "Log.-quad"), ("poly_quad", "Poly.-quad")):
            for tag, tlbl in (("d5_15", "5-15"), ("d7_15", "7-15"), ("d9_15", "9-15")):
                m1 = rv["fss"]["markov_1"][tag][model]
                fu = rv["fss"]["full_renewal"][tag][model]
                rat_pt = fu["p_c"] / m1["p_c"]
                rat_str = (
                    f"{rat_pt:.2f} [{paired[reg]['fss_logistic_quad'][tag]['ci95'][0]:.2f}, {paired[reg]['fss_logistic_quad'][tag]['ci95'][1]:.2f}]"
                    if model == "logistic_quad"
                    else f"{rat_pt:.2f}"
                )
                rows_s6.append([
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
            lr = paired[reg]["lambda_unweighted"][tag]
            rows_s6.append([
                rlbl,
                f"Lambda=1 ({tlbl})",
                f"{100*m1['p_th']:.2f}% [{100*m1['ci95_lo']:.2f}, {100*m1['ci95_hi']:.2f}]",
                "--",
                f"{100*fu['p_th']:.2f}% [{100*fu['ci95_lo']:.2f}, {100*fu['ci95_hi']:.2f}]",
                "--",
                f"{lr['pt']:.2f} [{lr['ci95'][0]:.2f}, {lr['ci95'][1]:.2f}]",
            ])
    tables["S6"] = (
        "Sensitivity of the effective decoding crossover to finite-size fitting.",
        "tab:supp_fss",
        ["Regime", "Model (d range)", "M1 (%)", "chi2/dof", "Full (%)", "chi2/dof", "Ratio (95% CI)"],
        rows_s6,
    )

    # Table S7: Adaptive repetition-code calibration & conventional stopping baselines
    rep = json.loads((results_dir / "adaptive_repetition.json").read_text())
    def medians(policies, keys):
        return [f"{policies[k]['median_cost']:,.0f}" for k in keys]

    rows_s7 = []
    selected = [(k, rep["primary_multilag_p003"][k]) for k in (
        "memoryless", "lag1_v50", "lag2_v75", "lag3_v75", "lag4_v75", "lag5_v75",
        "lag2_v50", "lag3_v50")]
    for k in ("memoryless", "lag2_v75", "lag3_v75", "lag5_v75"):
        selected.append((k.split("_")[0].replace("memoryless", "mem") + "_p30_q5_8",
                         rep["joint_unknown_readout_nuisance"][k + "_p30_q5_8"]))
    for name, result in selected:
        ps = result["policies"]
        do = ps["decision_oriented"]
        rows_s7.append([
            name, *medians(ps, ("decision_oriented", "info_gain", "progressive", "fixed_full",
                                "fixed_short", "info_gain_param_stop", "fixed_full_param_stop")),
            f"{100*do['certified_rate']:.1f}%", f"{do['mean_rel_excess_pct']:.2f}%",
            f"{do['mean_final_entropy']:.2f}",
        ])
    tables["S7"] = (
        "Exact three-qubit repetition-code calibration at p=0.03. Median cost in rounds, 300 runs.",
        "tab:supp_adaptive_rep",
        ["True law", "DO", "IG", "Prog.", "FF", "Short", "IG_stat", "FF_stat",
         "DO cert.", "DO excess", "DO H (nats)"],
        rows_s7,
    )

    # Table S8. Stage A reports relative excess. Stage B reports absolute held-out risk.
    asc = json.loads((results_dir / "adaptive_surface_code.json").read_text())
    rows_s8 = []
    for stage, keys in (
        ("p10_q02", ("nominal_coupled", "lag1_v50_coupled", "lag2_v75_indep", "lag2_v75_coupled")),
        ("p30_q02", ("nominal_coupled", "lag2_v75_indep")),
        *((str(d), ("nominal_shared", "lag2_indep") + (("lag2_shared",) if d == 11 else ())
           + ("lag3_shared",)) for d in (5, 7, 9, 11)),
    ):
        exact = stage.startswith("p")
        data = asc["stage_a_exact_d3" if exact else "stage_b_scalable"][stage]["targets"]
        for key in keys:
            ps = data[key]["policies"]
            do = ps["decision_oriented"]
            rows_s8.append([
                f"d=3 p={int(stage[1:3])/1000:g} q=0.002" if exact else f"d={stage} FE",
                key, *medians(ps, ("decision_oriented", "fixed_full", "info_gain_param_stop", "fixed_short")),
                f"{100*do['coverage_rate']:.1f}%",
                "--" if exact else f"{data[key]['heldout_best_in_library_pct']:.2f}%",
                f"{do['mean_rel_excess_pct']:+.2f}% rel." if exact else f"{do['mean_deployed_risk_pct']:.2f}%",
                "--" if exact else f"{ps['fixed_short']['mean_deployed_risk_pct']:.2f}%",
                f"{do['mean_final_entropy']:.2f}",
            ])
    tables["S8"] = (
        "Adaptive surface-code calibration. Exact d=3 uses relative excess. FE uses held-out logical risk.",
        "tab:supp_adaptive_surface",
        ["Code", "Regime", "DO", "FF", "IG_stat", "Short", "DO cov.", "Best err.",
         "DO err.", "Short err.", "H (nats)"],
        rows_s8,
    )

    # Table S9. The 2% witness costs come from the matched tolerance sweep.
    rmb = json.loads((results_dir / "risk_matrix_and_info_bounds.json").read_text())
    pb = rmb["part_b_information_lower_bounds"]
    witness = json.loads((results_dir / "witness_tolerance_check.json").read_text())["results"]
    rows_s9 = []
    for mode, label in (("ideal", "Witness ideal"), ("noisy_005_010", "Witness noisy")):
        bounds = witness[mode]["kl_lower_bound_alpha05_beta05"]
        for law, rival in (("Law_A", "A vs. B"), ("Law_B", "B vs. A")):
            e = witness[mode]["tolerances"]["2pct"][law]
            rows_s9.append([
                label, rival, f"{bounds[law + '_info_rate_nats_per_round']:.6f}",
                f"{bounds[law + '_rounds']:.2f}", f"{e['mean_rounds']:.2f}", f"{e['median_rounds']:.0f}",
            ])
    if pb["witness_laws_AB"]["ideal"]["T2_only_kl_nats"] != 0:
        raise ValueError("T=2 witness should be indistinguishable")
    rows_s9.append(["Witness T=2 only", "Either direction", "0", "Infinity", "--", "--"])
    for pv in ("0.005", "0.010", "0.030", "0.050"):
        for lg in ("lag3_v75", "lag5_v75"):
            e = pb["multilag_T6_hardest_rival"][pv][lg]
            rows_s9.append([
                f"p={pv}", f"{lg} vs. {e['hardest_disjoint_rival']}",
                f"{e['hardest_rival_details']['info_rate_nats_per_round']:.6f}",
                f"{e['exact_kl_lower_bound_rounds']:.2f}",
                f"{e['observed_do_mean_rounds']:.2f}", f"{e['observed_do_median_rounds']:.0f}",
            ])
    tables["S9"] = (
        "Sequential information bounds (Theorem S13). Witness at 2% tolerance, multi-lag at 10%.",
        "tab:supp_kl_bounds",
        ["Setting", "True law / disjoint rival", "Max KL/round", "Lower bound", "Policy mean", "Policy median"],
        rows_s9,
    )

    # Table S10: Uncertainty-aware library certification (Theorem S14)
    pa_rmb = rmb["part_a_risk_matrix_certification_audit"]
    rows_s10 = []
    for dk, nks in (("d5", ("2048", "8192", "32768")), ("d7", ("2048", "8192"))):
        for tk in ("nominal_shared", "lag2_indep", "lag2_shared", "lag3_shared"):
            p2k = pa_rmb[dk]["ladder"]["2048"]["adaptive_episodes"][tk]
            p8k = pa_rmb[dk]["ladder"]["8192"]["adaptive_episodes"][tk]
            p32k_str = (
                f"{100*pa_rmb[dk]['ladder']['32768']['adaptive_episodes'][tk]['paired_rel10']['certified_rate']:.1f}%"
                if "32768" in nks
                else "--"
            )
            last = pa_rmb[dk]["ladder"][nks[-1]]["adaptive_episodes"][tk]["paired_rel10"]
            marginals = [pa_rmb[dk]["ladder"][k]["adaptive_episodes"][tk]["marginal_rel10"]["certified_rate"]
                         for k in nks]
            if len(set(marginals)) != 1:
                raise ValueError("Marginal certification differs by budget")
            rows_s10.append([
                dk,
                tk,
                f"{100*p2k['plugin_rel10']['certified_rate']:.1f}%",
                f"{100*p2k['marginal_rel10']['certified_rate']:.1f}%",
                f"{100*p2k['paired_rel10']['certified_rate']:.1f}%",
                f"{100*p8k['paired_rel10']['certified_rate']:.1f}%",
                p32k_str,
                f"{int(round(last['median_cost'])):,}",
            ])
    tables["S10"] = (
        "Uncertainty-aware library certification (Theorem S14; 10% relative criterion, 40 calibration repetitions).",
        "tab:supp_risk_matrix",
        ["Distance", "Regime", "Plug-in (2k)", "Marginal (all)", "Paired (2k)", "Paired (8k)", "Paired (32k)", "Rounds (largest budget)"],
        rows_s10,
    )

    # Table S11: Misspecification stress tests & reference fallback (Proposition S9)
    rac = json.loads((results_dir / "robust_adaptive_calibration.json").read_text())
    pab = rac["part_a_b_synthetic_robustness"]
    rows_s11 = []
    for rk, rv in pab.items():
        v3 = rv["v3_heterogeneous_plus_ref_guard"]
        rows_s11.append([
            rk,
            f"{100*rv['v0_renewal_unguarded']['spurious_cert_rate']:.1f}%",
            f"{100*rv['v1_renewal_lowdim_guard']['spurious_cert_rate']:.1f}%",
            f"{100*rv['v2_heterogeneous_lowdim_guard']['spurious_cert_rate']:.1f}%",
            f"{100*v3['spurious_cert_rate']:.1f}%",
            f"{rv['v2_heterogeneous_lowdim_guard']['mean_rel_excess_pct']:.2f}%",
            f"{100*v3['fallback_to_ref_rate']:.1f}%",
            f"{-v3['mean_deterioration_vs_ref_pp']:+.3f} pp",
            f"{v3['mean_rel_excess_pct']:.1f}%",
        ])
    tables["S11"] = (
        "Misspecification stress tests and reference fallback across V0-V3 (Proposition S9, 200 repetitions per generator).",
        "tab:supp_robust_and_bounds",
        ["True generator", "V0 spur.", "V1 spur.", "V2 spur.", "V3 spur.", "V2 rel. excess", "V3 fallback", "V3 gain vs ref", "V3 rel. excess"],
        rows_s11,
    )

    # Table S12: Nested 40/20/40 cross-hardware evaluation & nine untouched IBM benchmarks
    nested = json.loads((results_dir / "nested_cross_hardware.json").read_text())
    rows_s12 = []
    for c in nested["ibm_conditions"]:
        if c["split_role"] != "nested_retrospective":
            ci_k = "block_ci95_pp" if c["device"] == "ibm_fez" else "cluster_ci95_pp"
            u = c["frozen_unlabeled_vs_order1"]
            v = c["frozen_val_labeled_vs_order1"]
            rows_s12.append([
                c["condition_id"],
                f"{c['n_final_test_shots']:,}",
                f"{u['gain_pp']:+.3f} [{u[ci_k][0]:+.3f}, {u[ci_k][1]:+.3f}]",
                f"{v['gain_pp']:+.3f} [{v[ci_k][0]:+.3f}, {v[ci_k][1]:+.3f}]",
                f"{c['retrospective_oracle_gain_pp']:+.3f}",
            ])
    tables["S12"] = (
        "Nested 40/20/40 cross-hardware evaluation and previously untouched IBM Heron benchmarks.",
        "tab:supp_xhw_nested",
        ["Suite / config", "Held-out shots", "Frozen unlab. (95% CI)", "Frozen val-lab. (95% CI)", "Retrospective oracle (pp)"],
        rows_s12,
    )

    # Table S13: Circuit-native and soft-readout controls in Rigetti stability circuits
    rig = json.loads((results_dir / "rigetti_reset_intervention.json").read_text())
    cmap_rig = {(c["use_resets"], c["rounds"]): c for c in rig["circuits"]}
    rows_s13 = []
    for r in (8, 12, 16, 20, 24):
        c_nr = cmap_rig[(False, r)]
        c_rs = cmap_rig[(True, r)]
        h_full = c_nr["hard_contrasts_full50k"]["order1_vs_order2"]["delta_pp"]
        h_nat = c_nr["hard_contrasts_full50k"]["order1_vs_circuit_native"]["delta_pp"]
        sh = 100.0 * h_nat / h_full
        rows_s13.append([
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
    rows_s13.append([
        "Matched mean",
        f"{m_full:.3f}",
        f"{m_nat:.3f}",
        f"{100.0 * m_nat / m_full:.1f}",
        f"{sum(cmap_rig[(False, r)]['soft_readout_control']['hard_lag1_vs_lag2']['delta_pp'] for r in (8, 12, 16, 20, 24)) / 5.0:+.3f}",
        f"{sum(cmap_rig[(False, r)]['soft_readout_control']['lag2_beyond_soft_s1_vs_s2']['delta_pp'] for r in (8, 12, 16, 20, 24)) / 5.0:+.3f}",
        f"{sum(cmap_rig[(True, r)]['soft_readout_control']['hard_lag1_vs_lag2']['delta_pp'] for r in (8, 12, 16, 20, 24)) / 5.0:+.3f}",
        f"{sum(cmap_rig[(True, r)]['soft_readout_control']['lag2_beyond_soft_s1_vs_s2']['delta_pp'] for r in (8, 12, 16, 20, 24)) / 5.0:+.3f}",
    ])
    # Only the no-reset experiment has 26 rounds. Keep it outside the matched mean.
    extra = cmap_rig[(False, 26)]
    h_full = extra["hard_contrasts_full50k"]["order1_vs_order2"]["delta_pp"]
    h_nat = extra["hard_contrasts_full50k"]["order1_vs_circuit_native"]["delta_pp"]
    rows_s13.append(["26", f"{h_full:.3f}", f"{h_nat:.3f}", f"{100*h_nat/h_full:.1f}",
                     f"{extra['soft_readout_control']['hard_lag1_vs_lag2']['delta_pp']:+.3f}",
                     f"{extra['soft_readout_control']['lag2_beyond_soft_s1_vs_s2']['delta_pp']:+.3f}",
                     "--", "--"])
    tables["S13"] = (
        "Circuit-native and soft-readout controls in Rigetti Ankaa-2 stability circuits (pp).",
        "tab:supp_rigetti_mechanisms",
        ["Rounds", "Hard full", "Native", "Share (%)", "Hard no reset", "Soft no reset", "Hard reset", "Soft reset"],
        rows_s13,
    )

    # Table S14: Paired advantage of unlabeled decision-sensitive edge selection on IBM (10% & 20% budget)
    gs = json.loads((results_dir / "hardware_geometry_selection.json").read_text())
    ibm_gs = {c["condition_id"]: c for c in gs["ibm_conditions"]}
    rows_s14 = []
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
        rows_s14.append([
            lbl,
            f"{b10['unlab_loo_decision']['gain_pp']:.3f}",
            f"{b10['strongest_corr']['gain_pp']:.3f}",
            f"{d10['advantage_pp']:.3f} [{d10['ci95_pp'][0]:.3f}, {d10['ci95_pp'][1]:.3f}]",
            f"{b20['unlab_loo_decision']['gain_pp']:.3f}",
            f"{b20['strongest_corr']['gain_pp']:.3f}",
            f"{d20['advantage_pp']:.3f} [{d20['ci95_pp'][0]:.3f}, {d20['ci95_pp'][1]:.3f}]",
        ])
    agg = gs["part_b_aggregate_budget_curves"]["ibm_5_swept_configs"]
    rows_s14.append([
        "Configuration mean",
        f"{agg['10pct']['unlab_loo_decision']['mean_gain_pp']:.3f}",
        f"{agg['10pct']['strongest_corr']['mean_gain_pp']:.3f}",
        f"{agg['10pct']['mean_unlab_loo_adv_over_corr_pp']:.3f}",
        f"{agg['20pct']['unlab_loo_decision']['mean_gain_pp']:.3f}",
        f"{agg['20pct']['strongest_corr']['mean_gain_pp']:.3f}",
        f"{agg['20pct']['mean_unlab_loo_adv_over_corr_pp']:.3f}",
    ])
    tables["S14"] = (
        "Paired advantage of unlabeled decision-sensitive edge selection on IBM (10% and 20% budget; snapshot-cluster 95% CIs).",
        "tab:supp_hw_readout_geometry",
        ["Configuration", "10% LOO", "10% Prob.", "10% Diff [95% CI]", "20% LOO", "20% Prob.", "20% Diff [95% CI]"],
        rows_s14,
    )

    # S15 uses percentage points. Fez has two jobs, one in each basis.
    ibm = results_dir / "ibm_transfer"
    configs = json.loads((ibm / "ibm_transfer.json").read_text(encoding="utf-8"))["configurations"]
    summary = json.loads((ibm / "summary.json").read_text(encoding="utf-8"))
    arms = ("lag_one", "full", "loo20", "prob20", "random20")
    transfer_rows = []
    for device in ("kingston", "pittsburgh", "fez"):
        for d in (7, 9, 11):
            cfg = configs[f"ibm_{device}/d{d}_r5"]
            gaps = cfg["snapshot_differences_pp"]
            ci = cfg["paired_snapshot_95_pp"]
            if ci is None:
                if device != "fez" or len(gaps) != 2:
                    raise ValueError("Expected two Fez basis-specific gaps")
                detail = f"({gaps[0]:+.3f},{gaps[1]:+.3f})"
            else:
                detail = f"[{ci[0]:+.3f},{ci[1]:+.3f}]"
            transfer_rows.append([
                device.title(), str(d), str(len(gaps)),
                *(f"{cfg['error_percent'][key]:.3f}" for key in arms),
                f"{cfg['sparse_minus_full_pp']:+.3f}", detail,
            ])
    for label, field in (("Configuration mean", "primary_nine"),
                         ("Pooled decisions", "pooled_chain_decisions")):
        item = summary[field]
        transfer_rows.append([label, "", "", *(f"{item[key]:.4f}" for key in arms),
                              f"{item['gap_pp']:+.4f}", ""])
    tables["S15"] = (
        "Fixed-budget decoding on 53 IBM jobs. Rates in percent, sparse minus full in percentage points.",
        "tab:ibm_transfer",
        ["Processor", "d", "Jobs", "Lag one", "Full", "Sparse", "Prob.", "Random",
         "Gap (pp)", "95% interval or (X,Z)"],
        transfer_rows,
    )

    # Table S16: Summary of matched Google logical decoding contrasts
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
    rows_s16 = []
    for ds_lbl, arm_lbl, st in google_entries:
        rows_s16.append([
            ds_lbl,
            arm_lbl,
            f"{st['delta_pp']:+.3f}",
            f"[{st['boot_ci95_pp'][0]:+.3f}, {st['boot_ci95_pp'][1]:+.3f}]",
            f"{st['boot_p_two']:.4f}",
            f"{st['mcnemar_z']:+.2f}",
        ])
    tables["S16"] = (
        "Summary of matched Google logical decoding contrasts (500- and 512-shot contiguous block bootstraps).",
        "tab:supp_hardware_summary",
        ["Dataset (held-out shots)", "Contrast / arm", "Delta (pp)", "Block 95% CI", "p_boot", "z_McN"],
        rows_s16,
    )

    # Deployment policies on common detector records.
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
        tables["S3"] = (
            "Relative excess over each oracle in percent. M is Markov, S selects a law, "
            "Mix averages laws. R is repetition, Z is rotated surface memory. "
            "Circuit rows use background rate 0.002.",
            "tab:distance_policies",
            ["Code", "Condition", "A M", "A S", "A Mix", "B M", "B S", "B Mix"],
            rows,
        )
    return dict(sorted(tables.items(), key=lambda kv: int(kv[0][1:])))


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
