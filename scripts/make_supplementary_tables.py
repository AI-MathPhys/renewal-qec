#!/usr/bin/env python3
"""Generate quantitative manuscript & supplementary tables directly from
``results/*.json`` and ``renewal_qec.exact``.

Outputs Markdown tables (and optional LaTeX ``.tex`` tables with ``--latex``)
covering the principal numerical tables in the manuscript:
  - Table S1: Multi-logical CSS & qLDPC code verification (12 canonical + 60 random)
  - Table S3: Noisy-readout calibration sample-complexity ladder
  - Table S4: 600-trial 64-bin MLE constrained vs. unconstrained boundary & Wald coverage
  - Table S5: Exact Bayesian vs. FastExchange logical-coset decoding ([[9, 1, 3]])
  - Table S6: Controlled 7/8-arm memory-length hierarchy (d = 3..11)
  - Table S7: Effective crossover sensitivity across FSS models & distance cutoffs
  - Table S9: Expanded 19-condition matched replay contrasts (Bonferroni-3 CIs)
  - Table S16: Experimental Willow hardware subgroup & block-length sensitivity
  - Table S18: Matched 2x2 factorial on 32,768 identical Willow shots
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

    # Table S1: Multi-logical CSS & qLDPC verification
    ml = json.loads((results_dir / "multilogical_css_qldpc.json").read_text())
    rows_s1 = []
    for c in ml["standard_codes"]:
        rows_s1.append([
            c["name"],
            f"{c['n']}",
            f"{c['k']}",
            f"{c['d_x']}",
            f"{c['rate']:.3f}",
            f"{c['N0']}/{c['N_lbar']}",
            f"{c['v_star']:.4f}",
        ])
    tables["S1"] = (
        "Canonical multi-logical CSS and quantum LDPC code verification (Theorem 2).",
        "tab:supp_multilogical_css",
        ["Code", "n", "k", "d_X", "Rate", "N_0/N_L", "v_*"],
        rows_s1,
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

    # Table S5: Exact Bayesian vs FastExchange on [[9,1,3]]
    ex = json.loads((results_dir / "exact_bayes_d3_validation.json").read_text())["part_a_exact_bayes_d3"]
    rows_s5 = []
    for cname, entry in ex["paired_16384_shots"].items():
        arms, dec = entry["arms"], entry["decomposition"]
        m1_b, fu_b = arms["markov_1"]["exact_bayes_pop_pct"], arms["full"]["exact_bayes_pop_pct"]
        m1_f, fu_f = arms["markov_1"]["fast_exchange_pct"], arms["full"]["fast_exchange_pct"]
        rows_s5.append([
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
    tables["S5"] = (
        "Exact Bayesian vs. FastExchange logical-coset decoding on [[9,1,3]] (16,384 paired shots).",
        "tab:supp_exact_bayes",
        ["Condition", "Bayes M1/Full", "Ratio", "FE M1/Full", "dBayes", "dFE", "FE-Bayes(pop)", "FE-Bayes(paired)", "FE share"],
        rows_s5,
    )

    # Table S6: Memory hierarchy summary (d=11)
    mh = json.loads((results_dir / "memory_hierarchy_summary.json").read_text())["regimes"]
    rows_s6 = []
    for rkey, reg in mh.items():
        d11 = reg["distances"]["11"]["error_rate_pct"]
        m1 = d11["markov_1"]["mean_pp"]
        rf = d11["renewal_fit"]["mean_pp"]
        hf = d11["hmm_fit"]["mean_pp"]
        ora = d11["oracle"]["mean_pp"]
        rows_s6.append([rkey, f"{m1:.2f}%", f"{rf:.2f}%", f"{hf:.2f}%", f"{ora:.2f}%", f"{m1 / max(rf, 1e-9):.2f}x"])
    tables["S6"] = (
        "Controlled memory-length hierarchy at d=11 (2,048 paired circuits per cell).",
        "tab:supp_memory_hierarchy",
        ["Regime", "Markov-1", "Renewal fit", "HMM fit", "Oracle", "M1/Ren."],
        rows_s6,
    )

    # Table S7: FSS crossover sensitivity
    fss = json.loads((results_dir / "threshold_fss_validation.json").read_text())["regimes"]
    rows_s7 = []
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
                rows_s7.append([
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
            rows_s7.append([
                rlbl,
                f"Lambda=1 ({tlbl})",
                f"{100*m1['p_th']:.2f}% [{100*m1['ci95_lo']:.2f}, {100*m1['ci95_hi']:.2f}]",
                "--",
                f"{100*fu['p_th']:.2f}% [{100*fu['ci95_lo']:.2f}, {100*fu['ci95_hi']:.2f}]",
                "--",
                f"{lr['unweighted_pt']:.2f} [{lr['unweighted_ci95'][0]:.2f}, {lr['unweighted_ci95'][1]:.2f}]",
            ])
    tables["S7"] = (
        "Sensitivity of the effective decoding crossover to finite-size scaling assumptions.",
        "tab:supp_fss",
        ["Regime", "Model (d)", "M1 (%)", "chi2/dof", "Full (%)", "chi2/dof", "Ratio (95% CI)"],
        rows_s7,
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

    # Table S16: Experimental hardware subgroup & bootstrap block-length sensitivity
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
    rows_s16 = []
    for lbl, s500, s1000 in hw_entries:
        rows_s16.append([
            lbl,
            f"{s500['delta_pp']:+.3f}",
            f"[{s500['boot_ci95_pp'][0]:+.3f}, {s500['boot_ci95_pp'][1]:+.3f}] (p={s500['boot_p_two']:.4f})",
            f"[{s1000['boot_ci95_pp'][0]:+.3f}, {s1000['boot_ci95_pp'][1]:+.3f}] (p={s1000['boot_p_two']:.4f})",
            f"{s500['mcnemar_z']:+.2f}",
        ])
    tables["S16"] = (
        "Sensitivity of pooled Willow hardware contrasts to subgroup and bootstrap block length (b=500 vs. b=1000).",
        "tab:supp_hw_factorial_boot",
        ["Pooled hardware contrast", "Delta (pp)", "b=500 95% CI (p)", "b=1000 95% CI (p)", "z_McN"],
        rows_s16,
    )

    # Table S18: Matched 2x2 factorial (32,768 identical Willow shots)
    fac = p3["factorial_2x2"]["pooled_contrasts_b512"]
    rows_s18 = []
    for ck, lbl in [
        ("A_minus_B_tls_in_pm", "A - B: Seq. rate tracking in MWPM"),
        ("A_minus_C_hyperedge_bp", "A - C: Static BP hyperedges (BM)"),
        ("C_minus_D_tls_in_bm", "C - D: Additional rate tracking after BP"),
        ("A_minus_D_combined", "A - D: Combined BP + rate tracking"),
    ]:
        c = fac[ck]
        rows_s18.append([
            lbl,
            f"{c['delta_pp']:+.3f}",
            f"[{c['boot_ci95_pp'][0]:+.3f}, {c['boot_ci95_pp'][1]:+.3f}]",
            f"{c['boot_p_two']:.4f}",
            f"{c['rescued']}/{c['spoiled']}",
        ])
    tables["S18"] = (
        "Matched 2x2 factorial contrasts on 32,768 identical 2024 Willow shots (b=512 block bootstrap).",
        "tab:supp_willow_joint",
        ["Contrast", "Delta (pp)", "95% CI (pp)", "p-value", "Resc./Spoil."],
        rows_s18,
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
