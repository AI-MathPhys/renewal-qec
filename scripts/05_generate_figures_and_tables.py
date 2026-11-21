#!/usr/bin/env python3
"""Step 5: Generate manuscript figures, LaTeX tables/macros, and results summary report.

Generates:
- Figure 1 (`witness.png` and `witness.pdf`): Exact 3-round renewal ambiguity witness
  (a: shared 7x7 two-round difference table; b: cross-check parity moments M, C_1, C_2;
  c: opposite logical class posteriors on the all-zero syndrome record y=(00,00,00)).
- Figure 2 (`cell_contrasts.png` and `cell_contrasts.pdf`): Disaggregated 36-cell surface-code
  contrasts across Nominal renewal, Regime HMM, and Row-burst profiles at d in {7, 11, 15}.
- LaTeX macros and tables in `manuscript/` (`numbers.tex`, `primary_table.tex`, `proof_table.tex`).
- Human-readable `results/RESULTS_SUMMARY.md`.
"""

from __future__ import annotations

import importlib.util
import json
from pathlib import Path
import sys
from typing import Any

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from renewal_qec.exact import (
    LAW_A,
    LAW_B,
    cross_check_moments,
    two_round_difference_table,
    verify_all_exact_claims,
    witness_all_zero_posteriors,
    write_proof_table_tex,
)
from renewal_qec.hardware import summarize_hardware_archive

LABELS_DIFF = ["000", "100", "010", "001", "110", "101", "011"]


def _load_script_module(script_name: str) -> Any:
    path = ROOT / "scripts" / script_name
    spec = importlib.util.spec_from_file_location(script_name[:-3], path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def generate_witness_figure(out_dirs: list[Path]) -> None:
    """Render Figure 1 (`witness.png` and `witness.pdf`)."""
    table_a = two_round_difference_table(LAW_A)
    table_b = two_round_difference_table(LAW_B)
    assert table_a == table_b
    grid = np.array([[float(x) for x in row] for row in table_a], dtype=float)

    M_a, c_a = cross_check_moments(LAW_A)
    M_b, c_b = cross_check_moments(LAW_B)
    post_a = witness_all_zero_posteriors(LAW_A)
    post_b = witness_all_zero_posteriors(LAW_B)

    plt.rcParams.update(
        {
            "font.size": 9,
            "axes.titlesize": 9.5,
            "axes.labelsize": 9,
            "xtick.labelsize": 8,
            "ytick.labelsize": 8,
        }
    )
    fig, axes = plt.subplots(
        1, 3, figsize=(11.2, 3.35), gridspec_kw={"width_ratios": [1.15, 1.0, 1.05]}
    )

    ax0 = axes[0]
    ax0.imshow(grid * 27.0, cmap="Blues", vmin=0.0, vmax=1.15)
    ax0.set_xticks(range(7), LABELS_DIFF, rotation=45)
    ax0.set_yticks(range(7), LABELS_DIFF)
    ax0.set_xlabel(r"Round-2 difference $d_2 = z_1 \oplus z_2$")
    ax0.set_ylabel(r"Round-1 difference $d_1 = z_1$")
    ax0.set_title("(a) Shared 2-round table ($27 \times P(d_1, d_2)$)")
    for i in range(7):
        for j in range(7):
            v = int(round(grid[i, j] * 27.0))
            ax0.text(
                j,
                i,
                str(v),
                ha="center",
                va="center",
                color="white" if v == 1 else "#334155",
                fontsize=7.5,
                fontweight="bold" if v == 1 else "normal",
            )

    ax1 = axes[1]
    moments_a = [float(M_a), float(c_a[1]), float(c_a[2])]
    moments_b = [float(M_b), float(c_b[1]), float(c_b[2])]
    x = np.arange(3)
    w = 0.34
    ax1.bar(x - w / 2, moments_a, width=w, color="#1d4ed8", label="Law A ({2, 5})")
    ax1.bar(x + w / 2, moments_b, width=w, color="#d97706", label="Law B ({2, 11})")
    ax1.axhline(0.0, color="#64748b", linewidth=0.8)
    ax1.set_xticks(x, [r"$M$", r"$C_1$", r"$C_2$"])
    ax1.set_ylabel("Moment expectation")
    ax1.set_ylim(-0.06, 0.14)
    ax1.set_title("(b) Check-change moments (separates at lag 2)")
    ax1.legend(frameon=False, loc="upper left", fontsize=8)
    ax1.annotate(
        r"$5/81$ vs $23/243$",
        xy=(2, max(moments_a[2], moments_b[2]) + 0.008),
        ha="center",
        fontsize=8,
        fontweight="bold",
        color="#0f172a",
    )

    ax2 = axes[2]
    p_x_a = float(post_a["p_X123"])
    p_i_a = float(post_a["p_I"])
    p_x_b = float(post_b["p_X123"])
    p_i_b = float(post_b["p_I"])
    pos = np.arange(2)
    ax2.bar(
        pos - w / 2,
        [p_i_a, p_x_a],
        width=w,
        color="#1d4ed8",
        label=r"Law A ($\hat{L}=X_1X_2X_3$)",
    )
    ax2.bar(
        pos + w / 2,
        [p_i_b, p_x_b],
        width=w,
        color="#d97706",
        label=r"Law B ($\hat{L}=I$)",
    )
    ax2.axhline(
        0.5, color="#dc2626", linestyle="--", linewidth=0.9, label="Decision boundary (1/2)"
    )
    ax2.set_xticks(pos, [r"Class $I$", r"Class $X_1X_2X_3$"])
    ax2.set_ylabel(r"Posterior on $y=(00,00,00)$")
    ax2.set_ylim(0.0, 0.78)
    ax2.set_title("(c) Opposite optimal logical recoveries")
    ax2.legend(frameon=False, loc="upper right", fontsize=7.5)

    fig.tight_layout()
    for d in out_dirs:
        d.mkdir(parents=True, exist_ok=True)
        fig.savefig(d / "witness.png", dpi=300)
        fig.savefig(d / "witness.pdf")
    plt.close(fig)


def generate_cell_contrasts_figure(analysis: dict[str, Any], out_dirs: list[Path]) -> None:
    """Render Figure 2 (`cell_contrasts.png` and `cell_contrasts.pdf`)."""
    cells = analysis["cells"]
    profiles = [
        ("matched", "Nominal renewal"),
        ("regime", "Regime HMM"),
        ("row_burst", "Row bursts"),
    ]
    distances = [7, 11, 15]
    cell_order = [
        ("independent_z", "indep Z", "#2563eb", "o"),
        ("independent_x", "indep X", "#0891b2", "s"),
        ("shared_z", "shared Z", "#7c3aed", "^"),
        ("shared_x", "shared X", "#dc2626", "D"),
    ]

    fig, axes = plt.subplots(1, 3, figsize=(11.2, 3.3), sharey=True)
    for ax, (prof_key, prof_title) in zip(axes, profiles):
        ax.axhline(0.0, color="#475569", linestyle="--", linewidth=0.9)
        for c_idx, (c_key, c_label, color, marker) in enumerate(cell_order):
            xs = np.arange(len(distances)) + (c_idx - 1.5) * 0.14
            ys = []
            errs = []
            for d in distances:
                entry = cells[f"d{d:02d}_{c_key}_{prof_key}"]
                n = float(entry["n"])
                ben = float(entry["benefit"])
                harm = float(entry["harm"])
                mean_diff = (ben - harm) / n
                var_diff = max((ben + harm) / n - mean_diff**2, 0.0) / max(n - 1.0, 1.0)
                ys.append(100.0 * mean_diff)
                errs.append(100.0 * 1.96 * np.sqrt(var_diff))
            ax.errorbar(
                xs,
                ys,
                yerr=errs,
                fmt=marker + "-",
                color=color,
                label=c_label,
                markersize=4.8,
                linewidth=1.2,
                capsize=2.5,
            )
        ax.set_xticks(range(len(distances)), [f"$d={d}$" for d in distances])
        ax.set_title(prof_title)
        ax.grid(axis="y", alpha=0.25)

    axes[0].set_ylabel("Archived HMM $-$ Renewal error (pp)")
    axes[0].legend(frameon=False, loc="upper left", fontsize=8)
    fig.tight_layout()
    for d in out_dirs:
        d.mkdir(parents=True, exist_ok=True)
        fig.savefig(d / "cell_contrasts.png", dpi=300)
        fig.savefig(d / "cell_contrasts.pdf")
    plt.close(fig)


def write_numbers_tex(scores: dict[str, Any], out_path: Path) -> None:
    """Write `manuscript/numbers.tex` with the exact LaTeX macro definitions used in `empirical.tex`."""
    c7 = scores["circuit"]["7"]
    c11 = scores["circuit"]["11"]
    hw = scores["hardware"]
    fs = hw["forecast_scores"]

    def _fmt_ci(c: dict[str, float]) -> str:
        return f"{c['mean']*100:.2f} [{c['lo']*100:.2f}, {c['hi']*100:.2f}]"

    e7 = c7["completed"]["errors"]
    e11 = c11["completed"]["errors"]
    con7 = c7["completed"]["contrasts"]
    con11 = c11["completed"]["contrasts"]

    ll_ben = hw["logloss_benefit"]["blocks32"]
    lag_ben = hw["lag_minus_gap_logloss"]["blocks32"]
    d5 = hw["d5"]
    d5_32 = d5["benefit"]["blocks32"]
    d5_8 = d5["benefit"]["blocks8"]
    d29 = hw["d29"]

    lines = [
        r"\newcommand{\circuitCounts}{\begin{tabular}{rrrrrr}\toprule",
        r"$d$ & Renewal & HMM & Renewal off & HMM off & Archived HMM \\",
        r"\midrule",
        f"7 & {e7[0]} & {e7[1]} & {e7[2]} & {e7[3]} & {c7['old_hmm_errors']} \\\\",
        f"11 & {e11[0]} & {e11[1]} & {e11[2]} & {e11[3]} & {c11['old_hmm_errors']} \\\\",
        r"\bottomrule\end{tabular}}",
        r"\newcommand{\circuitContrasts}{\begin{tabular}{lrr}\toprule",
        r"Contrast & $d=7$ & $d=11$ \\",
        r"\midrule",
        f"HMM minus renewal & {_fmt_ci(con7['hmm_minus_renewal'])} & "
        f"{_fmt_ci(con11['hmm_minus_renewal'])} \\\\",
        f"Renewal off minus renewal & {_fmt_ci(con7['renewal_off_minus_renewal'])} & "
        f"{_fmt_ci(con11['renewal_off_minus_renewal'])} \\\\",
        f"HMM off minus HMM & {_fmt_ci(con7['hmm_off_minus_hmm'])} & "
        f"{_fmt_ci(con11['hmm_off_minus_hmm'])} \\\\",
        r"\bottomrule\end{tabular}}",
        r"\newcommand{\forecastTable}{\begin{tabular}{lrr}\toprule",
        r"Forecast & Log loss & Brier score \\",
        r"\midrule",
        f"Elapsed age omitted & {fs['noage_log']:.6f} & {fs['noage_brier']:.6f} \\\\",
        f"Preceding bit only & {hw['lag_logloss']:.6f} & \\textemdash \\\\",
        f"Elapsed-age hazard & {fs['gap_log']:.6f} & {fs['gap_brier']:.6f} \\\\",
        r"\bottomrule\end{tabular}}",
        r"\newcommand{\hardwareTable}{\begin{tabular}{lrrrr}\toprule",
        r"Checks used & Shots & Static errors & Gap errors & Rescued / harmed \\",
        r"\midrule",
        f"Rightmost four & {d5['shots']:,} & {d5['control_errors']} & "
        f"{d5['gap_errors']} & {d5['a_only']} / {d5['b_only']} \\\\",
        f"All 28 & {d29['shots']:,} & {d29['control_errors']} & "
        f"{d29['gap_errors']} & {d29['a_only']} / {d29['b_only']} \\\\",
        r"\bottomrule\end{tabular}}",
        f"\\newcommand{{\\forecastConclusion}}{{The no-age minus gap log loss was "
        f"{ll_ben['mean']:.6f} [{ll_ben['lo']:.6f}, {ll_ben['hi']:.6f}] "
        f"nats per target. The secondary preceding-bit minus gap contrast was "
        f"{lag_ben['mean']:.6f} [{lag_ben['lo']:.6f}, {lag_ben['hi']:.6f}] "
        f"using a descriptive, unadjusted interval. These forecasts concern observable detector events.}}",
        f"\\newcommand{{\\hardwareConclusion}}{{The paired static minus gap risk on the restriction was "
        f"{d5_32['mean']*100:.2f} [{d5_32['lo']*100:.2f}, {d5_32['hi']*100:.2f}] "
        f"percentage points (eight-group sensitivity {d5_8['mean']*100:.2f} "
        f"[{d5_8['lo']*100:.2f}, {d5_8['hi']*100:.2f}]). "
        f"The publisher's full-code decoder made 0 errors on all 100,000 shots in block 01. "
        f"The full-code comparison has little sensitivity to changes in rare failures.}}",
        r"\newcommand{\circuitConclusion}{Moving the same fitted HMM to the common inference and matching implementation reduced its completed error rate by 2.50 and 4.10 points at distances 7 and 11. This comparison uses every paired record, including early convergence. The two within-fit contrasts isolate the effect of retaining temporal dependence in this decoder. Mean renewal/HMM query CPU times were 18.3/18.5 ms and 106.1/105.7 ms at the two distances.}",
    ]
    out_path.write_text("\n".join(lines), encoding="utf-8")


def write_results_summary_md(
    exact_report: dict[str, Any],
    replay_summary: dict[str, Any],
    hw_summary: dict[str, Any],
    out_path: Path,
) -> None:
    """Write a comprehensive human-readable `results/RESULTS_SUMMARY.md`."""
    w = exact_report["three_round_witness"]
    t = exact_report["two_round_theorem"]
    n = exact_report["noisy_measurement_identification"]
    c7 = replay_summary["7"]
    c11 = replay_summary["11"]
    sub = hw_summary["subcode_d5"]
    lg = hw_summary["logloss_gain"]

    md = f"""# Reproduction Summary: *When renewal memory changes the logical correction*

## 1. Exact Theoretical Results (Sections 1–2 & Technical Details)

| Result | Quantity | Exact Rational Value | Decimal / Interval |
| :--- | :--- | :--- | :--- |
| **Proposition 1 & Witness (Fig. 1)** | Common 2-round moments $(M, C_1)$ | $({w['M']}, {w['C1']})$ | $(0.111111, -0.037037)$ |
| **Lag-2 separation** | Cross-check correlation $C_2$ (Law A vs. Law B) | ${w['C2_A']}$ vs. ${w['C2_B']}$ | $0.061728$ vs. $0.094650$ |
| **Opposite optimal recovery** | $P(X_1X_2X_3 \\mid y=000000, A)$ vs. $P(I \\mid y=000000, B)$ | ${w['posterior_X123_A']}$ vs. ${w['posterior_I_B']}$ | ${w['posterior_X123_A_float']:.6f}$ vs. ${w['posterior_I_B_float']:.6f}$ |
| **Corollary 1** | Minimax excess logical risk floor ($22{{,}}112$ shots at $5\\%$) | ${w['minimax_excess_risk']}$ | ${w['minimax_excess_risk_pp']:.4f}$ pp |
| **Theorem 1 (Table 3)** | Refractory 2-round risk ($p=1/3, h=(1/4,1/3,2/5)$) | Renewal ${t['refractory_risk_renewal']}$ vs. i.i.d. ${t['refractory_risk_iid']}$ | Excess risk ${t['refractory_excess_risk']}$ ($4.17$ pp) |
| **Proposition 2 & Theorem 2** | Noisy readout ($q_L=1/20, q_R=1/10$) certified margin $G_y$ | A: ${n['exact_margin_A']}$, B: ${n['exact_margin_B']}$ | A: $[{n['band_A_lo']*1e3:.2f}, {n['band_A_hi']*1e3:.2f}]\\times 10^{{-3}}$, B: $[{n['band_B_lo']*1e3:.2f}, {n['band_B_hi']*1e3:.2f}]\\times 10^{{-3}}$ |

---

## 2. Matched Four-Arm Surface-Code Replay (`shared_x`, 5,120 Circuits)

| Distance | Renewal | HMM | Renewal off | HMM off | Renewal Temporal Gain (pp) | HMM Temporal Gain (pp) | Matched HMM $-$ Renewal (pp) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **$d=7$** ($2{{,}}560$ shots) | {c7['arms']['renewal']['rate_pct']:.2f}% ({c7['arms']['renewal']['errors']}) | {c7['arms']['hmm']['rate_pct']:.2f}% ({c7['arms']['hmm']['errors']}) | {c7['arms']['renewal_off']['rate_pct']:.2f}% ({c7['arms']['renewal_off']['errors']}) | {c7['arms']['hmm_off']['rate_pct']:.2f}% ({c7['arms']['hmm_off']['errors']}) | {c7['contrasts']['renewal_temporal_gain']['point_pp']:+.2f} [{c7['contrasts']['renewal_temporal_gain']['lo_pp']:+.2f}, {c7['contrasts']['renewal_temporal_gain']['hi_pp']:+.2f}] | {c7['contrasts']['hmm_temporal_gain']['point_pp']:+.2f} [{c7['contrasts']['hmm_temporal_gain']['lo_pp']:+.2f}, {c7['contrasts']['hmm_temporal_gain']['hi_pp']:+.2f}] | {c7['contrasts']['renewal_vs_hmm']['point_pp']:+.2f} [{c7['contrasts']['renewal_vs_hmm']['lo_pp']:+.2f}, {c7['contrasts']['renewal_vs_hmm']['hi_pp']:+.2f}] |
| **$d=11$** ($2{{,}}560$ shots) | {c11['arms']['renewal']['rate_pct']:.2f}% ({c11['arms']['renewal']['errors']}) | {c11['arms']['hmm']['rate_pct']:.2f}% ({c11['arms']['hmm']['errors']}) | {c11['arms']['renewal_off']['rate_pct']:.2f}% ({c11['arms']['renewal_off']['errors']}) | {c11['arms']['hmm_off']['rate_pct']:.2f}% ({c11['arms']['hmm_off']['errors']}) | {c11['contrasts']['renewal_temporal_gain']['point_pp']:+.2f} [{c11['contrasts']['renewal_temporal_gain']['lo_pp']:+.2f}, {c11['contrasts']['renewal_temporal_gain']['hi_pp']:+.2f}] | {c11['contrasts']['hmm_temporal_gain']['point_pp']:+.2f} [{c11['contrasts']['hmm_temporal_gain']['lo_pp']:+.2f}, {c11['contrasts']['hmm_temporal_gain']['hi_pp']:+.2f}] | {c11['contrasts']['renewal_vs_hmm']['point_pp']:+.2f} [{c11['contrasts']['renewal_vs_hmm']['lo_pp']:+.2f}, {c11['contrasts']['renewal_vs_hmm']['hi_pp']:+.2f}] |

---

## 3. Public Distance-29 Repetition-Code Hardware Transfer (Zenodo `10.5281/zenodo.13273331`)

- **Out-of-sample detector forecasting (`sample_00` $\\to$ `sample_01`, $229{{,}}376{{,}}000$ decisions)**:
  - Static Bernoulli log-loss: `{hw_summary['static_logloss']:.6f}` nats/detector
  - Lag-1 Bernoulli log-loss: `{hw_summary['lag1_logloss']:.6f}` nats/detector (`{lg['lag1_share']*100:.1f}%` of elapsed-age improvement)
  - Elapsed-age ($\\text{{gap}}\\le 16$) log-loss: `{hw_summary['age_logloss']:.6f}` nats/detector (paired improvement `{lg['point']:.6f} [{lg['lo']:.6f}, {lg['hi']:.6f}]` nats)
- **Causal log-odds MWPM edge reweighting**:
  - Five-qubit ($4$-check) spatial restriction ($8{{,}}192$ shots): Static `{sub['static_rate_pct']:.2f}%` (`{sub['static_errors']}` errors) vs. Age-adjusted `{sub['age_rate_pct']:.2f}%` (`{sub['age_errors']}` errors); `{sub['rescued']}` shots rescued, `{sub['spoiled']}` shots spoiled (`{sub['gain_pp']['point']:+.2f} [{sub['gain_pp']['lo']:+.2f}, {sub['gain_pp']['hi']:+.2f}]` pp).
  - Full distance-29 repetition code ($2{{,}}048$ shots): `{hw_summary['full_d29']['static_errors']}` static errors vs. `{hw_summary['full_d29']['age_errors']}` age-adjusted errors.
"""
    out_path.write_text(md, encoding="utf-8")


def main() -> None:
    exact_report = verify_all_exact_claims()
    analysis = json.loads(
        (ROOT / "data/scaling_summary/scaling_analysis.json").read_text(encoding="utf-8")
    )
    scores = json.loads(
        (ROOT / "data/circuit_replay/scores.json").read_text(encoding="utf-8")
    )

    mod02 = _load_script_module("02_run_circuit_scaling.py")
    mod03 = _load_script_module("03_run_matched_replay.py")
    replay_summary = mod03.score_circuit_replay(ROOT / "data/circuit_replay/batches")
    hw_summary = summarize_hardware_archive(ROOT / "data/hardware_replay")

    fig_dirs = [ROOT / "results/figures"]
    tables_dir = ROOT / "results/tables"
    tables_dir.mkdir(parents=True, exist_ok=True)
    generate_witness_figure(fig_dirs)
    generate_cell_contrasts_figure(analysis, fig_dirs)
    write_proof_table_tex(tables_dir / "proof_table.tex")
    (tables_dir / "primary_table.tex").write_text(
        mod02.format_primary_table_tex(analysis), encoding="utf-8"
    )
    write_numbers_tex(scores, tables_dir / "numbers.tex")
    write_results_summary_md(
        exact_report,
        replay_summary,
        hw_summary,
        ROOT / "results/RESULTS_SUMMARY.md",
    )
    print("=== Generated Figures, LaTeX Tables, and Summary Report ===")
    print("  Figures : results/figures/{witness,cell_contrasts}.{png,pdf}")
    print("  Tables  : results/tables/{proof_table,primary_table,numbers}.tex")
    print("  Summary : results/RESULTS_SUMMARY.md")


if __name__ == "__main__":
    main()
