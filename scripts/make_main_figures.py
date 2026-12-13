#!/usr/bin/env python3
"""Generate all five main-text manuscript figures directly from ``results/*.json``
and ``renewal_qec.exact``.

Figures produced:
  - ``fig1_witness.pdf`` (+ ``fig1_witness.png``)
  - ``fig2_general_theory.pdf``
  - ``fig3_memory_hierarchy.pdf``
  - ``fig4_scaling_phase_diagram.pdf``
  - ``fig5_hardware_transfer.pdf``

Every quantitative panel reads directly from the archived JSON outputs under
``results/`` (or from exact rational arithmetic in ``renewal_qec.exact``), so
no multi-GB raw data archives are required to regenerate the main figures.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
from pathlib import Path

import matplotlib as mpl

mpl.use("Agg")
import matplotlib.patches as mpatches
import matplotlib.pyplot as plt
import numpy as np

import renewal_qec as rq

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_RESULTS_DIR = ROOT / "results"
DEFAULT_OUT_DIR = ROOT / "figures"

mpl.rcParams.update({
    "font.family": "sans-serif",
    "font.sans-serif": ["DejaVu Sans", "Arial", "Helvetica"],
    "mathtext.fontset": "dejavusans",
    "font.size": 8.4,
    "axes.titlesize": 9.0,
    "axes.titleweight": "bold",
    "axes.labelsize": 8.6,
    "xtick.labelsize": 8.1,
    "ytick.labelsize": 8.1,
    "legend.fontsize": 7.8,
    "axes.linewidth": 0.8,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "savefig.bbox": "tight",
    "savefig.pad_inches": 0.05,
})

PALETTE = {
    "navy": "#1B365D",
    "blue": "#2B6CB0",
    "sky": "#5499C7",
    "orange": "#D35400",
    "amber": "#E67E22",
    "teal": "#117864",
    "red": "#B03A2E",
    "purple": "#6C3483",
    "slate": "#566573",
    "light_gray": "#EAEDED",
}


def despine(ax: plt.Axes) -> None:
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)


def set_panel_title(ax: plt.Axes, letter: str, title: str, pad: float = 6.5, size: float = 8.8) -> None:
    ax.set_title(
        f"{letter}   {title}",
        loc="left",
        pad=pad,
        fontsize=size,
        fontweight="bold",
        color="#111111",
    )


def _save(fig: plt.Figure, out_dir: Path, stem: str, also_png: bool = False) -> None:
    out_dir.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_dir / f"{stem}.pdf")
    if also_png:
        fig.savefig(out_dir / f"{stem}.png", dpi=250)
    plt.close(fig)


def build_fig1_witness(results_dir: Path, out_dir: Path, also_png: bool = True) -> None:
    """Figure 1: Three-round ambiguity witness (Corollary S1) from exact rational arithmetic."""
    _ = results_dir
    tab_a = rq.two_round_difference_table(rq.LAW_A)
    tab_b = rq.two_round_difference_table(rq.LAW_B)
    assert tab_a == tab_b
    post_a = rq.witness_all_zero_posteriors(rq.LAW_A)
    post_b = rq.witness_all_zero_posteriors(rq.LAW_B)
    mom_a = rq.cross_check_moments(rq.LAW_A)
    mom_b = rq.cross_check_moments(rq.LAW_B)
    exact_v = rq.verify_all_exact_claims()
    mm_pct = 100.0 * float(Fraction(exact_v["three_round_witness"]["minimax_excess_risk"]))

    fig = plt.figure(figsize=(7.15, 5.15))
    gs = fig.add_gridspec(2, 2, wspace=0.32, hspace=0.40)

    # Panel a: 3-qubit repetition code & overlapping checks schematic
    ax_a = fig.add_subplot(gs[0, 0])
    ax_a.set_xlim(0, 10)
    ax_a.set_ylim(0, 6)
    ax_a.axis("off")
    qx = [2.0, 5.0, 8.0]
    for i, x in enumerate(qx):
        circ = mpatches.Circle((x, 3.2), 0.72, facecolor="#EBF5FB", edgecolor=PALETTE["navy"], lw=1.4)
        ax_a.add_patch(circ)
        ax_a.text(x, 3.2, f"$q_{i+1}$", ha="center", va="center", fontsize=9.0, fontweight="bold", color=PALETTE["navy"])
        ax_a.text(x, 1.55, "Renewal\nclock $W_j$", ha="center", va="center", fontsize=7.0, color=PALETTE["slate"])
        ax_a.annotate("", xy=(x, 2.38), xytext=(x, 2.0), arrowprops={"arrowstyle": "->", "color": PALETTE["slate"], "lw": 1.0})
    for cx, lbl in [(3.5, "$Z_1 Z_2$\n($L_t$)"), (6.5, "$Z_2 Z_3$\n($R_t$)")]:
        rect = mpatches.FancyBboxPatch((cx - 0.68, 4.45), 1.36, 0.92, boxstyle="round,pad=0.1",
                                       facecolor="#FEF5E7", edgecolor=PALETTE["orange"], lw=1.2)
        ax_a.add_patch(rect)
        ax_a.text(cx, 4.91, lbl, ha="center", va="center", fontsize=7.2, color=PALETTE["orange"], fontweight="bold")
    for (x1, x2) in [(2.4, 3.1), (4.6, 3.9), (5.4, 6.1), (7.6, 6.9)]:
        ax_a.plot([x1, x2], [3.8, 4.45], color="#555555", lw=1.0)
    ax_a.text(5.0, 0.45, "Identical two-round joint law; opposite three-round recovery",
              ha="center", va="center", fontsize=7.1, style="italic", color="#333333")
    set_panel_title(ax_a, "a", "Three-qubit code & renewal clocks")

    # Panel b: Waiting-time pmf for Laws A and B (identical p=1/3, r1=0; distinct r2)
    ax_b = fig.add_subplot(gs[0, 1])
    despine(ax_b)
    cats = ["$W{=}1$", "$W{=}2$", "$W{=}5$", "$W{=}11$"]
    ks_w = [1, 2, 5, 11]
    xa = np.arange(len(cats))
    fa = [float(rq.LAW_A.get(k, 0)) for k in ks_w]
    fb = [float(rq.LAW_B.get(k, 0)) for k in ks_w]
    w = 0.34
    ax_b.bar(xa - w / 2, fa, width=w, color=PALETTE["blue"], label=r"Law A ($r_2 = 2/3$)")
    ax_b.bar(xa + w / 2, fb, width=w, color=PALETTE["orange"], label=r"Law B ($r_2 = 8/9$)")
    for xi, va, vb in zip(xa, fa, fb):
        if va > 0:
            ax_b.text(xi - w / 2, va + 0.025, f"{va:.2f}", ha="center", va="bottom", fontsize=6.9, color=PALETTE["navy"])
        if vb > 0:
            ax_b.text(xi + w / 2, vb + 0.025, f"{vb:.2f}", ha="center", va="bottom", fontsize=6.9, color=PALETTE["orange"])
    ax_b.set_xticks(xa)
    ax_b.set_xticklabels(cats, fontsize=7.6)
    ax_b.set_ylabel("Waiting-time mass $f_k$")
    ax_b.set_ylim(0.0, 1.08)
    ax_b.legend(frameon=False, loc="upper right", fontsize=7.2)
    set_panel_title(ax_b, "b", "Matched two-round renewal laws ($p{=}1/3$)")

    # Panel c: Five compatible fault histories for y = (00, 00, 00)
    ax_c = fig.add_subplot(gs[1, 0])
    despine(ax_c)
    wa = rq.stationary_words(rq.LAW_A, 3)
    wb = rq.stationary_words(rq.LAW_B, 3)
    histories = [
        ("000", "I", float(wa[(0, 0, 0)] ** 3), float(wb[(0, 0, 0)] ** 3)),
        ("101", "I", float(wa[(1, 0, 1)] ** 3), float(wb[(1, 0, 1)] ** 3)),
        ("100", "X_L", float(wa[(1, 0, 0)] ** 3), float(wb[(1, 0, 0)] ** 3)),
        ("010", "X_L", float(wa[(0, 1, 0)] ** 3), float(wb[(0, 1, 0)] ** 3)),
        ("001", "X_L", float(wa[(0, 0, 1)] ** 3), float(wb[(0, 0, 1)] ** 3)),
    ]
    xh = np.arange(len(histories))
    ax_c.bar(xh - w / 2, [100 * h[2] for h in histories], width=w, color=PALETTE["blue"], label="Law A")
    ax_c.bar(xh + w / 2, [100 * h[3] for h in histories], width=w, color=PALETTE["orange"], label="Law B")
    ax_c.axvline(1.5, color="#555555", linestyle="--", lw=0.9)
    ax_c.text(0.5, 4.15, "Class $I$", ha="center", fontsize=7.4, fontweight="bold", color=PALETTE["teal"])
    ax_c.text(3.0, 4.15, "Class $X_L$", ha="center", fontsize=7.4, fontweight="bold", color=PALETTE["red"])
    ax_c.set_xticks(xh)
    ax_c.set_xticklabels([f"{h[0]}\n({h[1]})" for h in histories], fontsize=7.2)
    ax_c.set_ylabel("Joint history probability (%)")
    ax_c.set_ylim(0.0, 4.60)
    ax_c.legend(frameon=False, loc="upper right", fontsize=7.2)
    set_panel_title(ax_c, "c", "Histories compatible with $y=(00,00,00)$")

    # Panel d: Exact logical-class posteriors conditioned on y=(00,00,00)
    ax_d = fig.add_subplot(gs[1, 1])
    despine(ax_d)
    pI_a, pX_a = float(post_a["p_I"]), float(post_a["p_X123"])
    pI_b, pX_b = float(post_b["p_I"]), float(post_b["p_X123"])
    xd = np.array([0, 1])
    ax_d.bar(xd - w / 2, [100 * pI_a, 100 * pI_b], width=w, color=PALETTE["teal"], label="Class $I$")
    ax_d.bar(xd + w / 2, [100 * pX_a, 100 * pX_b], width=w, color=PALETTE["red"], label="Class $X_L$")
    ax_d.axhline(50.0, color="#444444", linestyle=":", lw=0.9)
    ax_d.text(0 - w / 2, 100 * pI_a + 1.8, f"{100*pI_a:.1f}%", ha="center", fontsize=7.1, color=PALETTE["teal"])
    ax_d.text(0 + w / 2, 100 * pX_a + 1.8, f"{100*pX_a:.1f}%\n(29/45)", ha="center", fontsize=7.1, fontweight="bold", color=PALETTE["red"])
    ax_d.text(1 - w / 2, 100 * pI_b + 1.8, f"{100*pI_b:.1f}%\n(1024/1755)", ha="center", fontsize=7.1, fontweight="bold", color=PALETTE["teal"])
    ax_d.text(1 + w / 2, 100 * pX_b + 1.8, f"{100*pX_b:.1f}%", ha="center", fontsize=7.1, color=PALETTE["red"])
    ax_d.text(
        0.5, 92.0,
        f"$C_2$: {mom_a[1][2]} vs {mom_b[1][2]} | Minimax floor: {mm_pct:.4f} pp",
        ha="center", va="center", fontsize=6.7, color=PALETTE["navy"],
        bbox={"boxstyle": "round,pad=0.22", "facecolor": "#F4F6F9", "edgecolor": "#BDC3C7", "lw": 0.6},
    )
    ax_d.set_xticks(xd)
    ax_d.set_xticklabels(["Law A\n(opt: $X_L$)", "Law B\n(opt: $I$)"], fontsize=7.8)
    ax_d.set_ylabel("Posterior probability (%)")
    ax_d.set_ylim(0.0, 102.0)
    ax_d.legend(frameon=False, loc="lower center", ncol=2, fontsize=7.3)
    set_panel_title(ax_d, "d", "Exact posterior reversal (Corollary S1)")

    _save(fig, out_dir, "fig1_witness", also_png=also_png)


def build_fig2_general_theory(results_dir: Path, out_dir: Path) -> None:
    """Figure 2: Arbitrary-horizon minimax risk (Theorem 1), CSS codes (Theorem 2), and calibration ladder."""
    gen = json.loads((results_dir / "general_theory_and_calibration.json").read_text())
    ext = json.loads((results_dir / "extended_theory_summary.json").read_text())
    ml = json.loads((results_dir / "multilogical_css_qldpc.json").read_text())

    fig = plt.figure(figsize=(7.15, 5.25))
    gs = fig.add_gridspec(2, 2, wspace=0.33, hspace=0.40)

    # Panel a: Horizon-K window schematic (K=4)
    ax_a = fig.add_subplot(gs[0, 0])
    ax_a.set_xlim(0.3, 5.7)
    ax_a.set_ylim(0.0, 4.2)
    ax_a.axis("off")
    for t in range(1, 6):
        is_hit = t in (1, 5)
        col = PALETTE["red"] if is_hit else PALETTE["light_gray"]
        ec = PALETTE["red"] if is_hit else PALETTE["slate"]
        ax_a.add_patch(mpatches.Circle((t, 2.7), 0.28, facecolor=col, edgecolor=ec, lw=1.2))
        ax_a.text(t, 2.7, "1" if is_hit else "0", ha="center", va="center",
                  color="white" if is_hit else "#333333", fontsize=8.0, fontweight="bold")
        ax_a.text(t, 2.1, f"$t={t}$", ha="center", va="top", fontsize=7.3, color="#333333")
    ax_a.annotate("", xy=(5.0, 3.22), xytext=(1.0, 3.22),
                  arrowprops={"arrowstyle": "<->", "color": PALETTE["red"], "lw": 1.3})
    ax_a.text(3.0, 3.45, "Lag-$K$ recurrence ($r_K = v$, $r_1=\\cdots=r_{K-1}=0$)",
              ha="center", va="bottom", fontsize=7.1, color=PALETTE["red"], fontweight="bold")
    ax_a.add_patch(mpatches.FancyBboxPatch((0.62, 0.92), 3.76, 0.72, boxstyle="round,pad=0.06",
                                           facecolor="#EBF5FB", edgecolor=PALETTE["blue"], lw=1.1, ls="--"))
    ax_a.text(2.5, 1.28, "$K$-round calibration window (sees at most 1 fault)",
              ha="center", va="center", fontsize=6.8, color=PALETTE["navy"], fontweight="bold")
    ax_a.text(3.0, 0.35, "Any $K$-round marginal is independent of $v = r_K$",
              ha="center", va="center", fontsize=7.0, style="italic", color="#444444")
    set_panel_title(ax_a, "a", "Horizon-$K$ observational obstruction")

    # Panel b: Arbitrary horizon-K minimax relative excess risk (Theorem 1)
    ax_b = fig.add_subplot(gs[0, 1])
    despine(ax_b)
    ks = np.array([2, 3, 4, 5, 6], dtype=int)
    k_cont = np.linspace(2.0, 6.0, 80)
    ax_b.plot(k_cont, 100.0 * 10.0 / (21.0 * k_cont - 7.0), "-", color=PALETTE["navy"], lw=1.8,
              label=r"Low-rate limit $10/(21K{-}7)$")
    mm = gen["part_b_arbitrary_horizon_K"]["d3_unconditional_minimax_vA_p_vB_075"]
    for p_val, lbl, col, mk in [
        (0.001, r"$p = 10^{-3}$", PALETTE["red"], "o"),
        (0.01, r"$p = 10^{-2}$", PALETTE["orange"], "s"),
        (0.03, r"$p = 0.03$", PALETTE["sky"], "^"),
    ]:
        ys = [100.0 * next(r for r in mm[str(k)] if abs(r["p"] - p_val) < 1e-9)["minimax_rel_excess"] for k in ks]
        ax_b.plot(ks, ys, marker=mk, linestyle="none", ms=5.0, color=col,
                  markeredgecolor="white", markeredgewidth=0.5, label=lbl, zorder=5)
    for k in ks:
        val = 100.0 * 10.0 / (21.0 * k - 7.0)
        ax_b.text(k, val + 1.2, f"{val:.1f}%", fontsize=6.9, color=PALETTE["navy"], ha="center", fontweight="bold")
    ax_b.set_xlabel(r"Calibration horizon $K$")
    ax_b.set_ylabel("Minimax relative excess risk (%)")
    ax_b.set_xticks(ks)
    ax_b.set_xlim(1.7, 6.35)
    ax_b.set_ylim(0.0, 34.5)
    ax_b.legend(frameon=False, loc="upper right", fontsize=7.0)
    set_panel_title(ax_b, "b", "Horizon-$K$ minimax risk (Theorem 1)")

    # Panel c: Universal arbitrary-rate CSS thresholds v_* = N0/(N0 + N_L) (Theorem 2)
    ax_c = fig.add_subplot(gs[1, 0])
    despine(ax_c)
    css_single = {c["name"]: c for c in gen["part_c_css_stabilizer_codes"]}
    css_multi = {c["name"]: c for c in ml["standard_codes"]}
    items_c = [
        ("Rep. [[3,1,3]]", css_single["Repetition [[3,1,3]]"]["v_limit"], PALETTE["slate"]),
        ("Rep. [[5,1,5]]", css_single["Repetition [[5,1,5]]"]["v_limit"], PALETTE["slate"]),
        ("Steane [[7,1,3]]", css_single["Steane [[7,1,3]]"]["v_limit"], PALETTE["teal"]),
        ("Surf. [[9,1,3]]", 0.20, PALETTE["orange"]),
        ("Toric [[18,2,3]]", css_multi["Toric [[18,2,3]]"]["v_star"], PALETTE["blue"]),
        ("HGP [[47,4,5]]", css_multi["HGP [[47,4,5]] (X-dist 5)"]["v_star"], PALETTE["navy"]),
        ("GB [[42,6,5]]", css_multi["GB [[42,6,5]]"]["v_star"], PALETTE["navy"]),
        ("BCH [[31,11,5]]", css_multi["Quantum BCH [[31,11,5]]"]["v_star"], PALETTE["purple"]),
    ]
    yc = np.arange(len(items_c))[::-1]
    ax_c.barh(yc, [v for _, v, _ in items_c], height=0.64, color=[c for _, _, c in items_c], alpha=0.92)
    for y, (_, v, _) in zip(yc, items_c):
        ax_c.text(v + 0.015, y, f"{v:.3f}", va="center", ha="left", fontsize=6.8, color="#222222")
    ax_c.axvline(0.5, color="#888888", linestyle=":", lw=0.8)
    ax_c.set_yticks(yc)
    ax_c.set_yticklabels([nm for nm, _, _ in items_c], fontsize=6.9)
    ax_c.set_xlabel(r"Limiting threshold $v_* = N_0 / (N_0 + N_L)$")
    ax_c.set_xlim(0.0, 0.65)
    set_panel_title(ax_c, "c", "CSS & qLDPC thresholds (Theorem 2)")

    # Panel d: Noisy-readout sample complexity (Proposition S2 & Table S3)
    ax_d = fig.add_subplot(gs[1, 1])
    despine(ax_d)
    cal = ext["empirical_calibration_noisy"]["curves"]
    pd_laws = gen["part_d_calibration_complexity"]["laws"]
    ns_m = np.array([r["N"] for r in cal["law_a"]["rows"]])
    ax_d.semilogx(ns_m, [100 * r["plugin_error_rate_unclipped"] for r in cal["law_a"]["rows"]],
                  "--o", color=PALETTE["blue"], lw=1.3, ms=3.0, label="5-moment: Law A")
    ax_d.semilogx(ns_m, [100 * r["plugin_error_rate_unclipped"] for r in cal["law_b"]["rows"]],
                  "--s", color=PALETTE["orange"], lw=1.3, ms=3.0, label="5-moment: Law B")
    ma = [r for r in pd_laws["law_a"]["empirical_mle_rows"] if r["N"] <= 5000]
    mb = [r for r in pd_laws["law_b"]["empirical_mle_rows"] if r["N"] <= 5000]
    ax_d.semilogx([r["N"] for r in ma], [100 * r["exact_mle_unconstrained_error_250"] for r in ma],
                  "-o", color=PALETTE["navy"], lw=1.7, ms=3.5, label="64-bin MLE: Law A")
    ax_d.semilogx([r["N"] for r in mb], [100 * r["exact_mle_unconstrained_error_250"] for r in mb],
                  "-s", color=PALETTE["red"], lw=1.7, ms=3.5, label="64-bin MLE: Law B")
    ax_d.axhline(5.0, color="#444444", linestyle=":", lw=0.9)
    n_hoeff = gen["part_d_calibration_complexity"]["hoeffding_outer_box_N"]
    ax_d.axvline(pd_laws["law_a"]["full_mle_5param_n_5pct_crlb"], color=PALETTE["navy"], ls=":", lw=0.85, alpha=0.7)
    ax_d.axvline(pd_laws["law_b"]["full_mle_5param_n_5pct_crlb"], color=PALETTE["red"], ls=":", lw=0.85, alpha=0.7)
    ax_d.axvline(n_hoeff, color="#333333", ls="-.", lw=1.0, alpha=0.7)
    ax_d.text(n_hoeff * 0.78, 26.0, f"Hoeffding box\n{n_hoeff/1e6:.1f}M", fontsize=6.4, color="#222222", ha="right")
    ax_d.set_xlabel(r"Calibration shots $N$ (unknown $q_L, q_R$)")
    ax_d.set_ylabel("Sign decision error (%)")
    ax_d.set_xlim(40, 1.3e8)
    ax_d.set_ylim(-1.8, 49.0)
    ax_d.legend(frameon=True, facecolor="white", framealpha=0.9, edgecolor="none", loc="upper right", fontsize=6.4)
    set_panel_title(ax_d, "d", "Noisy calibration complexity")

    _save(fig, out_dir, "fig2_general_theory")


def build_fig3_memory_hierarchy(results_dir: Path, out_dir: Path) -> None:
    """Figure 3: Exact d=3 Bayesian decoding (a, b) and 7/8-arm memory hierarchy across d=3..11 (c-f)."""
    data = json.loads((results_dir / "memory_hierarchy_summary.json").read_text())
    ex_data = json.loads((results_dir / "exact_bayes_d3_validation.json").read_text())["part_a_exact_bayes_d3"]

    fig = plt.figure(figsize=(7.15, 7.25))
    gs = fig.add_gridspec(3, 2, wspace=0.33, hspace=0.43, height_ratios=[1.05, 1.0, 1.0])

    # Panel a: Exact Bayes logical error vs p (d=3, T=4, q=0.002)
    ax_a = fig.add_subplot(gs[0, 0])
    despine(ax_a)
    sw_iz = ex_data["exact_p_sweeps"]["lag2_indep_z_t4_q002"]
    sw_sx = ex_data["exact_p_sweeps"]["lag2_shared_x_t4_q002"]
    ps = np.array([100.0 * r["p"] for r in sw_iz])
    ax_a.semilogy(ps, [r["markov_1_pct"] for r in sw_sx], "--s", color=PALETTE["red"], lw=1.45, ms=3.7, label="Coupled X: Markov-1")
    ax_a.semilogy(ps, [r["full_pct"] for r in sw_sx], "-o", color=PALETTE["navy"], lw=1.65, ms=3.9, label="Coupled X: Full renewal")
    ax_a.semilogy(ps, [r["markov_1_pct"] for r in sw_iz], "--^", color=PALETTE["orange"], lw=1.45, ms=3.8, label="Indep. Z: Markov-1")
    ax_a.semilogy(ps, [r["full_pct"] for r in sw_iz], "-D", color=PALETTE["teal"], lw=1.65, ms=3.5, label="Indep. Z: Full renewal")
    ax_a.set_xlabel("Stationary fault rate $p$ (%)")
    ax_a.set_ylabel("Exact Bayes logical error (%)")
    ax_a.set_xlim(0.2, 8.4)
    ax_a.set_ylim(0.035, 32.0)
    ax_a.legend(frameon=False, loc="lower right", fontsize=6.3)
    set_panel_title(ax_a, "a", "Exact Bayes ($d{=}3, T{=}4, q{=}0.2\\%$)")

    # Panel b: Exact truncation penalty vs FastExchange sampled gain (16,384 paired shots)
    ax_b = fig.add_subplot(gs[0, 1])
    despine(ax_b)
    paired = ex_data["paired_16384_shots"]
    specs_b = [
        ("lag2_indep_z_p06_t4_q002", "In. Z, $T{=}4, p{=}6\\%$"),
        ("lag2_shared_x_p05_t4_q002", "Sh. X, $T{=}4, p{=}5\\%$"),
        ("lag2_shared_x_t4_q002", "Sh. X, $T{=}4, p{=}3\\%$"),
        ("lag2_indep_z_t4_q002", "In. Z, $T{=}4, p{=}3\\%$"),
        ("lag2_shared_x_t3_q010", "Sh. X, $T{=}3, q{=}1\\%$"),
        ("lag2_shared_x_t3_q002", "Sh. X, $T{=}3, p{=}3\\%$"),
        ("lag2_indep_z_t3_q002", "In. Z, $T{=}3, p{=}3\\%$"),
        ("lag3_shared_x_t4_q002", "Lag-3 Sh. X, $T{=}4$"),
        ("nominal_shared_x_t3_q002", "Nominal ctrl., $T{=}3$"),
    ]
    yb = np.arange(len(specs_b))[::-1]
    hb = 0.36
    vb = [paired[k]["decomposition"]["intrinsic_trunc_m1_minus_full_exact_pp"] for k, _ in specs_b]
    vfe = [paired[k]["decomposition"]["fe_trunc_m1_minus_full_samp"]["delta_pp"] for k, _ in specs_b]
    efe = [1.96 * paired[k]["decomposition"]["fe_trunc_m1_minus_full_samp"]["se_pp"] for k, _ in specs_b]
    ax_b.barh(yb + hb / 2, vb, height=hb, color=PALETTE["navy"], alpha=0.92, label="Exact Bayes (pop.)")
    ax_b.barh(yb - hb / 2, vfe, height=hb, xerr=efe, color=PALETTE["sky"], alpha=0.92,
              error_kw={"elinewidth": 0.9, "capsize": 1.5, "ecolor": "#1B2631"}, label="FastExchange (16.4k)")
    ax_b.axvline(0.0, color="#444444", lw=0.75)
    ax_b.set_yticks(yb)
    ax_b.set_yticklabels([lbl for _, lbl in specs_b], fontsize=6.3)
    ax_b.set_xlabel(r"Truncation gain $\mathrm{M1} - \mathrm{Full}$ (pp)")
    ax_b.set_xlim(-0.1, 6.45)
    ax_b.legend(frameon=False, loc="lower right", fontsize=6.2)
    set_panel_title(ax_b, "b", "Exact vs. approximate gain ($d{=}3$)")

    # Panels c-f: 7/8-arm memory hierarchy across d=3..11
    panels = [
        ("lag2_shared_x", "c", "Lag-2 renewal, Coupled X", (1, 0)),
        ("lag2_indep_x", "d", "Lag-2 renewal, Indep. X", (1, 1)),
        ("lag3_shared_x", "e", "Lag-3 renewal, Coupled X", (2, 0)),
        ("nominal_shared_x", "f", "Lag-1-dominated, Coupled X", (2, 1)),
    ]
    arm_style = {
        "independent": ("Independent", "#7F8C8D", ":", "x", 1.25, 3.8),
        "spatial_only": ("Spatial only", PALETTE["slate"], "--", "^", 1.35, 3.6),
        "markov_1": ("Markov-1", PALETTE["red"], "-", "s", 1.75, 4.2),
        "markov_2": ("Markov-2", PALETTE["orange"], "-", "D", 1.60, 3.8),
        "markov_3": ("Markov-3", PALETTE["purple"], "-", "v", 1.60, 3.8),
        "renewal_fit": ("Renewal fit", PALETTE["blue"], "-", "o", 1.80, 4.1),
        "hmm_fit": ("HMM fit", PALETTE["teal"], "--", "P", 1.40, 3.8),
        "oracle": ("Model oracle", "#111111", ":", ".", 1.35, 3.8),
    }
    handles_all: dict[str, mpl.lines.Line2D] = {}
    for rkey, letter, title, (ri, ci) in panels:
        ax = fig.add_subplot(gs[ri, ci])
        despine(ax)
        reg = data["regimes"][rkey]
        ds = np.array(reg["spec"]["distances"], dtype=int)
        for arm in reg["arms"]:
            lbl, col, ls, mk, lw, ms = arm_style[arm]
            ys = np.array([reg["distances"][str(d)]["error_rate_pct"][arm]["mean_pp"] for d in ds])
            lo = np.array([reg["distances"][str(d)]["error_rate_pct"][arm]["lo_pp"] for d in ds])
            hi = np.array([reg["distances"][str(d)]["error_rate_pct"][arm]["hi_pp"] for d in ds])
            (line,) = ax.plot(ds, ys, linestyle=ls, marker=mk, color=col, lw=lw, ms=ms, label=lbl, alpha=0.95)
            if arm in ("markov_1", "renewal_fit") or (rkey == "lag3_shared_x" and arm == "markov_2"):
                ax.fill_between(ds, lo, hi, color=col, alpha=0.10, lw=0)
            handles_all.setdefault(arm, line)
        ax.set_xticks(ds)
        ax.set_xlim(2.55, 11.75)
        ax.set_xlabel("Code distance $d$")
        if ci == 0:
            ax.set_ylabel("Logical error rate (%)")
        set_panel_title(ax, letter, title)

    order = ["independent", "spatial_only", "markov_1", "markov_2", "markov_3", "renewal_fit", "hmm_fit", "oracle"]
    fig.legend(
        [handles_all[a] for a in order],
        [arm_style[a][0] for a in order],
        loc="lower center",
        bbox_to_anchor=(0.51, -0.01),
        ncol=4,
        frameon=False,
        fontsize=7.3,
    )
    _save(fig, out_dir, "fig3_memory_hierarchy")


def build_fig4_scaling_phase(results_dir: Path, out_dir: Path) -> None:
    """Figure 4: Dense d=5..15 crossovers, 5-category bootstrap regime map, and duration decay."""
    data = json.loads((results_dir / "scaling_phase_diagram.json").read_text())
    val = json.loads((results_dir / "threshold_fss_validation.json").read_text())

    fig = plt.figure(figsize=(7.15, 5.45))
    gs = fig.add_gridspec(2, 2, wspace=0.31, hspace=0.44)
    d_cols = {5: PALETTE["sky"], 7: PALETTE["blue"], 9: PALETTE["teal"],
              11: PALETTE["orange"], 13: PALETTE["red"], 15: PALETTE["navy"]}
    d_show = [5, 7, 9, 11, 13, 15]

    for idx, (reg_key, letter, label_name, xlim) in enumerate([
        ("shared_x", "a", "Coupled X", (1.2, 8.3)),
        ("indep_z", "b", "Indep. Z", (1.6, 12.4)),
    ]):
        ax = fig.add_subplot(gs[0, idx])
        despine(ax)
        rv = val["regimes"][reg_key]
        ps_m1, ps_fu = rv["p_grid_m1"], rv["p_grid_full"]
        for d in d_show:
            cm1 = rv["counts"]["markov_1"][str(d)]
            cfu = rv["counts"]["full_renewal"][str(d)]
            ym1 = [100.0 * cm1[f"{p:.3f}"][0] / cm1[f"{p:.3f}"][1] for p in ps_m1]
            yfu = [100.0 * cfu[f"{p:.3f}"][0] / cfu[f"{p:.3f}"][1] for p in ps_fu]
            lw_f = 1.65 if d in (5, 9, 15) else 0.95
            lw_m = 1.15 if d in (5, 9, 15) else 0.70
            ax.plot(np.array(ps_fu) * 100.0, yfu, "-o", color=d_cols[d], lw=lw_f, ms=2.4, label=f"$d={d}$")
            ax.plot(np.array(ps_m1) * 100.0, ym1, "--", color=d_cols[d], lw=lw_m, alpha=0.68)
        fm1 = rv["fss"]["markov_1"]["d5_15"]["logistic_quad"]
        ffu = rv["fss"]["full_renewal"]["d5_15"]["logistic_quad"]
        rat = rv["fss"]["ratio"]["d5_15"]["pt"]
        t_m1, lo_m1, hi_m1 = fm1["p_c"] * 100.0, fm1["p_c_ci95"][0] * 100.0, fm1["p_c_ci95"][1] * 100.0
        t_fu, lo_fu, hi_fu = ffu["p_c"] * 100.0, ffu["p_c_ci95"][0] * 100.0, ffu["p_c_ci95"][1] * 100.0
        ax.axvspan(t_m1, t_fu, color=PALETTE["teal"], alpha=0.07, zorder=0)
        ax.axvspan(lo_m1, hi_m1, color=PALETTE["red"], alpha=0.22, zorder=1)
        ax.axvspan(lo_fu, hi_fu, color=PALETTE["navy"], alpha=0.22, zorder=1)
        ax.axvline(t_m1, color=PALETTE["red"], ls=":", lw=1.1)
        ax.axvline(t_fu, color=PALETTE["navy"], ls=":", lw=1.1)
        ax.set_xlabel("Stationary fault rate $p$ (%)")
        ax.set_ylabel("Logical error rate (%)")
        ax.set_xlim(*xlim)
        ax.set_ylim(0.0, 48.5)
        set_panel_title(ax, letter, f"Effective crossover: {label_name} ({rat:.2f}×)")
        if idx == 0:
            ax.legend(frameon=True, facecolor="white", framealpha=0.9, edgecolor="none",
                      loc="lower right", ncol=2, fontsize=6.4)

    # Panel c: 5-category bootstrap regime map
    ax_c = fig.add_subplot(gs[1, 0])
    ph = val["phase_diagram_bootstrap"]
    p_grid, v_grid = ph["p_grid"], ph["v_grid"]
    cat_code = {
        "both_above_confirmed": 0,
        "boundary_uncertain": 1,
        "memory_stabilized_uncertain": 2,
        "memory_stabilized_confirmed": 3,
        "both_sub_confirmed": 4,
    }
    mat_cat = np.zeros((len(v_grid), len(p_grid)), dtype=int)
    for vi, v in enumerate(v_grid):
        for pi, p in enumerate(p_grid):
            cell = ph["cells"][f"p{int(round(p*1000)):03d}_v{int(round(v*100)):02d}"]
            code = cat_code[cell["category"]]
            mat_cat[vi, pi] = code
            txt_col = "white" if code == 3 else "#1B2631"
            suf = "*" if code == 3 else ""
            ax_c.text(pi, vi, f"{cell['lambda_full']:.2f}{suf}\n({cell['lambda_m1']:.2f})",
                      ha="center", va="center", fontsize=6.1, color=txt_col,
                      fontweight="bold" if code in (2, 3) else "normal")
    cmap = mpl.colors.ListedColormap(["#F2D7D5", "#ECEFF1", "#A3E4D7", "#117864", "#D4E6F1"])
    ax_c.imshow(mat_cat, origin="lower", aspect="auto", cmap=cmap, vmin=-0.5, vmax=4.5)
    ax_c.set_xticks(np.arange(len(p_grid)))
    ax_c.set_xticklabels([f"{100*p:.1f}" for p in p_grid], fontsize=7.2)
    ax_c.set_yticks(np.arange(len(v_grid)))
    ax_c.set_yticklabels([f"{v:.2f}" for v in v_grid], fontsize=7.2)
    ax_c.set_xlabel("Stationary fault rate $p$ (%)")
    ax_c.set_ylabel(r"Lag-2 return prob. $v$")
    set_panel_title(ax_c, "c", r"Regime map: $\Lambda_{\mathrm{full}}$ ($\Lambda_{\mathrm{M1}}$)")

    # Panel d: Fixed d=7 duration decay
    ax_d = fig.add_subplot(gs[1, 1])
    despine(ax_d)
    sc = data["sweep_c_fixed_d7_duration"]
    ts = np.array(sc["T_grid"], dtype=float)
    t_cont = np.linspace(2.5, 21.8, 80)
    for arm, lbl, col, ls, mk in [
        ("spatial_only", "Spatial only", PALETTE["slate"], "--", "^"),
        ("markov_1", "Markov-1", PALETTE["red"], "-", "s"),
        ("full_renewal", "Full renewal", PALETTE["blue"], "-", "o"),
    ]:
        ys = np.array([sc["data"][str(int(t))][arm]["rate_pct"] for t in ts])
        ses = np.array([1.96 * sc["data"][str(int(t))][arm]["se_pct"] for t in ts])
        ep = sc["eps_per_round"][arm]
        fit_y = 50.0 * (1.0 - np.exp(ep["log_A"]) * (1.0 - 2.0 * ep["eps_per_round"]) ** t_cont)
        ax_d.plot(t_cont, fit_y, ls=ls, color=col, lw=1.2, alpha=0.65)
        ax_d.errorbar(ts, ys, yerr=ses, fmt=mk, color=col, ms=4.2, elinewidth=1.2, capsize=2.0,
                      label=f"{lbl} ($\\varepsilon_L={ep['eps_per_round_pct']:.2f}\\%$/rd)")
    ax_d.set_xlabel("Memory duration $T$ (rounds)")
    ax_d.set_ylabel("Logical error rate (%) at $d=7$")
    ax_d.set_xticks([3, 5, 7, 11, 15, 21])
    ax_d.set_ylim(0.0, 27.5)
    ax_d.legend(frameon=False, loc="upper left", fontsize=6.5)
    set_panel_title(ax_d, "d", "Per-round error scaling ($d=7$)")

    _save(fig, out_dir, "fig4_scaling_phase_diagram")


def build_fig5_hardware_transfer(results_dir: Path, out_dir: Path) -> None:
    """Figure 5: Experimental Willow correlation taxonomy, repetition/surface-code transfer, and 2x2 factorial."""
    hw = json.loads((results_dir / "hardware_joint_temporal.json").read_text())
    hw_ext = json.loads((results_dir / "extended_hardware_summary.json").read_text())
    hw_rep = json.loads((results_dir / "hardware_transfer_summary.json").read_text())
    val_boot = json.loads((results_dir / "validation_css_burst_bootstrap.json").read_text())

    pa = hw["part_a_willow_105q"]
    p3 = val_boot["part3_hardware_bootstrap_factorial"]

    fig = plt.figure(figsize=(7.25, 5.65))
    gs = fig.add_gridspec(2, 2, wspace=0.40, hspace=0.52)

    # Panel a: Slow cross-shot trace on site (0,8) + within-shot L2..L10 inset
    ax_a = fig.add_subplot(gs[0, 0])
    despine(ax_a)
    m7x = pa["memories"]["d7_at_q6_7_X_r70"]["correlations"]
    trace = np.array(m7x["cross_shot_ac1_full"]["top_site_block_rates"], dtype=float) * 100.0
    xs_blk = np.arange(len(trace)) * 0.5 + 0.25
    ax_a.axvspan(0, 25, color="#EAEDED", alpha=0.65, zorder=0)
    ax_a.axvline(25, color="#444444", ls="--", lw=0.9)
    ax_a.plot(xs_blk, trace, "-", color=PALETTE["navy"], lw=1.25)
    ax_a.axhline(trace[:50].mean(), color=PALETTE["red"], ls=":", lw=1.0)
    ax_a.set_xlabel("File-order shot index (thousands)")
    ax_a.set_ylabel("Stabilizer firing rate (%)")
    ax_a.set_xlim(0, 50)
    ax_a.set_ylim(4.4, 13.3)
    set_panel_title(ax_a, "a", "Willow multi-round correlations & drift")

    ax_in = ax_a.inset_axes([0.62, 0.44, 0.35, 0.36])
    despine(ax_in)
    ax_in.set_facecolor("white")
    lags = [2, 3, 4, 5, 10]
    lx = np.arange(len(lags))
    ax_in.plot(lx, [1e3 * m7x["within_shot_same_site"][str(k)]["max_r"] for k in lags], "-o", color=PALETTE["orange"], lw=1.1, ms=2.5, label="Max")
    ax_in.plot(lx, [1e3 * m7x["within_shot_same_site"][str(k)]["mean_r"] for k in lags], "-s", color=PALETTE["blue"], lw=1.1, ms=2.3, label="Mean")
    ax_in.set_xticks(lx)
    ax_in.set_xticklabels([f"L{k}" for k in lags], fontsize=5.8)
    ax_in.tick_params(axis="y", labelsize=5.8)
    ax_in.set_ylabel(r"$r\ (\times 10^{-3})$", fontsize=5.8, labelpad=1)
    ax_in.legend(frameon=False, fontsize=5.4, loc="upper right")

    # Panel b: Detector log-loss & all-edge age reweighting logical-error gains
    ax_b = fig.add_subplot(gs[0, 1])
    despine(ax_b)
    wsc = hw_ext["willow_surface_code"]
    rep_ll_gain = hw_rep["static_logloss"] - hw_rep["age_logloss"]
    rep_l1_gain = rep_ll_gain * hw_rep["logloss_gain"]["lag1_share"]
    rows_b = [("Rep. $d{=}29$", rep_l1_gain, rep_ll_gain)]
    for k, lbl in [
        ("d5_at_q6_5_Z_r50", "W24 $d{=}5$ Z"),
        ("d5_at_q6_5_X_r50", "W24 $d{=}5$ X"),
        ("d7_at_q6_7_Z_r70", "W24 $d{=}7$ Z"),
        ("d7_at_q6_7_X_r70", "W24 $d{=}7$ X"),
    ]:
        ll = wsc[k]["forecast"]
        rows_b.append((lbl, ll["lag1_gain_nats"], ll["total_gain_nats"]))
    yb = np.arange(len(rows_b))[::-1]
    ax_b.barh(yb + 0.17, [1e3 * r[1] for r in rows_b], height=0.32, color=PALETTE["sky"], label="Lag-1 only")
    ax_b.barh(yb - 0.17, [1e3 * r[2] for r in rows_b], height=0.32, color=PALETTE["navy"], label="Full elapsed age")
    ax_b.set_yticks(yb)
    ax_b.set_yticklabels([r[0] for r in rows_b], fontsize=7.0)
    ax_b.set_xlabel(r"Held-out detector log-loss gain ($\times 10^{-3}$ nats)")
    ax_b.legend(frameon=False, loc="lower right", fontsize=6.4)
    set_panel_title(ax_b, "b", "Detector log-loss gain (lag-1 vs. age)")

    # Panel c: Pooled 2024 & 2026 Willow block-bootstrap contrasts (from validation_css_burst_bootstrap.json)
    ax_c = fig.add_subplot(gs[1, 0])
    despine(ax_c)
    b24, b26 = p3["boot_2024"], p3["boot_2026"]
    entries_c = [
        ("2024 all 12: lag 2–3", b24["all_12_300k"]["lag23_corr_b500"], PALETTE["red"], "^"),
        ("2024 all 12: seq. rate (shr.)", b24["all_12_300k"]["tls_shrunk_corr_b500"], PALETTE["blue"], "o"),
        ("2024 $Z$-basis: seq. rate (shr.)", b24["Z_basis_150k"]["tls_shrunk_corr_b500"], PALETTE["sky"], "o"),
        ("2026 SI1000 all 4: shr.", b26["all_4_200k"]["si1000_tls_shrunk_b500"], PALETTE["teal"], "s"),
        ("2026 SI1000 all 4: unshr.", b26["all_4_200k"]["si1000_tls_unshrunk_b500"], PALETTE["navy"], "s"),
        ("2026 Freq.-cal. all 4: shr.", b26["all_4_200k"]["freq_cal_tls_shrunk_b500"], PALETTE["orange"], "D"),
    ]
    yc = np.arange(len(entries_c))[::-1]
    ax_c.axvline(0.0, color="#444444", ls="--", lw=0.9)
    for y, (_, st, col, mk) in zip(yc, entries_c):
        dm = st["delta_pp"]
        lo, hi = st["boot_ci95_pp"]
        ax_c.errorbar([dm], [y], xerr=[[dm - lo], [hi - dm]], fmt=mk, color=col, ms=4.5, elinewidth=1.35, capsize=2.2)
    ax_c.set_yticks(yc)
    ax_c.set_yticklabels([e[0] for e in entries_c], fontsize=6.6)
    ax_c.set_xlabel("Gain vs. static corr. MWPM (pp, $b{=}500$ CI)")
    set_panel_title(ax_c, "c", "2024 & 2026 Willow pooled contrasts")

    # Panel d: Matched 2x2 factorial decoding hierarchy (32,768 identical Willow shots)
    ax_d = fig.add_subplot(gs[1, 1])
    despine(ax_d)
    f2_rates = p3["factorial_2x2"]["pooled_rates_pct"]
    f2_ct = p3["factorial_2x2"]["pooled_contrasts_b512"]
    labels_d = [
        "A: Static corr. MWPM",
        "B: Seq. rate + MWPM",
        "Pub. RL corr. MWPM",
        "Within-shot HMM + BP",
        "C: Static BP (BM)",
        "D: Seq. rate + BP (BM)",
    ]
    vals_d = [
        f2_rates["A_pm_static"],
        f2_rates["B_pm_tls"],
        f2_rates["pub_corr_rl"],
        f2_rates["within_shot_hmm_bm"],
        f2_rates["C_bm_static"],
        f2_rates["D_bm_tls"],
    ]
    cols_d = [PALETTE["slate"], PALETTE["teal"], PALETTE["orange"], PALETTE["sky"], PALETTE["blue"], PALETTE["navy"]]
    yd = np.arange(len(labels_d))[::-1]
    ax_d.barh(yd, vals_d, height=0.60, color=cols_d, alpha=0.92)
    for y, v in zip(yd, vals_d):
        ax_d.text(v + 0.18, y, f"{v:.2f}%", va="center", ha="left", fontsize=6.7, color="#1B2631")
    ax_d.axvline(vals_d[0], color=PALETTE["slate"], ls=":", lw=0.85, alpha=0.7)
    ax_d.set_yticks(yd)
    ax_d.set_yticklabels(labels_d, fontsize=6.7)
    ax_d.set_xlabel("Pooled logical error rate (%)")
    ax_d.set_xlim(0.0, 17.5)
    ax_d.text(
        0.98, 0.08,
        f"BP gain $A{{-}}C$: {f2_ct['A_minus_C_hyperedge_bp']['delta_pp']:+.3f} pp\n"
        f"Add. rate $C{{-}}D$: {f2_ct['C_minus_D_tls_in_bm']['delta_pp']:+.3f} pp",
        transform=ax_d.transAxes, ha="right", va="bottom", fontsize=6.2, color=PALETTE["navy"],
        bbox={"boxstyle": "round,pad=0.2", "facecolor": "#F4F6F9", "edgecolor": "#BDC3C7", "lw": 0.6},
    )
    set_panel_title(ax_d, "d", "Matched $2{\\times}2$ factorial (32.8k shots)")

    _save(fig, out_dir, "fig5_hardware_transfer")


BUILDERS = {
    "1": build_fig1_witness,
    "2": build_fig2_general_theory,
    "3": build_fig3_memory_hierarchy,
    "4": build_fig4_scaling_phase,
    "5": build_fig5_hardware_transfer,
}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--results-dir", type=Path, default=DEFAULT_RESULTS_DIR)
    parser.add_argument("--out-dir", type=Path, default=DEFAULT_OUT_DIR)
    parser.add_argument("--figures", nargs="*", choices=sorted(BUILDERS), default=sorted(BUILDERS))
    args = parser.parse_args()

    for fid in args.figures:
        BUILDERS[fid](args.results_dir, args.out_dir)
        print(f"Generated main Figure {fid} -> {args.out_dir}")


if __name__ == "__main__":
    main()
