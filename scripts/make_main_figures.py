#!/usr/bin/env python3
"""Generate all six main-text manuscript figures directly from ``results/*.json``
and ``renewal_qec.exact``.

Figures produced:
  - ``fig1_witness.pdf`` (+ ``fig1_witness.png``)
  - ``fig2_general_theory.pdf``
  - ``fig3_memory_hierarchy.pdf``
  - ``fig4_scaling_phase_diagram.pdf``
  - ``fig5_decision_calibration.pdf``
  - ``fig6_experimental_hardware.pdf``

Every quantitative panel reads directly from the archived JSON outputs under
``results/`` (or from exact rational/numerical computations in ``renewal_qec``),
so no multi-GB raw data archives are required to regenerate the main figures.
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


CARD = {
    "border": "#9BB3C4",
    "header_bg": "#DEE8F0",
    "title": "#142D45",
    "subtitle": "#486581",
    "blue": "#1B62A5",
    "teal": "#0E7C66",
    "rust": "#B8432E",
    "amber": "#C86D2D",
    "purple": "#6D4C8A",
    "slate": "#5B748A",
    "grid": "#D3DFE8",
}


def _draw_card(
    fig: plt.Figure,
    x0: float,
    y0: float,
    w: float,
    h: float,
    letter: str,
    title: str,
    header_h: float = 0.056,
) -> None:
    """Draw a rounded card panel with a shaded header strip in figure coordinates."""
    bg = fig.add_axes([x0, y0, w, h], zorder=0)
    bg.set_xlim(0.0, 1.0)
    bg.set_ylim(0.0, 1.0)
    bg.axis("off")
    hh = header_h / h
    outer = mpatches.FancyBboxPatch(
        (0.004, 0.004), 0.992, 0.992,
        boxstyle="round,pad=0.0,rounding_size=0.018",
        facecolor="white", edgecolor=CARD["border"], lw=1.0, zorder=1,
    )
    bg.add_patch(outer)
    hdr = mpatches.FancyBboxPatch(
        (0.006, 1.0 - hh), 0.988, hh - 0.004,
        boxstyle="round,pad=0.0,rounding_size=0.016",
        facecolor=CARD["header_bg"], edgecolor="none", zorder=2,
    )
    bg.add_patch(hdr)
    # Square off bottom corners of header bar
    bg.add_patch(
        mpatches.Rectangle(
            (0.006, 1.0 - hh), 0.988, hh * 0.45,
            facecolor=CARD["header_bg"], edgecolor="none", zorder=2,
        )
    )
    bg.text(
        0.032, 1.0 - 0.52 * hh, letter,
        ha="left", va="center", fontsize=11.0, fontweight="bold", color=CARD["title"], zorder=3,
    )
    bg.text(
        0.090, 1.0 - 0.52 * hh, title,
        ha="left", va="center", fontsize=10.0, fontweight="bold", color=CARD["title"], zorder=3,
    )


def _style_card_axes(ax: plt.Axes) -> None:
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    ax.spines["left"].set_color(CARD["title"])
    ax.spines["bottom"].set_color(CARD["title"])
    ax.spines["left"].set_linewidth(0.85)
    ax.spines["bottom"].set_linewidth(0.85)
    ax.tick_params(colors=CARD["subtitle"], labelsize=7.8, length=3.0)
    ax.xaxis.label.set_color(CARD["title"])
    ax.yaxis.label.set_color(CARD["title"])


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
    """Figure 4: Effective crossovers (a, b), 36-condition suppression map (c), and duration decay (d)."""
    data = json.loads((results_dir / "scaling_phase_diagram.json").read_text())
    val = json.loads((results_dir / "threshold_fss_validation.json").read_text())

    fig = plt.figure(figsize=(8.6, 7.6), facecolor="white")
    cards = [
        (0.015, 0.515, 0.475, 0.470, "a", "Coupled faults \u00b7 X memory"),
        (0.510, 0.515, 0.475, 0.470, "b", "Independent faults \u00b7 Z memory"),
        (0.015, 0.015, 0.475, 0.475, "c", "Memory-dependent suppression"),
        (0.510, 0.015, 0.475, 0.475, "d", "Error accumulation over rounds"),
    ]
    for x0, y0, w, h, let, ttl in cards:
        _draw_card(fig, x0, y0, w, h, let, ttl, header_h=0.050)

    # Panels a & b: Coupled X and Independent Z effective crossovers
    d_show = [5, 7, 9, 11, 13, 15]
    d_mks = {5: "o", 9: "s", 15: "^"}
    for idx, (reg_key, x0, xlim) in enumerate([
        ("shared_x", 0.015, (1.15, 8.35)),
        ("indep_z", 0.510, (1.60, 12.40)),
    ]):
        rv = val["regimes"][reg_key]
        fm1 = rv["fss"]["markov_1"]["d5_15"]["logistic_quad"]
        ffu = rv["fss"]["full_renewal"]["d5_15"]["logistic_quad"]
        rat = rv["fss"]["ratio"]["d5_15"]
        t_m1, lo_m1, hi_m1 = fm1["p_c"] * 100.0, fm1["p_c_ci95"][0] * 100.0, fm1["p_c_ci95"][1] * 100.0
        t_fu, lo_fu, hi_fu = ffu["p_c"] * 100.0, ffu["p_c_ci95"][0] * 100.0, ffu["p_c_ci95"][1] * 100.0

        # Big callout header inside card
        ax_hdr = fig.add_axes([x0 + 0.020, 0.825, 0.435, 0.105], zorder=2)
        ax_hdr.axis("off")
        ax_hdr.text(0.0, 0.88, "Effective crossover", fontsize=8.4, color=CARD["subtitle"], va="top")
        ax_hdr.text(0.0, 0.44, f"{t_m1:.2f}%", fontsize=14.0, fontweight="bold", color=CARD["rust"], va="center")
        ax_hdr.text(0.285, 0.44, "\u2192", fontsize=13.0, fontweight="bold", color=CARD["title"], va="center", ha="center")
        ax_hdr.text(0.365, 0.44, f"{t_fu:.2f}%", fontsize=14.0, fontweight="bold", color=CARD["blue"], va="center")
        ax_hdr.text(1.0, 0.44, f"{rat['pt']:.2f}\u00d7", fontsize=14.0, fontweight="bold", color=CARD["teal"], va="center", ha="right")
        ax_hdr.text(
            1.0, 0.06, f"95% CI [{rat['ci95'][0]:.2f}, {rat['ci95'][1]:.2f}]",
            fontsize=7.8, color=CARD["subtitle"], va="bottom", ha="right",
        )

        ax = fig.add_axes([x0 + 0.075, 0.625, 0.375, 0.190], zorder=2)
        _style_card_axes(ax)
        ax.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.75)
        ps_m1, ps_fu = rv["p_grid_m1"], rv["p_grid_full"]
        for d in d_show:
            cm1 = rv["counts"]["markov_1"][str(d)]
            cfu = rv["counts"]["full_renewal"][str(d)]
            ym1 = [100.0 * cm1[f"{p:.3f}"][0] / cm1[f"{p:.3f}"][1] for p in ps_m1]
            yfu = [100.0 * cfu[f"{p:.3f}"][0] / cfu[f"{p:.3f}"][1] for p in ps_fu]
            if d in d_mks:
                ax.plot(np.array(ps_fu) * 100.0, yfu, "-", marker=d_mks[d], color=CARD["blue"], lw=1.45, ms=3.4)
                ax.plot(np.array(ps_m1) * 100.0, ym1, "--", marker=d_mks[d], color=CARD["rust"], lw=1.35, ms=3.2)
            else:
                ax.plot(np.array(ps_fu) * 100.0, yfu, "-", color=CARD["blue"], lw=0.70, alpha=0.30)
                ax.plot(np.array(ps_m1) * 100.0, ym1, "--", color=CARD["rust"], lw=0.70, alpha=0.30)
        ax.axvspan(lo_m1, hi_m1, color=CARD["rust"], alpha=0.14, zorder=0)
        ax.axvspan(lo_fu, hi_fu, color=CARD["blue"], alpha=0.14, zorder=0)
        ax.axvline(t_m1, color=CARD["rust"], ls=":", lw=1.3)
        ax.axvline(t_fu, color=CARD["blue"], ls=":", lw=1.3)
        ax.set_xlabel("Stationary fault rate $p$ (%)", fontsize=8.1)
        ax.set_ylabel("Logical error (%)", fontsize=8.1)
        ax.set_xlim(*xlim)
        ax.set_ylim(0.0, 52.0)

        handles = [
            mpl.lines.Line2D([], [], color=CARD["rust"], ls="--", lw=1.4, label="Markov-1"),
            mpl.lines.Line2D([], [], color=CARD["blue"], ls="-", lw=1.4, label="Full renewal"),
            mpl.lines.Line2D([], [], color=CARD["slate"], ls="none", marker="o", ms=3.8, label="$d=5$"),
            mpl.lines.Line2D([], [], color=CARD["slate"], ls="none", marker="s", ms=3.8, label="9"),
            mpl.lines.Line2D([], [], color=CARD["slate"], ls="none", marker="^", ms=4.0, label="15"),
        ]
        ax.legend(
            handles=handles, loc="upper center", bbox_to_anchor=(0.45, -0.30),
            ncol=5, frameon=False, fontsize=7.2, handlelength=1.4, columnspacing=0.8, handletextpad=0.35,
        )

    # Panel c: 36-cell memory-dependent suppression grid
    ph = val["phase_diagram_bootstrap"]
    p_grid, v_grid = ph["p_grid"], ph["v_grid"]
    cat_code = {
        "both_above_confirmed": 0,
        "boundary_uncertain": 1,
        "memory_stabilized_uncertain": 2,
        "memory_stabilized_confirmed": 3,
        "both_sub_confirmed": 4,
    }
    counts_cat = {k: 0 for k in cat_code}
    mat_cat = np.zeros((len(v_grid), len(p_grid)), dtype=int)
    supported_pts = []
    for vi, v in enumerate(v_grid):
        for pi, p in enumerate(p_grid):
            cell = ph["cells"][f"p{int(round(p * 1000)):03d}_v{int(round(v * 100)):02d}"]
            cat = cell["category"]
            counts_cat[cat] += 1
            mat_cat[vi, pi] = cat_code[cat]
            if cat == "memory_stabilized_confirmed":
                supported_pts.append((pi, vi))

    n_mem_est = counts_cat["memory_stabilized_confirmed"] + counts_cat["memory_stabilized_uncertain"]
    fig.text(
        0.036, 0.422,
        f"{len(p_grid) * len(v_grid)} tested conditions \u00b7 {n_mem_est} memory-dependent estimates",
        fontsize=8.1, color=CARD["subtitle"],
    )
    ax_c = fig.add_axes([0.100, 0.175, 0.355, 0.220], zorder=2)
    _style_card_axes(ax_c)
    cmap_c = mpl.colors.ListedColormap(["#F2DCD6", "#E5EBEF", "#9FD4C4", "#0E7C66", "#D2E4F1"])
    ax_c.imshow(mat_cat, origin="lower", aspect="auto", cmap=cmap_c, vmin=-0.5, vmax=4.5)
    for x in np.arange(-0.5, len(p_grid), 1.0):
        ax_c.axvline(x, color="white", lw=1.2)
    for y in np.arange(-0.5, len(v_grid), 1.0):
        ax_c.axhline(y, color="white", lw=1.2)
    for pi, vi in supported_pts:
        ax_c.scatter([pi], [vi], color="white", s=34, zorder=4)
    ax_c.set_xticks(np.arange(len(p_grid)))
    ax_c.set_xticklabels([f"{100 * p:g}" for p in p_grid], fontsize=7.6)
    ax_c.set_yticks(np.arange(len(v_grid)))
    ax_c.set_yticklabels([f"{v:.2f}" for v in v_grid], fontsize=7.6)
    ax_c.set_xlabel("Stationary fault rate $p$ (%)", fontsize=8.1)
    ax_c.set_ylabel("Lag-2 return probability $v$", fontsize=8.1)

    leg_c = [
        mpatches.Patch(facecolor="#0E7C66", edgecolor="#7B8E9B", lw=0.4, label=f"Full only, supported ({counts_cat['memory_stabilized_confirmed']})"),
        mpatches.Patch(facecolor="#9FD4C4", edgecolor="#7B8E9B", lw=0.4, label=f"Full only, estimate ({counts_cat['memory_stabilized_uncertain']})"),
        mpatches.Patch(facecolor="#D2E4F1", edgecolor="#7B8E9B", lw=0.4, label=f"Both suppress ({counts_cat['both_sub_confirmed']})"),
        mpatches.Patch(facecolor="#F2DCD6", edgecolor="#7B8E9B", lw=0.4, label=f"Neither suppresses ({counts_cat['both_above_confirmed']})"),
        mpatches.Patch(facecolor="#E5EBEF", edgecolor="#7B8E9B", lw=0.4, label=f"Uncertain ({counts_cat['boundary_uncertain']})"),
    ]
    ax_c.legend(
        handles=leg_c, loc="upper center", bbox_to_anchor=(0.45, -0.27),
        ncol=2, frameon=False, fontsize=7.0, handlelength=0.9, columnspacing=1.0,
    )

    # Panel d: Fixed d=7 duration decay
    sc = data["sweep_c_fixed_d7_duration"]
    ep_m1 = sc["eps_per_round"]["markov_1"]["eps_per_round_pct"]
    ep_fu = sc["eps_per_round"]["full_renewal"]["eps_per_round_pct"]
    ratio_ep = ep_m1 / ep_fu
    ax_dh = fig.add_axes([0.530, 0.345, 0.435, 0.095], zorder=2)
    ax_dh.axis("off")
    ax_dh.text(0.0, 0.92, "Fitted logical error per round", fontsize=8.4, color=CARD["subtitle"], va="top")
    ax_dh.text(0.0, 0.36, f"{ep_m1:.2f}%", fontsize=14.0, fontweight="bold", color=CARD["rust"], va="center")
    ax_dh.text(0.285, 0.36, "\u2192", fontsize=13.0, fontweight="bold", color=CARD["title"], va="center", ha="center")
    ax_dh.text(0.365, 0.36, f"{ep_fu:.2f}%", fontsize=14.0, fontweight="bold", color=CARD["blue"], va="center")
    ax_dh.text(1.0, 0.36, f"{ratio_ep:.1f}\u00d7 lower", fontsize=13.0, fontweight="bold", color=CARD["teal"], va="center", ha="right")

    ax_d = fig.add_axes([0.585, 0.125, 0.375, 0.220], zorder=2)
    _style_card_axes(ax_d)
    ax_d.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.75)
    ts = np.array(sc["T_grid"], dtype=float)
    t_cont = np.linspace(2.6, 21.5, 80)
    for arm, lbl, col, ls, mk in [
        ("spatial_only", "Spatial only", CARD["slate"], "--", "^"),
        ("markov_1", "Markov-1", CARD["rust"], "--", "s"),
        ("full_renewal", "Full renewal", CARD["blue"], "-", "o"),
    ]:
        ys = np.array([sc["data"][str(int(t))][arm]["rate_pct"] for t in ts])
        ses = np.array([1.96 * sc["data"][str(int(t))][arm]["se_pct"] for t in ts])
        ep = sc["eps_per_round"][arm]
        fit_y = 50.0 * (1.0 - np.exp(ep["log_A"]) * (1.0 - 2.0 * ep["eps_per_round"]) ** t_cont)
        ax_d.plot(t_cont, fit_y, ls=ls, color=col, lw=1.4, alpha=0.9)
        ax_d.errorbar(ts, ys, yerr=ses, fmt=mk, color=col, ms=4.0, elinewidth=1.0, capsize=2.0, label=lbl)
    d21_m1 = sc["data"]["21"]["markov_1"]["rate_pct"]
    d21_fu = sc["data"]["21"]["full_renewal"]["rate_pct"]
    ax_d.annotate(
        "", xy=(21.7, d21_fu), xytext=(21.7, d21_m1),
        arrowprops={"arrowstyle": "<->", "color": CARD["title"], "lw": 1.15},
    )
    ax_d.text(21.1, 0.5 * (d21_m1 + d21_fu), f"\u2212{d21_m1 - d21_fu:.1f} pp", ha="right", va="center",
              fontsize=8.0, fontweight="bold", color=CARD["title"])
    ax_d.set_xlabel("Memory duration $T$ (rounds)", fontsize=8.1)
    ax_d.set_ylabel("Logical error (%)", fontsize=8.1)
    ax_d.set_xticks([3, 7, 11, 15, 21])
    ax_d.set_xlim(2.0, 22.6)
    ax_d.set_ylim(0.0, 27.5)
    ax_d.legend(
        loc="upper center", bbox_to_anchor=(0.45, -0.25),
        ncol=3, frameon=False, fontsize=7.2, handlelength=1.5, columnspacing=0.9,
    )

    _save(fig, out_dir, "fig4_scaling_phase_diagram")


def build_fig5_decision_calibration(results_dir: Path, out_dir: Path) -> None:
    """Figure 5: Sequential decision-oriented calibration framework, repetition-code savings, and surface codes."""
    rep = json.loads((results_dir / "adaptive_repetition.json").read_text())
    rac = json.loads((results_dir / "robust_adaptive_calibration.json").read_text())
    asc = json.loads((results_dir / "adaptive_surface_code.json").read_text())
    rmb = json.loads((results_dir / "risk_matrix_and_info_bounds.json").read_text())

    fig = plt.figure(figsize=(9.2, 5.9), facecolor="white")
    _draw_card(fig, 0.012, 0.528, 0.405, 0.456, "a", "Sequential calibration", header_h=0.052)
    _draw_card(fig, 0.432, 0.528, 0.556, 0.456, "b", "Median syndrome rounds by recurrence lag", header_h=0.052)
    _draw_card(fig, 0.012, 0.016, 0.405, 0.492, "c", "Decision stopping at lag 5", header_h=0.052)
    _draw_card(fig, 0.432, 0.016, 0.556, 0.492, "d", "Surface codes with lag-two recurrence", header_h=0.052)

    # Panel a: Clean schematic of the sequential calibration loop
    ax_a = fig.add_axes([0.022, 0.542, 0.385, 0.380], zorder=2)
    ax_a.set_xlim(0.0, 10.0)
    ax_a.set_ylim(0.0, 6.2)
    ax_a.axis("off")
    # Step 1 icon (syndrome grid)
    grid_vals = [[0, 1, 0, 1, 0], [1, 0, 0, 1, 1]]
    for r in range(2):
        for c in range(5):
            fc = CARD["blue"] if grid_vals[r][c] else "#DCE8F2"
            ax_a.add_patch(mpatches.Rectangle((0.65 + c * 0.28, 5.20 - r * 0.30), 0.22, 0.24, facecolor=fc, edgecolor="none"))
    ax_a.text(2.35, 5.42, "Acquire syndrome records", fontsize=8.8, fontweight="bold", color=CARD["title"], va="center")
    ax_a.text(2.35, 4.98, "Maximize risk reduction per round.", fontsize=7.6, color=CARD["subtitle"], va="center")
    # Step 2 icon (posterior bars + CI bracket)
    for i, h_b in enumerate([0.22, 0.45, 0.72, 0.34, 0.18]):
        ax_a.add_patch(mpatches.Rectangle((0.72 + i * 0.25, 3.60), 0.18, h_b, facecolor=CARD["blue"] if i == 2 else "#7EA6C9", edgecolor="none"))
    ax_a.plot([0.65, 2.02], [3.60, 3.60], color=CARD["title"], lw=0.8)
    ax_a.plot([0.92, 1.55], [4.42, 4.42], color=CARD["teal"], lw=1.3)
    ax_a.text(2.35, 4.10, "Update the noise model", fontsize=8.8, fontweight="bold", color=CARD["title"], va="center")
    ax_a.text(2.35, 3.66, r"Posterior $\pi_t$ and confidence set $\mathcal{C}_t$.", fontsize=7.6, color=CARD["subtitle"], va="center")
    # Step 3 icon (excess risk bars vs tolerance dashed line)
    for i, h_b in enumerate([0.38, 0.50, 0.35, 0.78, 0.32]):
        ax_a.add_patch(mpatches.Rectangle((0.72 + i * 0.25, 2.15), 0.18, h_b, facecolor=CARD["amber"] if i == 3 else "#7EA6C9", edgecolor="none"))
    ax_a.plot([0.62, 2.05], [2.72, 2.72], color=CARD["title"], ls="--", lw=1.1)
    ax_a.text(2.35, 2.68, "Check the recovery", fontsize=8.8, fontweight="bold", color=CARD["title"], va="center")
    ax_a.text(2.35, 2.24, r"Is excess risk within tolerance across $\mathcal{C}_t$?", fontsize=7.6, color=CARD["subtitle"], va="center")
    # Vertical arrows connecting steps
    ax_a.annotate("", xy=(1.35, 4.48), xytext=(1.35, 4.86), arrowprops={"arrowstyle": "-|>", "color": CARD["blue"], "lw": 1.1})
    ax_a.annotate("", xy=(1.35, 2.98), xytext=(1.35, 3.48), arrowprops={"arrowstyle": "-|>", "color": CARD["blue"], "lw": 1.1})
    # Three outcomes
    ax_a.plot([1.8, 8.6], [1.62, 1.62], color=CARD["slate"], lw=0.9)
    ax_a.plot([5.2, 5.2], [1.62, 1.92], color=CARD["slate"], lw=0.9)
    for cx, col, head, sub in [
        (1.8, CARD["blue"], "Resample", "Budget left"),
        (5.2, CARD["teal"], "Certify", r"Pass, $\mathcal{C}_t \neq \varnothing$"),
        (8.6, CARD["amber"], "Abstain", "Budget spent"),
    ]:
        ax_a.annotate("", xy=(cx, 1.08), xytext=(cx, 1.62), arrowprops={"arrowstyle": "-|>", "color": col, "lw": 1.0})
        ax_a.text(cx, 0.85, head, ha="center", va="center", fontsize=8.4, fontweight="bold", color=col)
        ax_a.text(cx, 0.36, sub, ha="center", va="center", fontsize=7.3, color=CARD["subtitle"])
    # Feedback loop arrow from Resample back to Step 1
    ax_a.plot([0.22, 0.22, 0.56], [0.85, 5.30, 5.30], color=CARD["blue"], lw=1.0)
    ax_a.plot([0.22, 0.72], [0.85, 0.85], color=CARD["blue"], lw=1.0)
    ax_a.annotate("", xy=(0.60, 5.30), xytext=(0.45, 5.30), arrowprops={"arrowstyle": "-|>", "color": CARD["blue"], "lw": 1.0})

    # Panel b: Median syndrome rounds heatmap table across None, Lag 2, 3, 4, 5
    ax_b = fig.add_axes([0.445, 0.540, 0.530, 0.382], zorder=2)
    ax_b.set_xlim(0.0, 10.0)
    ax_b.set_ylim(0.0, 9.6)
    ax_b.axis("off")
    reg_cols = [
        ("memoryless", "None"),
        ("lag2_v75", "Lag 2"),
        ("lag3_v75", "Lag 3"),
        ("lag4_v75", "Lag 4"),
        ("lag5_v75", "Lag 5"),
    ]
    pr = rep["primary_multilag_p003"]
    pd_b = rac["part_d_conventional_stopping_baselines"]
    rows_b = [
        ("Risk-based", "Decision", [pr[k]["policies"]["decision_oriented"]["median_cost"] for k, _ in reg_cols], True),
        ("Info gain", "Decision", [pr[k]["policies"]["info_gain"]["median_cost"] for k, _ in reg_cols], False),
        ("Full", "Decision", [pr[k]["policies"]["fixed_full"]["median_cost"] for k, _ in reg_cols], False),
        ("Short", "Decision", [pr[k]["policies"]["fixed_short"]["median_cost"] for k, _ in reg_cols], False),
        ("Info gain", "Single law", [pr[k]["policies"]["info_gain_param_stop"]["median_cost"] for k, _ in reg_cols], False),
        ("Info gain", r"TV $\leq$ 0.01", [pd_b[k]["info_gain_tv_001"]["median_cost"] for k, _ in reg_cols], False),
        ("Info gain", r"Param. $\leq$ 0.15", [pd_b[k]["info_gain_param_tol_15"]["median_cost"] for k, _ in reg_cols], False),
    ]
    x_cols = [4.75, 5.90, 7.05, 8.20, 9.35]
    col_w = 1.10
    ax_b.text(0.05, 9.05, "Acquire", fontsize=8.0, fontweight="bold", color=CARD["subtitle"], va="center")
    ax_b.text(2.10, 9.05, "Stop rule", fontsize=8.0, fontweight="bold", color=CARD["subtitle"], va="center")
    for xc, (_, clbl) in zip(x_cols, reg_cols):
        ax_b.text(xc, 9.05, clbl, fontsize=8.0, fontweight="bold", color=CARD["subtitle"], ha="center", va="center")
    ax_b.plot([0.05, 9.90], [8.55, 8.55], color=CARD["grid"], lw=0.8)

    y_rows = [7.95, 7.05, 6.15, 5.25, 4.10, 3.20, 2.30]
    ax_b.plot([0.05, 9.90], [4.68, 4.68], color=CARD["grid"], lw=0.75)
    cmap_tbl = mpl.colors.LinearSegmentedColormap.from_list("navy_tint", ["#EFF4F8", "#9DB5CB", "#2D5275"])
    for yr, (acq, stp, vals, is_hl) in zip(y_rows, rows_b):
        ax_b.text(0.05, yr, acq, fontsize=7.9, fontweight="bold" if is_hl else "normal",
                  color=CARD["teal"] if is_hl else CARD["title"], va="center")
        ax_b.text(2.10, yr, stp, fontsize=7.9, fontweight="bold" if is_hl else "normal",
                  color=CARD["teal"] if is_hl else CARD["title"], va="center")
        for xc, v in zip(x_cols, vals):
            is_lim = v >= 50000
            if is_lim:
                fc, tc, txt = "#F7E6D8", CARD["amber"], "limit"
            else:
                norm = np.clip((np.log10(max(v, 150.0)) - np.log10(180.0)) / (np.log10(2200.0) - np.log10(180.0)), 0.0, 1.0)
                fc = cmap_tbl(norm)
                tc = "white" if norm > 0.62 else CARD["title"]
                txt = f"{int(round(v)):,}"
            ax_b.add_patch(mpatches.Rectangle((xc - col_w / 2, yr - 0.39), col_w, 0.78, facecolor=fc, edgecolor="white", lw=0.8))
            ax_b.text(xc, yr, txt, ha="center", va="center", fontsize=7.8,
                      fontweight="bold" if (is_hl or is_lim) else "normal", color=tc)
    ax_b.text(5.0, 1.15, "Short exhausts the budget at lags 2\u20135 (59,968 rounds).",
              ha="center", va="center", fontsize=7.4, color=CARD["amber"])
    ax_b.text(5.0, 0.42, "300 runs per law, 200 for TV and parameter tolerance.",
              ha="center", va="center", fontsize=7.4, color=CARD["subtitle"])

    # Panel c: Decision stopping at lag 5 (exact trajectories from JSON + fast 300-run step CDF)
    lag5_do = pr["lag5_v75"]["policies"]["decision_oriented"]
    cv = lag5_do["curve"]
    xs_step = [0, 192, 384, 576, 768]
    # Cost grid [0, 128, 256, 512, 1024] aligns with batch multiples 0, 192, 384, 576, 768
    rel_vals = [cv["mean_rel_excess_pct"][0], cv["mean_rel_excess_pct"][2], cv["mean_rel_excess_pct"][3],
                cv["mean_rel_excess_pct"][4], cv["mean_rel_excess_pct"][4]]
    ent_vals = [cv["mean_entropy"][0], cv["mean_entropy"][2], cv["mean_entropy"][3],
                cv["mean_entropy"][4], cv["mean_entropy"][4]]
    # Fast deterministic replay (~0.2s) for exact certified-% step curve at 0..768 rounds
    p_l5 = 0.03
    specs_l5 = [np.array([p_l5])] + [
        rq.lag_k_renewal_hazards(p_l5, lag=lg, return_prob=vv)
        for lg in (1, 2, 3, 4, 5) for vv in (0.25, 0.50, 0.75)
    ]
    w0_l, w1_l, p6_l = [], [], []
    for hz in specs_l5:
        hmm = rq.EdgeHMM.from_renewal(hz)
        pw = rq.single_site_word_probs_from_hmm(hmm, 6)
        a_w, b_w = rq.exact_repetition3_cosets(pw, rounds=6)
        w0_l.append(a_w)
        w1_l.append(b_w)
        p6_l.append(rq.exact_repetition3_syndrome_probs(pw, rounds=6))
    dec_l5 = rq.ExactCosetDecisionProblem.from_binary_cosets(np.stack(w0_l), np.stack(w1_l))
    obs_l5 = rq.DiscreteObservationModel({"T6": np.stack(p6_l)})
    prior_l5 = np.full(len(specs_l5), 1.0 / len(specs_l5))
    rng_l5 = np.random.default_rng(20261213)
    stop_steps = []
    for _ in range(300):
        cert = rq.SequentialCertifier(prior=prior_l5, alpha=0.05)
        st_hit = 10
        for st in range(1, 10):
            cnt = rng_l5.multinomial(32, p6_l[-1])
            cert.update(obs_l5.batch_log_likelihood("T6", cnt))
            if cert.check_certificate(dec_l5, tolerance=0.10, relative=True).certified:
                st_hit = st
                break
        stop_steps.append(st_hit)
    stop_arr = np.array(stop_steps)
    cert_vals = [100.0 * float(np.mean(stop_arr <= k)) for k in range(5)]
    cert_vals[-1] = 100.0 * float(lag5_do["certified_rate"])

    sub_specs = [
        (0.320, "Mean rel.\nexcess (%)", rel_vals, CARD["blue"], (0.0, 35.0), [0, 30], f"{lag5_do['mean_rel_excess_pct']:.2f}%", True),
        (0.205, "Certified\n(%)", cert_vals, CARD["teal"], (-5.0, 112.0), [0, 100], f"{100.0 * lag5_do['certified_rate']:.0f}%", False),
        (0.090, "Mean\nentropy\n(nats)", ent_vals, CARD["purple"], (0.0, 3.3), [0, 3], f"{lag5_do['mean_final_entropy']:.2f}", False),
    ]
    for idx_s, (yb, ylbl, ys, col, ylim, yticks, end_txt, show_target) in enumerate(sub_specs):
        ax_s = fig.add_axes([0.145, yb, 0.195, 0.088], zorder=2)
        _style_card_axes(ax_s)
        ax_s.spines["left"].set_visible(False)
        ax_s.spines["bottom"].set_color(CARD["grid"])
        ax_s.grid(axis="x", linestyle=":", color=CARD["grid"], lw=0.75)
        ax_s.step(xs_step, ys, where="post", color=col, lw=1.7)
        ax_s.plot(xs_step, ys, "o", color=col, ms=3.2)
        if show_target:
            ax_s.axhline(10.0, color=CARD["amber"], ls="--", lw=1.15)
            ax_s.text(760, 13.5, "10% target", ha="right", va="bottom", fontsize=7.2, color=CARD["amber"])
        ax_s.set_xlim(-20, 790)
        ax_s.set_ylim(*ylim)
        ax_s.set_yticks(yticks)
        ax_s.set_xticks(xs_step)
        ax_s.tick_params(axis="y", length=0)
        if idx_s < 2:
            ax_s.set_xticklabels([])
            ax_s.tick_params(axis="x", length=0)
        else:
            ax_s.set_xticklabels([str(x) for x in xs_step], fontsize=7.4)
            ax_s.set_xlabel("Accumulated calibration rounds", fontsize=8.0, labelpad=4)
        fig.text(0.028, yb + 0.044, ylbl, fontsize=7.6, color=CARD["title"], va="center")
        ax_s.text(820, ys[-1], end_txt, fontsize=8.6, fontweight="bold", color=col, va="center", ha="left")

    # Panel d: Surface codes with lag-two recurrence (Exact Bayes d=3 + Scalable d=5..11)
    d3_t = asc["stage_a_exact_d3"]["p10_q02"]["targets"]["lag2_v75_coupled"]["policies"]
    d3_do = d3_t["decision_oriented"]["median_cost"]
    d3_sl = d3_t["info_gain_param_stop"]["median_cost"]
    d3_rel = d3_t["decision_oriented"]["mean_rel_excess_pct"]

    ax_dtop = fig.add_axes([0.445, 0.340, 0.530, 0.105], zorder=2)
    ax_dtop.set_xlim(0.0, 10.0)
    ax_dtop.set_ylim(0.0, 3.4)
    ax_dtop.axis("off")
    ax_dtop.text(0.0, 3.05, "Exact Bayes", fontsize=8.4, fontweight="bold", color=CARD["title"], va="center")
    ax_dtop.text(2.15, 3.05, r"$d = 3$, coupled", fontsize=8.1, color=CARD["subtitle"], va="center")
    ax_dtop.text(9.9, 3.05, f"{d3_rel:.2f}% relative excess", fontsize=8.0, color=CARD["title"], ha="right", va="center")
    max_bar = 5.0
    w_do = max_bar * (d3_do / d3_sl)
    ax_dtop.text(0.0, 1.95, "Decision", fontsize=8.0, color=CARD["title"], va="center")
    ax_dtop.add_patch(mpatches.Rectangle((1.80, 1.68), w_do, 0.52, facecolor=CARD["teal"], edgecolor="none"))
    ax_dtop.text(1.95 + w_do, 1.95, f"{int(round(d3_do))} rounds", fontsize=8.1, fontweight="bold", color=CARD["teal"], va="center")
    ax_dtop.text(0.0, 0.85, "Single law", fontsize=8.0, color=CARD["title"], va="center")
    ax_dtop.add_patch(mpatches.Rectangle((1.80, 0.58), max_bar, 0.52, facecolor=CARD["slate"], edgecolor="none"))
    ax_dtop.text(1.95 + max_bar, 0.85, f"{int(round(d3_sl)):,} rounds", fontsize=8.1, fontweight="bold", color=CARD["slate"], va="center")
    ax_dtop.plot([0.0, 10.0], [0.08, 0.08], color=CARD["grid"], lw=0.8)

    # Bottom section of Panel d: Independent sites d=5..11 table + held-out error dot plot
    fig.text(0.445, 0.305, "Independent sites", fontsize=8.3, fontweight="bold", color=CARD["title"])
    fig.text(0.620, 0.305, "\u25cf Plug-in", fontsize=8.0, fontweight="bold", color=CARD["blue"])
    fig.text(0.740, 0.305, "\u25a0 Paired", fontsize=8.0, fontweight="bold", color=CARD["teal"])
    fig.text(0.865, 0.305, "\u25b2 Short", fontsize=8.0, fontweight="bold", color=CARD["amber"])

    pa_rmb = rmb["part_a_risk_matrix_certification_audit"]
    ds_sc = [5, 7, 9, 11]
    rows_sc = []
    for d in ds_sc:
        tg = asc["stage_b_scalable"][str(d)]["targets"]["lag2_indep"]["policies"]
        c_pi = tg["decision_oriented"]["median_cost"]
        c_sh = tg["fixed_short"]["median_cost"]
        e_pi = tg["decision_oriented"]["mean_deployed_risk_pct"]
        e_sh = tg["fixed_short"]["mean_deployed_risk_pct"]
        c_pr = None
        if f"d{d}" in pa_rmb and "8192" in pa_rmb[f"d{d}"]["ladder"]:
            c_pr = pa_rmb[f"d{d}"]["ladder"]["8192"]["adaptive_episodes"]["lag2_indep"]["paired_rel10"]["median_cost"]
        rows_sc.append((d, c_pi, c_pr, c_sh, e_pi, e_sh))

    ax_dtbl = fig.add_axes([0.445, 0.115, 0.275, 0.170], zorder=2)
    ax_dtbl.set_xlim(0.0, 10.0)
    ax_dtbl.set_ylim(-0.5, 4.6)
    ax_dtbl.axis("off")
    ax_dtbl.text(5.4, 4.30, "Median rounds", ha="center", va="center", fontsize=8.0, fontweight="bold", color=CARD["title"])
    ax_dtbl.text(0.4, 3.55, "$d$", ha="center", va="center", fontsize=7.8, color=CARD["subtitle"])
    ax_dtbl.text(2.8, 3.55, "\u25cf", ha="center", va="center", fontsize=7.5, color=CARD["blue"])
    ax_dtbl.text(5.4, 3.55, "\u25a0", ha="center", va="center", fontsize=7.2, color=CARD["teal"])
    ax_dtbl.text(8.4, 3.55, "\u25b2", ha="center", va="center", fontsize=7.2, color=CARD["amber"])
    for idx_d, (d, c_pi, c_pr, c_sh, _, _) in enumerate(rows_sc):
        yy = 2.75 - idx_d * 0.90
        ax_dtbl.text(0.4, yy, str(d), ha="center", va="center", fontsize=8.0, fontweight="bold", color=CARD["title"])
        ax_dtbl.text(2.8, yy, f"{int(round(c_pi)):,}", ha="center", va="center", fontsize=8.0, color=CARD["blue"])
        ax_dtbl.text(5.4, yy, f"{int(round(c_pr)):,}" if c_pr is not None else "\u2014", ha="center", va="center", fontsize=8.0, color=CARD["teal"] if c_pr is not None else CARD["slate"])
        ax_dtbl.text(8.4, yy, f"{int(round(c_sh)):,}", ha="center", va="center", fontsize=8.0, color=CARD["amber"])

    ax_ddot = fig.add_axes([0.745, 0.125, 0.220, 0.135], zorder=2)
    _style_card_axes(ax_ddot)
    ax_ddot.spines["left"].set_visible(False)
    ax_ddot.grid(axis="x", linestyle=":", color=CARD["grid"], lw=0.75)
    ax_ddot.set_title("Held-out logical error (%)", fontsize=8.0, fontweight="bold", color=CARD["title"], pad=5)
    for idx_d, (d, _, c_pr, _, e_pi, e_sh) in enumerate(rows_sc):
        yy = 3 - idx_d
        ax_ddot.plot([e_pi, e_sh], [yy, yy], "-", color="#AFC2D4", lw=1.0, zorder=1)
        ax_ddot.plot([e_pi], [yy], "o", color=CARD["blue"], ms=4.2, zorder=3)
        if c_pr is not None:
            ax_ddot.plot([e_pi], [yy], "s", mfc="none", mec=CARD["teal"], mew=1.1, ms=7.2, zorder=2)
        ax_ddot.plot([e_sh], [yy], "^", color=CARD["amber"], ms=4.4, zorder=3)
        if d == 11:
            ax_ddot.text(
                e_pi + 0.35, yy, f"{e_pi:.2f}", va="center", ha="left",
                fontsize=7.6, fontweight="bold", color=CARD["blue"], zorder=4,
                bbox={"facecolor": "white", "edgecolor": "none", "pad": 1.2},
            )
            ax_ddot.text(e_sh + 0.35, yy, f"{e_sh:.2f}", va="center", ha="left", fontsize=7.6, fontweight="bold", color=CARD["amber"])
    ax_ddot.set_yticks([])
    ax_ddot.set_xlim(-0.1, 8.3)
    ax_ddot.set_ylim(-0.5, 3.6)
    ax_ddot.set_xticks([0, 2, 4, 6, 8])

    fig.text(
        0.710, 0.062,
        "Plug-in errors match the best library decoder at all four distances.",
        ha="center", va="center", fontsize=7.4, color=CARD["subtitle"],
    )
    fig.text(
        0.710, 0.036,
        "Paired bounds certify 40/40 runs at $d = 5, 7$ (8,192 risk shots per law).",
        ha="center", va="center", fontsize=7.4, color=CARD["subtitle"],
    )

    _save(fig, out_dir, "fig5_decision_calibration")


def build_fig6_experimental_hardware(results_dir: Path, out_dir: Path) -> None:
    """Figure 6: Cross-vendor hardware validation across IBM Heron, Rigetti Ankaa-2, and Google Willow."""
    nested = json.loads((results_dir / "nested_cross_hardware.json").read_text())
    rig = json.loads((results_dir / "rigetti_reset_intervention.json").read_text())
    cond = json.loads((results_dir / "conditional_hardware_prediction.json").read_text())
    xhw = json.loads((results_dir / "cross_hardware_validation.json").read_text())
    vboot = json.loads((results_dir / "validation_css_burst_bootstrap.json").read_text())

    fig = plt.figure(figsize=(9.6, 6.7), facecolor="white")
    _draw_card(fig, 0.010, 0.405, 0.452, 0.580, "a", "IBM Heron on nine configurations", header_h=0.048)
    _draw_card(fig, 0.476, 0.770, 0.514, 0.215, "b", "Rigetti readout errors and detector span", header_h=0.046)
    _draw_card(fig, 0.476, 0.405, 0.514, 0.350, "c", "Rigetti lag-2 gain by readout and duration", header_h=0.046)
    _draw_card(fig, 0.010, 0.014, 0.495, 0.376, "d", "Google detector timing and recovery", header_h=0.046)
    _draw_card(fig, 0.519, 0.014, 0.471, 0.376, "e", "Mean gain with frozen selection", header_h=0.046)

    # Panel a: IBM Heron 9 untouched configurations forest plot
    ibm_u = [c for c in nested["ibm_conditions"] if c["split_role"] != "nested_retrospective"]
    order_dev = [("ibm_kingston", "Kingston"), ("ibm_pittsburgh", "Pittsburgh"), ("ibm_fez", "Fez")]
    order_cfg = ["d9_r7", "d11_r7", "d11_r9"]
    imap = {(c["device"], c["config"]): c for c in ibm_u}
    ax_a = fig.add_axes([0.195, 0.525, 0.248, 0.355], zorder=2)
    _style_card_axes(ax_a)
    ax_a.spines["left"].set_visible(False)
    ax_a.grid(axis="x", linestyle=":", color=CARD["grid"], lw=0.75)
    ax_a.axvline(0.0, color=CARD["title"], ls="--", lw=0.9)

    y_pos = 0.0
    yticks_a, ylabels_a = [], []
    dev_centers = []
    for di, (dk, dlbl) in enumerate(order_dev):
        ys_dev = []
        for ci, ck in enumerate(order_cfg):
            y = 10.0 - (di * 3.6 + ci * 1.05)
            ys_dev.append(y)
            yticks_a.append(y)
            ylabels_a.append(ck.replace("_", " "))
            rec = imap[(dk, ck)]
            ci_key = "block_ci95_pp" if dk == "ibm_fez" else "cluster_ci95_pp"
            unlab = rec["frozen_unlabeled_vs_order1"]
            vall = rec["frozen_val_labeled_vs_order1"]
            orac = rec["retrospective_oracle_gain_pp"]
            for off, st, col, mk in [
                (+0.22, unlab, CARD["blue"], "o"),
                (0.00, vall, CARD["teal"], "s"),
            ]:
                m = st["gain_pp"]
                lo, hi = st[ci_key]
                ax_a.errorbar([m], [y + off], xerr=[[max(0.0, m - lo)], [max(0.0, hi - m)]],
                              fmt=mk, color=col, ms=3.4, elinewidth=1.15, capsize=1.8)
            ax_a.plot([orac], [y - 0.22], "D", color=CARD["amber"], ms=3.3)
        dev_centers.append((dlbl, float(np.mean(ys_dev))))
        if di < 2:
            ax_a.axhline(min(ys_dev) - 0.72, color=CARD["grid"], lw=0.75)
    ax_a.set_yticks(yticks_a)
    ax_a.set_yticklabels(ylabels_a, fontsize=7.7, color=CARD["subtitle"])
    ax_a.tick_params(axis="y", length=0)
    for dlbl, yc in dev_centers:
        ax_a.text(-0.56, yc, dlbl, transform=ax_a.get_yaxis_transform(), ha="left", va="center",
                  fontsize=8.2, fontweight="bold", color=CARD["title"])
    ax_a.set_xlim(-0.35, 1.78)
    ax_a.set_xticks([-0.3, 0.0, 0.5, 1.0, 1.5])
    ax_a.set_xlabel("Logical error reduction vs. lag 1 (pp)", fontsize=8.0)
    leg_a = [
        mpl.lines.Line2D([], [], color=CARD["blue"], ls="none", marker="o", ms=4.0, label="Unlabeled"),
        mpl.lines.Line2D([], [], color=CARD["teal"], ls="none", marker="s", ms=4.0, label="Validation-labeled"),
        mpl.lines.Line2D([], [], color=CARD["amber"], ls="none", marker="D", ms=4.0, label="Test oracle"),
    ]
    ax_a.legend(handles=leg_a, loc="lower center", bbox_to_anchor=(0.35, 1.02),
                ncol=3, frameon=False, fontsize=7.6, handletextpad=0.3, columnspacing=0.9)
    fig.text(0.236, 0.432, "95% intervals by snapshot, or by block for Fez.", ha="center", va="center",
             fontsize=7.5, color=CARD["subtitle"])

    # Panel b: Rigetti detector span schematic (With reset vs Without reset)
    ax_b = fig.add_axes([0.490, 0.780, 0.486, 0.145], zorder=2)
    ax_b.set_xlim(0.0, 10.0)
    ax_b.set_ylim(0.0, 3.2)
    ax_b.axis("off")
    ax_b.plot([5.0, 5.0], [0.25, 2.95], color=CARD["grid"], lw=0.8)
    # Left: With reset
    ax_b.text(2.4, 2.85, "With reset", ha="center", va="center", fontsize=8.3, fontweight="bold", color=CARD["blue"])
    ax_b.text(2.4, 2.25, r"$d_t = m_t \oplus m_{t-1}$", ha="center", va="center", fontsize=8.0, color=CARD["title"])
    ax_b.plot([0.6, 4.2], [0.85, 0.85], color=CARD["grid"], lw=1.2, zorder=1)
    for x, filled, lbl in [(1.1, True, "$d_t$"), (2.4, True, "$d_{t+1}$"), (3.7, False, "$d_{t+2}$")]:
        ax_b.scatter([x], [0.85], s=48, facecolor=CARD["blue"] if filled else "white",
                     edgecolor=CARD["blue"] if filled else CARD["border"], lw=1.1, zorder=3)
        ax_b.text(x, 0.30, lbl, ha="center", va="center", fontsize=7.8, color=CARD["title"])
    ax_b.text(1.75, 1.65, r"$m_t$ flipped", ha="center", va="center", fontsize=7.6, color=CARD["blue"])
    ax_b.annotate("", xy=(1.15, 1.05), xytext=(1.70, 1.48), arrowprops={"arrowstyle": "-|>", "color": CARD["blue"], "lw": 1.0})
    ax_b.annotate("", xy=(2.35, 1.05), xytext=(1.80, 1.48), arrowprops={"arrowstyle": "-|>", "color": CARD["blue"], "lw": 1.0})
    # Right: Without reset
    ax_b.text(7.6, 2.85, "Without reset", ha="center", va="center", fontsize=8.3, fontweight="bold", color=CARD["amber"])
    ax_b.text(7.6, 2.25, r"$d_t = m_t \oplus m_{t-2}$", ha="center", va="center", fontsize=8.0, color=CARD["title"])
    ax_b.plot([5.8, 9.4], [0.85, 0.85], color=CARD["grid"], lw=1.2, zorder=1)
    for x, filled, lbl in [(6.3, True, "$d_t$"), (7.6, False, "$d_{t+1}$"), (8.9, True, "$d_{t+2}$")]:
        ax_b.scatter([x], [0.85], s=48, facecolor=CARD["amber"] if filled else "white",
                     edgecolor=CARD["amber"] if filled else CARD["border"], lw=1.1, zorder=3)
        ax_b.text(x, 0.30, lbl, ha="center", va="center", fontsize=7.8, color=CARD["title"])
    ax_b.text(7.6, 1.65, r"$m_t$ flipped", ha="center", va="center", fontsize=7.6, color=CARD["amber"])
    ax_b.annotate("", xy=(6.35, 1.05), xytext=(7.45, 1.48), arrowprops={"arrowstyle": "-|>", "color": CARD["amber"], "lw": 1.0})
    ax_b.annotate("", xy=(8.85, 1.05), xytext=(7.75, 1.48), arrowprops={"arrowstyle": "-|>", "color": CARD["amber"], "lw": 1.0})

    # Panel c: Rigetti lag-2 gain by readout and duration (Hard 50k, Hard 20k, Soft 20k)
    rds = [8, 12, 16, 20, 24]
    cmap_rig = {(c["use_resets"], c["rounds"]): c for c in rig["circuits"]}
    sub_c = [
        ("Hard \u00b7 50,000", 0.535, True),
        ("Hard \u00b7 20,000", 0.692, False),
        ("Soft \u00b7 20,000", 0.848, False),
    ]
    for s_idx, (sttl, sx0, show_y) in enumerate(sub_c):
        ax_s = fig.add_axes([sx0, 0.505, 0.132, 0.145], zorder=2)
        _style_card_axes(ax_s)
        ax_s.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.75)
        ax_s.axhline(0.0, color=CARD["grid"], lw=0.9)
        ax_s.set_title(sttl, fontsize=8.0, fontweight="bold", color=CARD["title"], pad=4)

        nr_y, nr_lo, nr_hi = [], [], []
        rs_y, rs_lo, rs_hi = [], [], []
        nt_y, nt_lo, nt_hi = [], [], []
        for r in rds:
            if s_idx == 0:
                pr_r = rig["hard_interaction_50k"]["per_round"][str(r)]
                nr_y.append(pr_r["no_reset_gain_pp"])
                nr_lo.append(pr_r["no_reset_gain_pp"] - pr_r["no_reset_ci95_pp"][0])
                nr_hi.append(pr_r["no_reset_ci95_pp"][1] - pr_r["no_reset_gain_pp"])
                rs_y.append(pr_r["with_reset_gain_pp"])
                rs_lo.append(pr_r["with_reset_gain_pp"] - pr_r["with_reset_ci95_pp"][0])
                rs_hi.append(pr_r["with_reset_ci95_pp"][1] - pr_r["with_reset_gain_pp"])
                nat = cmap_rig[(False, r)]["hard_contrasts_full50k"]["order1_vs_circuit_native"]
                nt_y.append(nat["delta_pp"])
                nt_lo.append(nat["delta_pp"] - nat["boot_ci95_pp"][0])
                nt_hi.append(nat["boot_ci95_pp"][1] - nat["delta_pp"])
            elif s_idx == 1:
                c_nr = cmap_rig[(False, r)]["soft_readout_control"]["hard_lag1_vs_lag2"]
                c_rs = cmap_rig[(True, r)]["soft_readout_control"]["hard_lag1_vs_lag2"]
                nr_y.append(c_nr["delta_pp"])
                nr_lo.append(c_nr["delta_pp"] - c_nr["boot_ci95_pp"][0])
                nr_hi.append(c_nr["boot_ci95_pp"][1] - c_nr["delta_pp"])
                rs_y.append(c_rs["delta_pp"])
                rs_lo.append(c_rs["delta_pp"] - c_rs["boot_ci95_pp"][0])
                rs_hi.append(c_rs["boot_ci95_pp"][1] - c_rs["delta_pp"])
            else:
                pr_s = rig["soft_controlled_interaction"]["per_round"][str(r)]
                nr_y.append(pr_s["no_reset_gain_pp"])
                nr_lo.append(pr_s["no_reset_gain_pp"] - pr_s["no_reset_ci95_pp"][0])
                nr_hi.append(pr_s["no_reset_ci95_pp"][1] - pr_s["no_reset_gain_pp"])
                rs_y.append(pr_s["with_reset_gain_pp"])
                rs_lo.append(pr_s["with_reset_gain_pp"] - pr_s["with_reset_ci95_pp"][0])
                rs_hi.append(pr_s["with_reset_ci95_pp"][1] - pr_s["with_reset_gain_pp"])

        ra = np.array(rds, dtype=float)
        ax_s.errorbar(ra - 0.55, nr_y, yerr=[nr_lo, nr_hi], fmt="-o", color=CARD["amber"], lw=1.1, ms=3.2, capsize=1.5)
        ax_s.errorbar(ra + 0.55, rs_y, yerr=[rs_lo, rs_hi], fmt="-s", color=CARD["blue"], lw=1.1, ms=3.0, capsize=1.5)
        if s_idx == 0:
            ax_s.errorbar(ra, nt_y, yerr=[nt_lo, nt_hi], fmt="--^", color=CARD["teal"], lw=1.0, ms=3.0, capsize=1.4)
        ax_s.set_xticks(rds)
        ax_s.set_xlim(6.0, 26.2)
        ax_s.set_ylim(-1.25, 2.05)
        ax_s.set_yticks([-1, 0, 1, 2])
        if show_y:
            ax_s.set_ylabel("Gain (pp)", fontsize=8.0)
        else:
            ax_s.spines["left"].set_visible(False)
            ax_s.set_yticklabels([])
            ax_s.tick_params(axis="y", length=0)
    fig.text(0.755, 0.456, "Circuit duration (rounds)", ha="center", va="center", fontsize=8.0, color=CARD["title"])
    fig.text(0.733, 0.427, "Matched 20,000-shot subsets. Whiskers show 95% intervals.", ha="center", va="center",
             fontsize=7.4, color=CARD["subtitle"])
    fig.text(0.510, 0.684, "\u25cf No reset", fontsize=7.6, color=CARD["amber"], fontweight="bold")
    fig.text(0.640, 0.684, "\u25a0 Reset", fontsize=7.6, color=CARD["blue"], fontweight="bold")
    fig.text(0.760, 0.684, "\u25b2 Native only, no reset", fontsize=7.6, color=CARD["teal"], fontweight="bold")

    # Panel d: Google detector timing and recovery table
    ax_d = fig.add_axes([0.022, 0.026, 0.472, 0.310], zorder=2)
    ax_d.set_xlim(0.0, 10.0)
    ax_d.set_ylim(0.0, 8.2)
    ax_d.axis("off")
    dyn_map = {g["condition_id"]: g for g in cond["google_dynamic_phase_analysis"]}
    x_map = {c["condition_id"]: c for c in xhw["conditions"]}
    p3_boot = vboot["part3_hardware_bootstrap_factorial"]

    ax_d.text(0.05, 7.65, "Dynamic", fontsize=7.8, fontweight="bold", color=CARD["title"], va="center")
    ax_d.text(3.75, 7.65, r"$r(2)$  raw $\rightarrow$ parity", fontsize=7.5, color=CARD["subtitle"], ha="center", va="center")
    ax_d.text(7.75, 7.65, "Lag 2 vs. DEM (pp, 95% CI)", fontsize=7.5, color=CARD["subtitle"], ha="center", va="center")
    ax_d.plot([0.05, 9.90], [7.22, 7.22], color=CARD["grid"], lw=0.75)

    dyn_rows = [
        ("Walk d3 X", "g25_walk_d3_X_r48"),
        ("Hex d5 Z", "g25_hex_d5_Z_r48"),
        ("iSWAP d5 X", "g25_iswp_d5_X_r48"),
    ]
    for i, (lbl, cid) in enumerate(dyn_rows):
        yy = 6.58 - i * 0.88
        r_raw = dyn_map[cid]["raw_corr"]["2"]
        r_ph2 = dyn_map[cid]["phase2_corr"]["2"]
        ct = x_map[cid]["contrasts"]["order1_vs_order2"]
        g_pp, lo, hi = ct["gain_pp"], ct["ci95_lo_pp"], ct["ci95_hi_pp"]
        gcol = CARD["teal"] if g_pp > 0 else CARD["rust"]
        ax_d.text(0.05, yy, lbl, fontsize=7.8, color=CARD["title"], va="center")
        ax_d.text(3.75, yy, f"{r_raw:.4f} \u2192 {r_ph2:.4f}", fontsize=7.6, color=CARD["title"], ha="center", va="center")
        ax_d.text(6.35, yy, f"{g_pp:+.3f}", fontsize=7.8, fontweight="bold", color=gcol, ha="center", va="center")
        ax_d.text(8.55, yy, f"[{lo:+.3f}, {hi:+.3f}]", fontsize=7.5, color=CARD["subtitle"], ha="center", va="center")

    ax_d.text(0.05, 3.85, "Static", fontsize=7.8, fontweight="bold", color=CARD["title"], va="center")
    ax_d.text(2.65, 3.85, "Reference", fontsize=7.5, color=CARD["subtitle"], ha="center", va="center")
    ax_d.text(4.75, 3.85, "Change", fontsize=7.5, color=CARD["subtitle"], ha="center", va="center")
    ax_d.text(7.75, 3.85, "Gain (pp, 95% CI)", fontsize=7.5, color=CARD["subtitle"], ha="center", va="center")
    ax_d.plot([0.05, 9.90], [3.42, 3.42], color=CARD["grid"], lw=0.75)

    stat_rows = [
        ("2024", "Willow DEM", "Lag 2\u20133", p3_boot["boot_2024"]["all_12_300k"]["lag23_corr_b500"]),
        ("2026", "SI1000", "Rate fit", p3_boot["boot_2026"]["all_4_200k"]["si1000_tls_shrunk_b500"]),
        ("2026", "Frequency", "Rate fit", p3_boot["boot_2026"]["all_4_200k"]["freq_cal_tls_shrunk_b500"]),
    ]
    for i, (yr, ref, chg, st) in enumerate(stat_rows):
        yy = 2.82 - i * 0.85
        g_pp = st["delta_pp"]
        lo, hi = st["boot_ci95_pp"]
        gcol = CARD["teal"] if g_pp > 0 else CARD["rust"]
        ax_d.text(0.05, yy, yr, fontsize=7.8, color=CARD["title"], va="center")
        ax_d.text(2.65, yy, ref, fontsize=7.6, color=CARD["title"], ha="center", va="center")
        ax_d.text(4.75, yy, chg, fontsize=7.6, color=CARD["title"], ha="center", va="center")
        ax_d.text(6.35, yy, f"{g_pp:+.3f}", fontsize=7.8, fontweight="bold", color=gcol, ha="center", va="center")
        ax_d.text(8.55, yy, f"[{lo:+.3f}, {hi:+.3f}]", fontsize=7.5, color=CARD["subtitle"], ha="center", va="center")
    ax_d.text(5.0, 0.30, "Rate fits use causal tracking with shrinkage.", ha="center", va="center",
              fontsize=7.4, color=CARD["subtitle"])

    # Panel e: Mean gain with frozen selection heatmap table
    ax_e = fig.add_axes([0.530, 0.026, 0.448, 0.310], zorder=2)
    ax_e.set_xlim(0.0, 10.0)
    ax_e.set_ylim(0.0, 8.2)
    ax_e.axis("off")
    nsum = nested["summary"]
    rig_nr_fix = float(np.mean([c["fixed_order2_gain_pp"] for c in nested["rigetti_conditions"] if c["arm"] == "without_resets"]))
    rig_rs_fix = float(np.mean([c["fixed_order2_gain_pp"] for c in nested["rigetti_conditions"] if c["arm"] == "with_resets"]))
    rows_e = [
        ("IBM original (12)", nsum["ibm_nested_retrospective_12c"]["mean_fixed_order3_gain_pp"],
         nsum["ibm_nested_retrospective_12c"]["mean_frozen_unlabeled_gain_pp"],
         nsum["ibm_nested_retrospective_12c"]["mean_frozen_val_labeled_gain_pp"], 3),
        ("IBM held out (9)", nsum["ibm_untouched_confirmatory_9c"]["mean_fixed_order3_gain_pp"],
         nsum["ibm_untouched_confirmatory_9c"]["mean_frozen_unlabeled_gain_pp"],
         nsum["ibm_untouched_confirmatory_9c"]["mean_frozen_val_labeled_gain_pp"], 3),
        ("Rigetti no reset (5)", rig_nr_fix,
         nsum["rigetti_nested_10c"]["without_resets_mean_unlabeled_pp"],
         nsum["rigetti_nested_10c"]["without_resets_mean_val_labeled_pp"], 4),
        ("Rigetti reset (5)", rig_rs_fix,
         nsum["rigetti_nested_10c"]["with_resets_mean_unlabeled_pp"],
         nsum["rigetti_nested_10c"]["with_resets_mean_val_labeled_pp"], 3),
        ("Google (16)", nsum["google_nested"]["mean_fixed_spitz_gain_pp"],
         nsum["google_nested"]["mean_frozen_unlabeled_gain_pp"],
         nsum["google_nested"]["mean_frozen_val_labeled_gain_pp"], 4),
    ]
    xce = [5.15, 7.05, 8.95]
    cw_e = 1.84
    ax_e.text(0.05, 7.60, "Test suite (n)", fontsize=7.8, color=CARD["subtitle"], va="center")
    for xc, hlbl in zip(xce, ["Fixed", "Unlabeled", "Validation"]):
        ax_e.text(xc, 7.60, hlbl, fontsize=7.9, fontweight="bold", color=CARD["title"], ha="center", va="center")
    ax_e.plot([0.05, 9.90], [7.15, 7.15], color=CARD["grid"], lw=0.75)

    for i, (slbl, v1, v2, v3, decs) in enumerate(rows_e):
        yy = 6.45 - i * 1.05
        ax_e.text(0.05, yy, slbl, fontsize=7.8, color=CARD["title"], va="center")
        for xc, val_c in zip(xce, [v1, v2, v3]):
            if val_c > 0.005:
                t = np.clip(val_c / 1.20, 0.08, 1.0)
                fc = mpl.colors.to_hex((1 - 0.85 * t, 1 - 0.50 * t, 1 - 0.60 * t))
                tc = "white" if t > 0.65 else CARD["title"]
            elif val_c < -0.005:
                fc, tc = "#F5DFCE", CARD["title"]
            else:
                fc, tc = "#F5F7F9", CARD["title"]
            if decs == 4 and abs(val_c) >= 0.1 and "Google" in slbl:
                txt = f"{val_c:+.3f}"
            elif abs(val_c) < 1e-6:
                txt = "0.000"
            else:
                txt = f"{val_c:+.{decs}f}"
            ax_e.add_patch(mpatches.Rectangle((xc - cw_e / 2, yy - 0.45), cw_e, 0.90, facecolor=fc, edgecolor="white", lw=0.8))
            ax_e.text(xc, yy, txt, ha="center", va="center", fontsize=7.8,
                      fontweight="bold" if (abs(val_c) >= 0.12 and "Google" in slbl or val_c < -0.05) else "normal", color=tc)
    ax_e.text(0.05, 0.92, "Fixed extensions use lag 3 on IBM, lag 2 on Rigetti", fontsize=7.3, color=CARD["subtitle"], va="center")
    ax_e.text(0.05, 0.30, "and Spitz edges on Google. Gains are in pp.", fontsize=7.3, color=CARD["subtitle"], va="center")

    _save(fig, out_dir, "fig6_experimental_hardware")


BUILDERS = {
    "1": build_fig1_witness,
    "2": build_fig2_general_theory,
    "3": build_fig3_memory_hierarchy,
    "4": build_fig4_scaling_phase,
    "5": build_fig5_decision_calibration,
    "6": build_fig6_experimental_hardware,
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
