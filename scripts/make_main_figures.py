#!/usr/bin/env python3
"""Replot the six main-text figures using ``results/*.json``, ``results/truncation_risks.csv``
and ``renewal_qec.exact``.

Figures produced:
  - ``fig1_witness.pdf`` (+ ``fig1_witness.png``)
  - ``fig2_general_theory.pdf``
  - ``fig3_memory_hierarchy.pdf``
  - ``fig4_scaling_phase_diagram.pdf``
  - ``fig5_decision_calibration.pdf``
  - ``fig6_experimental_hardware.pdf``

Every quantitative panel reads directly from the archived JSON or CSV outputs under
``results/`` (or from exact rational/numerical computations in ``renewal_qec``),
so no multi-GB raw data archives are required to regenerate the main figures.
"""

from __future__ import annotations

import argparse
import csv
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
DEFAULT_OUT_DIR = ROOT / "figures_reproduced"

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
    if out_dir.resolve().is_relative_to((ROOT / "figures").resolve()):
        raise ValueError("Choose a replot directory outside the archived figures/ folder")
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

    # The article groups histories by logical parity, with one column per round.
    pair = rq.stationary_words(rq.LAW_A, 2)
    assert pair == rq.stationary_words(rq.LAW_B, 2)
    support = {w for w, p in rq.stationary_words(rq.LAW_A, 3).items() if p}
    assert support == {w for w, p in rq.stationary_words(rq.LAW_B, 3).items() if p}
    words = sorted(support, key=lambda w: (sum(w) % 2, sum(w), tuple(reversed(w))))
    blue, orange, teal = CARD["blue"], CARD["amber"], CARD["teal"]
    ink = CARD["title"]
    fig = plt.figure(figsize=(9.6, 7.2))
    _draw_card(fig, .005, .605, .35, .39, "a", "Three-qubit repetition code")
    _draw_card(fig, .36, .605, .635, .39, "b", "Different recurrence, identical local statistics")
    _draw_card(fig, .005, .25, .99, .345, "c",
               "Identical syndrome record, two possible logical classes")
    _draw_card(fig, .005, .005, .99, .235, "d", "The optimal recovery reverses")

    def canvas(rect):
        ax = fig.add_axes(rect, zorder=2)
        ax.set(xlim=(0, 1), ylim=(0, 1))
        ax.axis("off")
        return ax

    circuit = canvas([.012, .612, .335, .32])
    circuit.text(.5, .93, "Overlapping stabilizer checks", ha="center", color=ink)
    circuit.plot([.11, .89], [.72, .72], color=ink, lw=1.2)
    for i, x in enumerate((.11, .5, .89), 1):
        circuit.plot([x, x], [.68, .36], ":", color=CARD["border"])
        circuit.scatter(x, .72, s=740, color="#eaf3fa", edgecolor=blue, zorder=3)
        circuit.text(x, .72, rf"$q_{i}$", color=ink, ha="center", va="center", fontsize=13)
        circuit.scatter(x, .33, s=530, color="white", edgecolor=blue, zorder=3)
        a = 2 * np.pi * (i - 1) / 3 + .25
        circuit.plot([x, x, x + .036 * np.sin(a)], [.378, .33, .33 + .049 * np.cos(a)],
                     color=ink, zorder=4, lw=1.1)
        circuit.text(x, .20, rf"$\tau_{i}$", ha="center", color=ink)
    for x, label in ((.305, "$Z_1Z_2$"), (.695, "$Z_2Z_3$")):
        circuit.text(x, .72, label, ha="center", va="center", color=teal,
                     bbox=dict(boxstyle="round,pad=.3", facecolor="#edf7f5", edgecolor=teal))
    circuit.text(.5, .106, "Independent fault clocks", ha="center", color=ink, weight="bold")
    circuit.text(.5, .018, r"A fault resets the local age $\tau_i$", ha="center", color=ink)

    law = fig.add_axes([.419, .706, .294, .193], zorder=2)
    _style_card_axes(law)
    for gaps, offset, color, label in ((rq.LAW_A, -.2, blue, "Law A"), (rq.LAW_B, .2, orange, "Law B")):
        x = np.array(list(gaps)) + offset
        law.bar(x, list(map(float, gaps.values())), .36, color=color, label=label)
        for k, v in gaps.items():
            law.text(k + offset, float(v) + .025, str(v), ha="center", color=color, fontsize=8)
    law.set(xticks=[2, 5, 11], yticks=[0, .5, 1], ylim=(0, 1.06),
            ylabel=r"$\Pr(W=w)$", xlabel="Waiting time W (rounds)")
    law.legend(ncol=2, loc="lower left", bbox_to_anchor=(0, .995), frameon=False, borderaxespad=0)
    joint = canvas([.745, .663, .237, .26])
    joint.text(.5, .93, "Shared single-site law", ha="center", color=ink, weight="bold")
    joint.text(.52, .82, "$Z_{i,t+1}$", ha="center", color=ink)
    joint.text(.075, .455, "$Z_{i,t}$", ha="center", color=ink, rotation=90)
    for j, x in enumerate((.37, .67)):
        joint.text(x, .73, str(j), ha="center", color=ink)
        for i, y in enumerate((.56, .33)):
            if j == 0:
                joint.text(.16, y, str(i), ha="center", va="center", color=ink)
            mass = pair.get((i, j), 0)
            joint.add_patch(mpatches.Rectangle((x - .148, y - .113), .296, .226,
                                              color="#dceaf5" if mass else "#f3f5f6"))
            joint.text(x, y, str(mass), ha="center", va="center", color=ink, fontsize=10)
    joint.text(.5, .07, f"{sum(bool(p) for p in pair.values())**3} three-qubit pairs at {pair[0, 0]**3}",
               color=ink, ha="center")
    fig.text(.676, .621, r"Same $p=1/3$ and $r_1=0$; different $r_2$", ha="center", color=ink)

    grid = canvas([.016, .255, .968, .278])
    for start, end, label, color in ((0, .39, "Identity I (even parity)", "#f2f6fa"),
                                     (.40, 1, "Logical flip $X_L$ (odd parity)", "#e8f4f0")):
        grid.add_patch(mpatches.Rectangle((start, .17), end-start, .825, color=color))
        grid.text((start + end)/2, .87, label, color=ink, weight="bold", ha="center")
    for k, (word, x) in enumerate(zip(words, (.112, .294, .52, .70, .88), strict=True)):
        for i, y in enumerate((.64, .51, .38), 1):
            if k in (0, 2):
                grid.text(x-.074, y, rf"$q_{i}$", color=ink, va="center", ha="right")
            grid.plot([x-.044, x+.044], [y, y], color=CARD["border"], alpha=.65)
            for j, bit in enumerate(word):
                col = x + .044*(j-1)
                if i == 1:
                    grid.text(col, .73, str(j+1), color=ink, ha="center", fontsize=7)
                grid.scatter(col, y, s=36, color=teal if bit else "white",
                             edgecolor=teal if bit else CARD["border"], zorder=3)
        grid.text(x, .225, "".join(map(str, word)), ha="center", color=ink)
    grid.scatter(.014, .08, color=teal, s=36)
    grid.text(.03, .08, "Physical X fault", color=ink, va="center")
    grid.text(.985, .08, "All five histories yield y = (00, 00, 00)", color=ink, ha="right", va="center")

    bars = canvas([.016, .008, .968, .173])
    bars.text(.47, .90, "50% decision boundary", ha="center", color=ink, fontsize=8)
    bars.text(.895, .90, "Optimal recovery", ha="center", color=ink, fontsize=8)
    for label, y, post, moments, color in (("A", .72, post_a, mom_a, blue), ("B", .39, post_b, mom_b, orange)):
        pi = float(post["p_I"])
        bars.text(.01, y+.02, f"Law {label}", weight="bold", color=color)
        bars.text(.01, y-.11, f"$C_2$ = {moments[1][2]}", color=ink, fontsize=8)
        for left, width, name, bg, fg in ((0, pi, "$I$", "#e1e9ef", ink), (pi, 1-pi, "$X_L$", teal, "white")):
            bars.add_patch(mpatches.Rectangle((.19+.56*left, y-.13), .56*width, .26, color=bg))
            bars.text(.19+.56*(left+.5*width), y, f"{name}   {100*width:.1f}%", color=fg,
                      weight="bold", ha="center", va="center")
        bars.text(.895, y, "Apply $I$" if pi > .5 else "Apply $X_L$", color=ink if pi > .5 else teal,
                  weight="bold", va="center", ha="center", fontsize=11)
    bars.plot([.47, .47], [.22, .86], "--", color=ink, lw=1)
    bars.text(.5, .056, rf"Any common decoder incurs worst-case excess risk $\geq$ {mm_pct:.2f} percentage points.",
              weight="bold", ha="center", color=ink)

    _save(fig, out_dir, "fig1_witness", also_png=also_png)


def build_fig2_general_theory(results_dir: Path, out_dir: Path) -> None:
    """Figure 2: Arbitrary-horizon minimax risk (Theorem 1), CSS classes (Theorem 2),
    readout competition (Theorem S2 / Corollary S3), spatial pair geometry (Proposition S1),
    and circuit-level survival (Experiment 21)."""
    gen = json.loads((results_dir / "general_theory_and_calibration.json").read_text())
    nc = json.loads((results_dir / "noisy_and_correlated_theory.json").read_text())
    sm = json.loads((results_dir / "spatial_mechanism_transition.json").read_text())
    cl = json.loads((results_dir / "circuit_level_robustness.json").read_text())

    fig = plt.figure(figsize=(9.2, 8.2), facecolor="white")
    _draw_card(fig, 0.012, 0.682, 0.480, 0.306, "a", "Memory beyond the calibration window", header_h=0.040)
    _draw_card(fig, 0.508, 0.682, 0.480, 0.306, "b", "An unavoidable relative penalty", header_h=0.040)
    _draw_card(fig, 0.012, 0.348, 0.480, 0.320, "c", "Two leading logical explanations", header_h=0.040)
    _draw_card(fig, 0.508, 0.348, 0.480, 0.320, "d", "Competition with readout errors", header_h=0.040)
    _draw_card(fig, 0.012, 0.012, 0.480, 0.322, "e", "Pair geometry changes the mechanism", header_h=0.040)
    _draw_card(fig, 0.508, 0.012, 0.480, 0.322, "f", "Survival in noisy circuits", header_h=0.040)

    # Panel a: Memory beyond calibration window (K=4 schematic)
    ax_a = fig.add_axes([0.025, 0.692, 0.454, 0.246], zorder=2)
    ax_a.set_xlim(0.4, 5.6)
    ax_a.set_ylim(0.0, 4.4)
    ax_a.axis("off")
    ax_a.plot([0.85, 4.15], [3.75, 3.75], color=CARD["blue"], lw=1.3)
    ax_a.plot([0.85, 0.85], [3.58, 3.75], color=CARD["blue"], lw=1.3)
    ax_a.plot([4.15, 4.15], [3.58, 3.75], color=CARD["blue"], lw=1.3)
    ax_a.text(2.50, 3.95, "Calibration window ($K = 4$)", ha="center", va="bottom", fontsize=8.0, color=CARD["blue"])
    ax_a.plot([1.0, 5.0], [2.55, 2.55], color="#9BB3C4", lw=1.2, zorder=1)
    for t in range(1, 6):
        hit = t in (1, 5)
        ax_a.scatter([t], [2.55], s=140, facecolor=CARD["teal"] if hit else "white",
                     edgecolor=CARD["teal"] if hit else "#8DA4B8", lw=1.3, zorder=3)
        ax_a.text(t, 3.05, str(t), ha="center", va="bottom", fontsize=8.2, color=CARD["title"])
    ax_a.annotate("", xy=(4.95, 2.38), xytext=(1.05, 2.38),
                  arrowprops={"arrowstyle": "->", "connectionstyle": "arc3,rad=0.14", "color": CARD["teal"], "lw": 1.3})
    ax_a.text(3.0, 1.92, r"Lag-$K$ recurrence $v = r_K$", ha="center", va="top", fontsize=8.0, color=CARD["teal"])
    ax_a.plot([1.85, 5.15], [1.22, 1.22], color=CARD["amber"], lw=1.3)
    ax_a.plot([1.85, 1.85], [1.22, 1.38], color=CARD["amber"], lw=1.3)
    ax_a.plot([5.15, 5.15], [1.22, 1.38], color=CARD["amber"], lw=1.3)
    ax_a.text(3.0, 0.96, "Shifted calibration window", ha="center", va="top", fontsize=7.9, color=CARD["amber"])
    ax_a.text(3.0, 0.25, r"$r_1 = \cdots = r_{K-1} = 0$; same $p$, different $v$",
              ha="center", va="center", fontsize=8.0, color=CARD["title"])

    # Panel b: Horizon-K unavoidable relative penalty 10/(21K - 7)
    ax_b = fig.add_axes([0.580, 0.742, 0.388, 0.168], zorder=2)
    _style_card_axes(ax_b)
    ax_b.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.75)
    ks = np.array([2, 3, 4, 5, 6], dtype=int)
    k_cont = np.linspace(2.0, 6.0, 80)
    ax_b.plot(k_cont, 100.0 * 10.0 / (21.0 * k_cont - 7.0), "-", color=CARD["title"], lw=1.8)
    mm = gen["part_b_arbitrary_horizon_K"]["d3_unconditional_minimax_vA_p_vB_075"]
    for p_val, lbl, col, mk in [
        (0.001, r"$p = 10^{-3}$", CARD["teal"], "o"),
        (0.01, r"$p = 10^{-2}$", CARD["amber"], "s"),
        (0.03, r"$p = 0.03$", CARD["rust"], "^"),
    ]:
        ys = [100.0 * next(r for r in mm[str(k)] if abs(r["p"] - p_val) < 1e-9)["minimax_rel_excess"] for k in ks]
        ax_b.plot(ks, ys, marker=mk, linestyle="none", ms=4.6, mfc="white", mec=col, mew=1.2, label=lbl, zorder=5)
    ax_b.text(2.35, 30.2, "28.6%", fontsize=8.1, fontweight="bold", color=CARD["blue"])
    ax_b.text(6.05, 4.5, "8.4%", fontsize=8.1, fontweight="bold", color=CARD["blue"], ha="right")
    ax_b.set_title("Low-rate limit $10 / (21K - 7)$", fontsize=8.1, color=CARD["title"], pad=5)
    ax_b.set_xlabel("Calibration horizon $K$", fontsize=8.0)
    ax_b.set_ylabel("Relative excess risk (%)", fontsize=8.0)
    ax_b.set_xticks(ks)
    ax_b.set_xlim(1.75, 6.25)
    ax_b.set_ylim(0.0, 34.0)
    ax_b.legend(frameon=False, loc="upper right", ncol=3, fontsize=7.0, handletextpad=0.2, columnspacing=0.6)

    # Panel c: Two leading logical explanations for odd X-distance d_X = 2m + 1
    ax_c = fig.add_axes([0.025, 0.358, 0.454, 0.258], zorder=2)
    ax_c.set_xlim(0.0, 10.0)
    ax_c.set_ylim(0.0, 5.4)
    ax_c.axis("off")
    ax_c.text(5.0, 4.95, r"Odd $X$-distance $d_X = 2m + 1$", ha="center", va="center", fontsize=8.3, color=CARD["title"])
    for xoff, clbl, ccol, r1_hits, rk_hits in [
        (0.8, "Class 0", CARD["slate"], [0, 1], [2]),
        (5.6, r"Class $\ell(\bar{L})$", CARD["teal"], [2, 3, 4], [2]),
    ]:
        ax_c.text(xoff + 1.8, 4.15, clbl, ha="center", va="center", fontsize=8.4, fontweight="bold", color=ccol)
        for seg_x1, seg_x2, slbl, scol in [
            (xoff + 0.0, xoff + 1.1, "$S_1$", CARD["blue"]),
            (xoff + 1.5, xoff + 2.1, "$S_2$", CARD["amber"]),
            (xoff + 2.5, xoff + 3.6, "$R$", CARD["teal"]),
        ]:
            ax_c.plot([seg_x1, seg_x2], [3.35, 3.35], color=scol, lw=1.2)
            ax_c.text(0.5 * (seg_x1 + seg_x2), 3.55, slbl, ha="center", va="bottom", fontsize=7.8, color=scol)
        for row_y, rlbl, hits in [(2.55, "$1$", r1_hits), (1.55, "$K+1$", rk_hits)]:
            ax_c.text(xoff - 0.18, row_y, rlbl, ha="right", va="center", fontsize=7.6, color=CARD["title"])
            xs_q = [xoff + 0.2 + 0.8 * j for j in range(5)]
            ax_c.plot([xs_q[0], xs_q[-1]], [row_y, row_y], color="#B7C8D6", lw=0.9, zorder=1)
            for j, xq in enumerate(xs_q):
                hit = j in hits
                ax_c.scatter([xq], [row_y], s=68, facecolor=ccol if hit else "white",
                             edgecolor=ccol if hit else "#8DA4B8", lw=1.0, zorder=3)
    ax_c.text(5.0, 0.45, r"Same syndrome; both touch $m + 1$ distinct sites",
              ha="center", va="center", fontsize=8.1, fontweight="bold", color=CARD["title"])

    # Panel d: Competition with readout errors kappa = q^{K mu_min} / p
    ax_d = fig.add_axes([0.580, 0.412, 0.388, 0.168], zorder=2)
    _style_card_axes(ax_d)
    ax_d.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.75)
    ks_nc = nc["part_b_joint_scaling_and_disappearance"]["kappa_sweeps"]
    for tag, lbl, col, mk in [
        ("rep3_K2", r"Rep., $p = 10^{-5}$", CARD["blue"], "o"),
        ("surf9_K2", r"Surf., $p = 10^{-4}$", CARD["amber"], "s"),
    ]:
        rows = ks_nc[tag]["rows"]
        ax_d.plot([r["kappa"] for r in rows], [r["minimax_rel_excess_pct"] for r in rows],
                  f"-{mk}", color=col, lw=1.45, ms=3.5, label=lbl)
    ax_d.set_title(r"Readout competition: $\kappa = q^{K\mu_{\min}}/p$", fontsize=8.1, color=CARD["purple"], pad=5)
    ax_d.set_xlabel(r"$\kappa$ along $q = (\kappa p)^{1/K}$, $K = 2$", fontsize=8.0)
    ax_d.set_ylabel("Global excess (%)", fontsize=8.0)
    ax_d.set_xlim(-0.04, 2.55)
    ax_d.set_ylim(-0.6, 31.0)
    ax_d.legend(frameon=False, loc="upper right", fontsize=7.4)

    # Panel e: Pair geometry changes the mechanism (Surface [[9,1,3]], d_eff=3 vs 2)
    ax_e = fig.add_axes([0.088, 0.072, 0.386, 0.146], zorder=2)
    _style_card_axes(ax_e)
    ax_e.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.75)
    f_perp = sm["families"]["surf9_perp_pairs_control"]["dense_lambda_sweep"]
    f_par = sm["families"]["surf9_parallel_pairs"]["dense_lambda_sweep"]
    ax_e.axvspan(0.25, 1.0, color="#F7EAE1", alpha=0.85, zorder=0)
    ax_e.plot([r["lambda"] for r in f_perp if r["lambda"] <= 1.26],
              [r["global_rel_excess_pct"] for r in f_perp if r["lambda"] <= 1.26],
              "-o", color=CARD["blue"], lw=1.45, ms=3.4, label=r"Preserving ($d_{\mathrm{eff}}=3$)")
    ax_e.plot([r["lambda"] for r in f_par if r["lambda"] <= 1.26],
              [r["global_rel_excess_pct"] for r in f_par if r["lambda"] <= 1.26],
              "-s", color=CARD["amber"], lw=1.45, ms=3.4, label=r"Reducing ($d_{\mathrm{eff}}=2$)")
    ax_e.set_xlabel(r"Pair amplitude $\lambda = p_{\mathrm{pair}} / p$", fontsize=8.0)
    ax_e.set_ylabel("Global excess (%)", fontsize=8.0)
    ax_e.set_xlim(-0.03, 1.28)
    ax_e.set_ylim(-0.6, 33.5)
    ax_e.legend(frameon=False, loc="upper center", bbox_to_anchor=(0.50, 1.38), ncol=2, fontsize=7.4)

    # Panel f: Survival in noisy Stim circuits (p_base = cp, c=0, 1, 5)
    ax_f = fig.add_axes([0.580, 0.102, 0.388, 0.156], zorder=2)
    _style_card_axes(ax_f)
    ax_f.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.75)
    rep_sw = {round(r["c_ratio"], 2): r["points"] for r in cl["sweeps"]["rep_d3_K2_std"]["by_c"]}
    surf_sw = {round(r["c_ratio"], 2): r["points"] for r in cl["sweeps"]["surf_d3_K2_term_z"]["by_c"]}
    for c_val, ls in [(0.0, "-"), (1.0, "--"), (5.0, ":")]:
        ax_f.loglog([x["p"] for x in rep_sw[c_val]], [max(x["minimax_rel_excess_pct"], 1e-4) for x in rep_sw[c_val]],
                    ls=ls, marker="o", color=CARD["blue"], lw=1.4, ms=3.2)
        ax_f.loglog([x["p"] for x in surf_sw[c_val]], [max(x["minimax_rel_excess_pct"], 1e-4) for x in surf_sw[c_val]],
                    ls=ls, marker="s", color=CARD["amber"], lw=1.4, ms=3.2)
    ax_f.set_xlabel("Stationary fault rate $p$", fontsize=8.0)
    ax_f.set_ylabel("Global excess (%)", fontsize=8.0)
    ax_f.set_ylim(5e-4, 50.0)
    leg_f = [
        mpl.lines.Line2D([], [], color=CARD["blue"], marker="o", ms=3.5, lw=1.3, label="Repetition"),
        mpl.lines.Line2D([], [], color=CARD["amber"], marker="s", ms=3.5, lw=1.3, label="Surface"),
        mpl.lines.Line2D([], [], color=CARD["title"], ls="-", lw=1.3, label="$c=0$"),
        mpl.lines.Line2D([], [], color=CARD["title"], ls="--", lw=1.3, label="$c=1$"),
        mpl.lines.Line2D([], [], color=CARD["title"], ls=":", lw=1.3, label="$c=5$"),
    ]
    ax_f.legend(handles=leg_f, loc="upper center", bbox_to_anchor=(0.48, -0.34), ncol=3, frameon=False, fontsize=7.0)

    _save(fig, out_dir, "fig2_general_theory")


def figure3_distances(results_dir: Path) -> list[dict[str, float]]:
    """The seven ideal-check points in Fig. 3a,b (Section B.5)."""
    with (results_dir / "truncation_risks.csv").open(encoding="utf-8", newline="") as src:
        rows = [dict((k, float(v)) for k, v in row.items()) for row in csv.DictReader(src)]
    points = sorted((r for r in rows if r["K"] == 2 and r["p"] == .03 and 3 <= r["d"] <= 15),
                    key=lambda r: r["d"])
    if [r["d"] for r in points] != list(range(3, 16, 2)):
        raise ValueError("Expected each odd distance 3 through 15 once at K=2, p=0.03")
    for r in points:
        if not np.isclose(r["markov_over_oracle_B"], r["markov_on_B"] / r["oracle_B"],
                          rtol=2e-9, atol=0):
            raise ValueError(f"Inconsistent Markov risk ratio at distance {r['d']}")
    return points


def build_fig3_memory_hierarchy(results_dir: Path, out_dir: Path) -> None:
    """Replot Fig. 3a–h from the exact distance, d=3 and hierarchy archives."""
    points = figure3_distances(results_dir)
    data = json.loads((results_dir / "memory_hierarchy_summary.json").read_text(encoding="utf-8"))
    ex_data = json.loads((results_dir / "exact_bayes_d3_validation.json").read_text(
        encoding="utf-8"))["part_a_exact_bayes_d3"]
    fig = plt.figure(figsize=(7.2, 8.6))
    blue, red, teal = "#206cb0", "#bf493e", "#168672"

    def panel(i: int, title: str) -> plt.Axes:
        row, col = divmod(i, 2)
        x = 0.008 + col * .497
        y = (.758, .476, .264, .052)[row]
        h = (.234, .273, .204, .204)[row]
        _draw_card(fig, x, y, .487, h, "abcdefgh"[i], title, header_h=.035)
        left = .172 if i == 3 else .081
        ax = fig.add_axes([x + left, y + .052, .457 - left, h - .100 - (.018 if i in (2, 3) else 0)])
        _style_card_axes(ax)
        ax.grid(axis="y", color=CARD["grid"], lw=.65, ls=":")
        ax.set_axisbelow(True)
        return ax

    ds = [int(r["d"]) for r in points]
    p, k = points[0]["p"], points[0]["K"]
    exponent = .5 * np.log((1-k*p) / (1-(k+.25)*p))
    for i, (title, ylabel, ys, color, marker) in enumerate([
        ("Cost of calibration uncertainty", "Minimax excess (%)",
         [100*r["minimax_relative"] for r in points], blue, "o"),
        ("Temporal truncation under law B", r"Error ratio $\mathcal{R}_d$",
         [r["markov_over_oracle_B"] for r in points], red, "s"),
    ]):
        ax = panel(i, title)
        ax.plot(ds, ys, marker=marker, lw=1.65, ms=4.6, color=color, mec="white", mew=.5)
        ax.set(xticks=ds, xlabel="Code distance $d$", ylabel=ylabel)
        ax.set_ylim((1, 3.2) if i else (0, 30))
        for j, dx, dy in [(0, 5, -10 if i else 0), (-1, -15, 6)]:
            v = f"{ys[j]:.2f}×" if i else f"{ys[j]:.{1 if j == 0 else 2}f}%"
            ax.annotate(v, (ds[j], ys[j]), xytext=(dx, dy), textcoords="offset points",
                        color=color, fontsize=8, weight="bold")
        note = rf"$(\ln\mathcal{{R}}_d)/d\to {exponent:.4f}\ldots$" if i else r"$D_d\to 0$"
        ax.text(.94, .23 if i else .81, note, ha="right", color=CARD["title"],
                transform=ax.transAxes, fontsize=9)

    ax = panel(2, "Exact logical error")
    ax.text(0, 1.08, r"$d=3,\ T=4,\ q=0.2\%$", transform=ax.transAxes, color=CARD["subtitle"])
    for key, name, c1, c2, m1, m2 in [
        ("lag2_shared_x_t4_q002", "Coupled X", red, blue, "s", "o"),
        ("lag2_indep_z_t4_q002", "Indep. Z", CARD["amber"], teal, "^", "D"),
    ]:
        rows = ex_data["exact_p_sweeps"][key]
        for field, label, color, marker, ls in [
            ("markov_1_pct", "Markov-1", c1, m1, "--"), ("full_pct", "full renewal", c2, m2, "-")
        ]:
            ax.semilogy([100*r["p"] for r in rows], [r[field] for r in rows], ls=ls,
                        marker=marker, color=color, ms=3.6, lw=1.35, label=f"{name}: {label}")
    for r in rows:
        if r["p"] in (.005, .03):
            ax.annotate(f"{r['markov_1_pct']/r['full_pct']:.2f}×", (100*r["p"], r["full_pct"]),
                        xytext=(17, -11 if r["p"] == .03 else 1), textcoords="offset points",
                        color=teal, weight="bold", fontsize=7,
                        arrowprops={"arrowstyle": "->", "color": teal, "lw": .7})
    ax.set(xlabel="Stationary fault rate $p$ (%)", ylabel="Logical error (%)",
           xticks=[.5, 1, 2, 3, 5, 8], xticklabels=["0.5", "1", "2", "3", "5", "8"],
           xlim=(.2, 8.4), ylim=(.035, 32))
    ax.legend(frameon=False, loc="lower right", fontsize=6.15, labelspacing=.1, handletextpad=.3)

    ax = panel(3, "Exact vs. approximate gain")
    paired = ex_data["paired_16384_shots"]
    conditions = [
        ("lag2_shared_x_p05_t4_q002", "Cpl. X, T=4, p=5%"),
        ("lag2_shared_x_t4_q002", "Cpl. X, T=4, p=3%"),
        ("lag2_indep_z_p06_t4_q002", "Ind. Z, T=4, p=6%"),
        ("lag2_indep_z_t4_q002", "Ind. Z, T=4, p=3%"),
        ("lag2_shared_x_t3_q010", "Cpl. X, T=3, q=1%"),
        ("lag2_shared_x_t3_q002", "Cpl. X, T=3, p=3%"),
        ("lag2_indep_z_t3_q002", "Ind. Z, T=3, p=3%"),
        ("lag3_shared_x_t4_q002", "Lag-3 coupled X"),
        ("nominal_shared_x_t3_q002", "Lag-1 control"),
    ]
    records = [paired[k]["decomposition"] for k, _ in conditions]
    approx = [r["fe_trunc_m1_minus_full_samp"] for r in records]
    ys = np.arange(len(records))[::-1]
    ax.barh(ys+.18, [r["intrinsic_trunc_m1_minus_full_exact_pp"] for r in records], .36,
            color=blue, label="Exact Bayes")
    ax.barh(ys-.18, [r["delta_pp"] for r in approx], .36, xerr=[1.96*r["se_pp"] for r in approx],
            color="#80B6DE", error_kw={"elinewidth": .75, "capsize": 1.3}, label="FastExchange")
    ax.set_yticks(ys, [s for _, s in conditions], fontsize=6.25)
    ax.set(xticks=range(7), xlim=(-.1, 6.2), xlabel="Markov-1 minus full renewal (pp)", ylim=(-.5, 8.5))
    ax.tick_params(axis="y", length=0)
    ax.grid(axis="y", visible=False)
    ax.grid(axis="x", ls=":", lw=.65, color=CARD["grid"])
    ax.legend(frameon=False, loc="lower center", bbox_to_anchor=(.45, 1), ncol=2, fontsize=6.6,
              handlelength=1.4, columnspacing=1, handletextpad=.4)

    regimes = [
        ("lag2_shared_x", "Lag-2 recurrence, coupled $X$"),
        ("lag2_indep_x", "Lag-2 recurrence, independent $X$"),
        ("lag3_shared_x", "Lag-3 recurrence, coupled $X$"),
        ("nominal_shared_x", "Bursty control, coupled $X$"),
    ]
    arm_style = {
        "independent": ("Independent", "#7F8C8D", ":", "x", 1.25, 3.8),
        "spatial_only": ("Spatial only", PALETTE["slate"], "--", "^", 1.35, 3.6),
        "markov_1": ("Markov-1", red, "-", "s", 1.75, 4.2),
        "markov_2": ("Markov-2", PALETTE["orange"], "-", "D", 1.60, 3.8),
        "markov_3": ("Markov-3", PALETTE["purple"], "-", "v", 1.60, 3.8),
        "renewal_fit": ("Renewal fit", PALETTE["blue"], "-", "o", 1.80, 4.1),
        "hmm_fit": ("HMM fit", PALETTE["teal"], "--", "P", 1.40, 3.8),
        "oracle": ("Model oracle", "#111111", ":", ".", 1.35, 3.8),
    }
    handles_all: dict[str, mpl.lines.Line2D] = {}
    for i, (key, title) in enumerate(regimes, 4):
        ax = panel(i, title)
        reg = data["regimes"][key]
        ds = reg["spec"]["distances"]
        for arm in reg["arms"]:
            label, color, ls, mk, lw, ms = arm_style[arm]
            vals = [reg["distances"][str(d)]["error_rate_pct"][arm] for d in ds]
            line, = ax.plot(ds, [v["mean_pp"] for v in vals], ls=ls, marker=mk, color=color,
                            lw=lw*.85, ms=ms*.9, label=label)
            if arm in ("markov_1", "renewal_fit") or (i == 6 and arm == "markov_2"):
                ax.fill_between(ds, [v["lo_pp"] for v in vals], [v["hi_pp"] for v in vals],
                                color=color, alpha=.11, lw=0)
            handles_all.setdefault(arm, line)
        ax.set(xticks=ds, xlim=(2.6, 11.85), ylim=(0, [13.2, 7.2, 18, 17][i-4]),
               xlabel="Code distance $d$", ylabel="Logical error (%)")
        if i == 4:
            ax.set_yticks(range(0, 13, 3))
        if i < 7:
            v = reg["distances"]["11"]["error_rate_pct"]
            a, b = (v[k]["mean_pp"] for k in ("markov_1", "renewal_fit"))
            ax.annotate("", (11, a), (11, b), arrowprops={"arrowstyle": "<->", "color": CARD["title"]})
            ax.text(10.78, (a+b)/2, f"{a/b:.1f}×", color=CARD["title"], fontsize=7,
                    ha="right", va="center", weight="bold")
    fig.legend(handles=[handles_all[k] for k in arm_style], loc="lower center",
               ncol=4, frameon=False, fontsize=7.3, labelspacing=.45, handlelength=2)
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
        rat = val["paired_joint_bootstrap_audit"]["regimes"][reg_key]["fss_logistic_quad"]["d5_15"]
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
    """Figure 6: Cross-vendor hardware validation across IBM Heron, Rigetti Ankaa-2, and Google Willow
    (frozen selection, Rigetti native span & soft readout, readout perturbations, and fixed-budget selection)."""
    nested = json.loads((results_dir / "nested_cross_hardware.json").read_text())
    rig = json.loads((results_dir / "rigetti_reset_intervention.json").read_text())
    rd = json.loads((results_dir / "hardware_readout_degradation.json").read_text())
    gs = json.loads((results_dir / "hardware_geometry_selection.json").read_text())

    fig = plt.figure(figsize=(9.4, 8.6), facecolor="white")
    _draw_card(fig, 0.012, 0.678, 0.480, 0.310, "a", "Frozen selection on IBM Heron", header_h=0.040)
    _draw_card(fig, 0.508, 0.678, 0.480, 0.310, "b", "Detector span and native edges", header_h=0.040)
    _draw_card(fig, 0.012, 0.344, 0.480, 0.320, "c", "Readout-noise perturbations", header_h=0.040)
    _draw_card(fig, 0.508, 0.344, 0.480, 0.320, "d", "Matched hard and soft readout", header_h=0.040)
    _draw_card(fig, 0.012, 0.010, 0.480, 0.320, "e", "IBM selection at fixed budget", header_h=0.040)
    _draw_card(fig, 0.508, 0.010, 0.480, 0.320, "f", "Limits of sparse augmentation", header_h=0.040)

    # Panel a: Frozen selection on 9 untouched IBM Heron configurations
    ibm_u = [c for c in nested["ibm_conditions"] if c["split_role"] != "nested_retrospective"]
    order_dev = [("ibm_kingston", "Kingston"), ("ibm_pittsburgh", "Pittsburgh"), ("ibm_fez", "Fez")]
    order_cfg = ["d9_r7", "d11_r7", "d11_r9"]
    imap = {(c["device"], c["config"]): c for c in ibm_u}
    ax_a = fig.add_axes([0.190, 0.728, 0.282, 0.186], zorder=2)
    _style_card_axes(ax_a)
    ax_a.spines["left"].set_visible(False)
    ax_a.grid(axis="x", linestyle=":", color=CARD["grid"], lw=0.75)
    ax_a.axvline(0.0, color=CARD["title"], ls="--", lw=0.9)
    yticks_a, ylabels_a, dev_centers = [], [], []
    for di, (dk, dlbl) in enumerate(order_dev):
        ys_dev = []
        for ci, ck in enumerate(order_cfg):
            y = 10.0 - (di * 3.6 + ci * 1.05)
            ys_dev.append(y)
            yticks_a.append(y)
            ylabels_a.append(ck.replace("_", " "))
            rec = imap[(dk, ck)]
            ci_key = "block_ci95_pp" if dk == "ibm_fez" else "cluster_ci95_pp"
            for off, st, col, mk in [
                (+0.22, rec["frozen_unlabeled_vs_order1"], CARD["blue"], "o"),
                (0.00, rec["frozen_val_labeled_vs_order1"], CARD["teal"], "s"),
            ]:
                m, (lo, hi) = st["gain_pp"], st[ci_key]
                ax_a.errorbar([m], [y + off], xerr=[[max(0.0, m - lo)], [max(0.0, hi - m)]],
                              fmt=mk, color=col, ms=3.2, elinewidth=1.05, capsize=0)
            ax_a.plot([rec["retrospective_oracle_gain_pp"]], [y - 0.22], "D", color=CARD["amber"], ms=3.2)
        dev_centers.append((dlbl, float(np.mean(ys_dev))))
        if di < 2:
            ax_a.axhline(min(ys_dev) - 0.72, color=CARD["grid"], lw=0.75)
    ax_a.set_yticks(yticks_a)
    ax_a.set_yticklabels(ylabels_a, fontsize=7.4, color=CARD["subtitle"])
    ax_a.tick_params(axis="y", length=0)
    for dlbl, yc in dev_centers:
        ax_a.text(-0.58, yc, dlbl, transform=ax_a.get_yaxis_transform(), ha="left", va="center",
                  fontsize=7.9, fontweight="bold", color=CARD["title"])
    ax_a.set_xlim(-0.35, 1.80)
    ax_a.set_xlabel("Gain over lag 1 (pp)", fontsize=7.8)
    leg_a = [
        mpl.lines.Line2D([], [], color=CARD["blue"], ls="none", marker="o", ms=3.8, label="Unlabeled"),
        mpl.lines.Line2D([], [], color=CARD["teal"], ls="none", marker="s", ms=3.8, label="Labeled"),
        mpl.lines.Line2D([], [], color=CARD["amber"], ls="none", marker="D", ms=3.8, label="Best fixed"),
    ]
    ax_a.legend(handles=leg_a, loc="lower center", bbox_to_anchor=(0.32, 1.03), ncol=3, frameon=False, fontsize=7.2)

    # Panel b: Rigetti detector span schematic + 50k native edge comparison
    ax_btop = fig.add_axes([0.520, 0.858, 0.456, 0.086], zorder=2)
    ax_btop.set_xlim(0.0, 10.0)
    ax_btop.set_ylim(0.0, 3.0)
    ax_btop.axis("off")
    for x0, ttl, eq, col, filled_idx in [
        (0.5, "With reset", r"$d_t = m_t \oplus m_{t-1}$", CARD["blue"], (0, 1)),
        (5.5, "Without reset", r"$d_t = m_t \oplus m_{t-2}$", CARD["amber"], (0, 2)),
    ]:
        ax_btop.text(x0 + 1.8, 2.55, ttl, ha="center", va="center", fontsize=7.9, fontweight="bold", color=col)
        ax_btop.text(x0 + 1.8, 1.85, eq, ha="center", va="center", fontsize=7.4, color=CARD["title"])
        xs_n = [x0 + 0.4, x0 + 1.8, x0 + 3.2]
        ax_btop.plot([xs_n[0], xs_n[-1]], [0.80, 0.80], color=CARD["grid"], lw=1.1, zorder=1)
        for j, (xn, lbl) in enumerate(zip(xs_n, ["$d_t$", "$d_{t+1}$", "$d_{t+2}$"])):
            f = j in filled_idx
            ax_btop.scatter([xn], [0.80], s=36, facecolor=col if f else "white",
                            edgecolor=col if f else CARD["border"], lw=1.0, zorder=3)
            ax_btop.text(xn, 0.20, lbl, ha="center", va="center", fontsize=7.2, color=CARD["title"])

    rds = [8, 12, 16, 20, 24]
    cmap_rig = {(c["use_resets"], c["rounds"]): c for c in rig["circuits"]}
    ax_b = fig.add_axes([0.580, 0.722, 0.388, 0.098], zorder=2)
    _style_card_axes(ax_b)
    ax_b.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.75)
    ax_b.axhline(0.0, color=CARD["slate"], lw=0.75)
    ra = np.array(rds, dtype=float)
    nr_y = [rig["hard_interaction_50k"]["per_round"][str(r)]["no_reset_gain_pp"] for r in rds]
    rs_y = [rig["hard_interaction_50k"]["per_round"][str(r)]["with_reset_gain_pp"] for r in rds]
    nt_y = [cmap_rig[(False, r)]["hard_contrasts_full50k"]["order1_vs_circuit_native"]["delta_pp"] for r in rds]
    ax_b.plot(ra - 0.35, nr_y, "-o", color=CARD["amber"], lw=1.35, ms=3.4, label="No reset")
    ax_b.plot(ra + 0.35, rs_y, "-s", color=CARD["blue"], lw=1.35, ms=3.2, label="Reset")
    ax_b.plot(ra, nt_y, "--^", color=CARD["teal"], lw=1.25, ms=3.4, label="Native (87%)")
    ax_b.set_xticks(rds)
    ax_b.set_xlabel("Rounds", fontsize=7.8)
    ax_b.set_ylabel("Gain (pp)", fontsize=7.8)
    ax_b.set_ylim(-0.4, 2.05)
    ax_b.legend(loc="lower center", bbox_to_anchor=(0.48, 1.02), ncol=3, frameon=False, fontsize=7.1, columnspacing=0.8)

    # Panel c: Controlled readout-noise perturbations across Rigetti, IBM, Google
    ax_c = fig.add_axes([0.088, 0.432, 0.386, 0.148], zorder=2)
    _style_card_axes(ax_c)
    ax_c.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.75)
    ax_c.axhline(0.0, color=CARD["slate"], ls=":", lw=0.75)
    s_rd = rd["summary"]
    q_vals = [r["q_add_pct"] for r in s_rd["ibm_o3_curve"]]
    ax_c.plot(q_vals, [r["mean_gain_pp"] for r in s_rd["rigetti_no_reset_curve"]], "-o", color=CARD["amber"], lw=1.5, ms=3.6, label="Rigetti, no reset")
    ax_c.plot(q_vals, [r["mean_gain_pp"] for r in s_rd["rigetti_with_reset_curve"]], "--s", color=CARD["blue"], lw=1.3, ms=3.3, label="Rigetti, reset")
    ax_c.plot(q_vals, [r["mean_gain_pp"] for r in s_rd["ibm_o3_curve"]], "-D", color=CARD["teal"], lw=1.35, ms=3.3, label="IBM, lag 3")
    ax_c.plot(q_vals, [r["mean_gain_pp"] for r in s_rd["google_curve"]], ":^", color=CARD["slate"], lw=1.2, ms=3.3, label="Google controls")
    ax_c.set_xscale("symlog", linthresh=0.1)
    ax_c.set_xticks([0, 0.1, 1, 10])
    ax_c.set_xticklabels(["0", ".1", "1", "10"], fontsize=7.6)
    ax_c.set_xlabel("Added readout error (%)", fontsize=7.8)
    ax_c.set_ylabel("Mean gain (pp)", fontsize=7.8)
    ax_c.set_ylim(-0.45, 4.6)
    ax_c.legend(loc="upper center", bbox_to_anchor=(0.48, -0.32), ncol=2, frameon=False, fontsize=7.1)

    # Panel d: Matched hard and soft readout (20,000 shots/circuit)
    ax_d = fig.add_axes([0.580, 0.432, 0.388, 0.148], zorder=2)
    _style_card_axes(ax_d)
    ax_d.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.75)
    ax_d.axhline(0.0, color=CARD["slate"], lw=0.75)
    for key_r, off, col, ls, mfc, lbl in [
        ("hard_lag1_vs_lag2", -0.35, CARD["amber"], "-", CARD["amber"], "No reset, hard"),
        ("lag2_beyond_soft_s1_vs_s2", -0.35, CARD["amber"], "--", "white", "No reset, soft"),
    ]:
        ys = [cmap_rig[(False, r)]["soft_readout_control"][key_r]["delta_pp"] for r in rds]
        lo = [ys[i] - cmap_rig[(False, r)]["soft_readout_control"][key_r]["boot_ci95_pp"][0] for i, r in enumerate(rds)]
        hi = [cmap_rig[(False, r)]["soft_readout_control"][key_r]["boot_ci95_pp"][1] - ys[i] for i, r in enumerate(rds)]
        ax_d.errorbar(ra + off, ys, yerr=[lo, hi], fmt="o", ls=ls, color=col, mfc=mfc, mec=col, lw=1.25, ms=3.5, capsize=0, label=lbl)
    for key_r, off, col, ls, mfc, lbl in [
        ("hard_lag1_vs_lag2", +0.35, CARD["blue"], "-", CARD["blue"], "Reset, hard"),
        ("lag2_beyond_soft_s1_vs_s2", +0.35, CARD["blue"], "--", "white", "Reset, soft"),
    ]:
        ys = [cmap_rig[(True, r)]["soft_readout_control"][key_r]["delta_pp"] for r in rds]
        lo = [ys[i] - cmap_rig[(True, r)]["soft_readout_control"][key_r]["boot_ci95_pp"][0] for i, r in enumerate(rds)]
        hi = [cmap_rig[(True, r)]["soft_readout_control"][key_r]["boot_ci95_pp"][1] - ys[i] for i, r in enumerate(rds)]
        ax_d.errorbar(ra + off, ys, yerr=[lo, hi], fmt="s", ls=ls, color=col, mfc=mfc, mec=col, lw=1.25, ms=3.3, capsize=0, label=lbl)
    ax_d.set_xticks(rds)
    ax_d.set_xlabel("Rounds (20,000 shots/circuit)", fontsize=7.8)
    ax_d.set_ylabel("Lag-2 gain (pp)", fontsize=7.8)
    ax_d.set_ylim(-1.35, 2.05)
    ax_d.legend(loc="upper center", bbox_to_anchor=(0.48, -0.32), ncol=2, frameon=False, fontsize=7.1)

    # Panel e: IBM selection at fixed budget (10..100%)
    ax_e = fig.add_axes([0.088, 0.105, 0.386, 0.145], zorder=2)
    _style_card_axes(ax_e)
    ax_e.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.75)
    b_ibm = gs["part_b_aggregate_budget_curves"]["ibm_5_swept_configs"]
    f_keys = ["10pct", "20pct", "30pct", "50pct", "75pct", "100pct"]
    xf = [10, 20, 30, 50, 75, 100]
    for mk, lbl, col, ls, mkr in [
        ("unlab_loo_decision", "Leave-one-out", CARD["blue"], "-", "o"),
        ("unlab_add_decision", "Add-one-in", CARD["purple"], "--", "v"),
        ("val_labeled_decision", "Validation", CARD["teal"], "-.", "s"),
        ("strongest_corr", "Probability", CARD["amber"], "-", "^"),
        ("random_matched", "Random", CARD["slate"], ":", "D"),
    ]:
        ax_e.plot(xf, [b_ibm[fk][mk]["mean_gain_pp"] for fk in f_keys], ls=ls, marker=mkr, color=col, lw=1.35, ms=3.4, label=lbl)
    ax_e.axhline(b_ibm["100pct"]["unlab_loo_decision"]["mean_gain_pp"], color=CARD["title"], ls=":", lw=0.9, label="Full graph")
    ax_e.set_xticks([10, 20, 50, 100])
    ax_e.set_xlabel("Candidate edges retained (%)", fontsize=7.8)
    ax_e.set_ylabel("Mean gain (pp)", fontsize=7.8)
    ax_e.set_ylim(0.0, 0.58)
    ax_e.legend(loc="upper center", bbox_to_anchor=(0.48, -0.32), ncol=3, frameon=False, fontsize=6.8, columnspacing=0.7)

    # Panel f: Limits of sparse augmentation (Rigetti no-reset & Google SI1000)
    ax_f1 = fig.add_axes([0.572, 0.105, 0.180, 0.140], zorder=2)
    ax_f2 = fig.add_axes([0.790, 0.105, 0.180, 0.140], zorder=2)
    b_rig = gs["part_b_aggregate_budget_curves"]["rigetti_3_no_reset_configs"]
    g_si = next(c for c in gs["google_conditions"] if c["condition_id"] == "g26_SI1000_rl_Z")["budget_sweep"]
    _style_card_axes(ax_f1)
    ax_f1.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.75)
    ax_f1.axhline(0.0, color=CARD["slate"], lw=0.75)
    ax_f1.axhline(b_rig["100pct"]["unlab_loo_decision"]["mean_gain_pp"], color=CARD["title"], ls=":", lw=0.85)
    ax_f1.plot(xf, [b_rig[fk]["unlab_loo_decision"]["mean_gain_pp"] for fk in f_keys], "-o", color=CARD["blue"], lw=1.35, ms=3.2, label="LOO")
    ax_f1.plot(xf, [b_rig[fk]["strongest_corr"]["mean_gain_pp"] for fk in f_keys], "-^", color=CARD["amber"], lw=1.35, ms=3.2, label="Probability")
    ax_f1.set_title("Rigetti, no reset", fontsize=7.8, color=CARD["title"], pad=4)
    ax_f1.set_xticks([20, 100])
    ax_f1.set_xlabel("Edges (%)", fontsize=7.6)
    ax_f1.set_ylabel("Gain (pp)", fontsize=7.8)

    _style_card_axes(ax_f2)
    ax_f2.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.75)
    ax_f2.axhline(0.0, color=CARD["slate"], lw=0.75)
    ax_f2.axhline(g_si["100pct"]["unlab_loo_decision"]["gain_pp"], color=CARD["title"], ls=":", lw=0.85)
    ax_f2.plot(xf, [g_si[fk]["unlab_loo_decision"]["gain_pp"] for fk in f_keys], "-o", color=CARD["blue"], lw=1.35, ms=3.2)
    ax_f2.plot(xf, [g_si[fk]["strongest_corr"]["gain_pp"] for fk in f_keys], "-^", color=CARD["amber"], lw=1.35, ms=3.2)
    ax_f2.plot(xf, [g_si[fk]["val_positive_gated"]["gain_pp"] for fk in f_keys], "--s", color=CARD["title"], lw=1.25, ms=3.0, label="Positive gate")
    ax_f2.set_title("Google, SI1000", fontsize=7.8, color=CARD["title"], pad=4)
    ax_f2.set_xticks([20, 100])
    ax_f2.set_xlabel("Site groups (%)", fontsize=7.6)
    leg_f = [
        mpl.lines.Line2D([], [], color=CARD["blue"], marker="o", ms=3.4, lw=1.3, label="LOO"),
        mpl.lines.Line2D([], [], color=CARD["amber"], marker="^", ms=3.4, lw=1.3, label="Probability"),
        mpl.lines.Line2D([], [], color=CARD["title"], ls="--", marker="s", ms=3.2, lw=1.2, label="Positive gate"),
    ]
    fig.legend(handles=leg_f, loc="lower center", bbox_to_anchor=(0.748, 0.018), ncol=3, frameon=False, fontsize=7.0)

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
