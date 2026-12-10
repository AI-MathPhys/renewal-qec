#!/usr/bin/env python3
"""Generate all five publication-ready figures for renewal-quantum-error-latex.

Design principles (following nature-figure and scientific-figure-making conventions):
- Target LaTeX textwidth = 170 mm (6.693 in, 481.9 pt) in the Blue Accent Wenneker template,
  where \\small figure captions render at 8.97 pt (XCharter).
- Figures are laid out at ~6.95-7.15 in nominal width and included at 0.98\\textwidth (6.56 in),
  scaling by ~0.92-0.96x so all body/tick/annotation text lands cleanly at ~7.6-8.6 pt
  (just slightly smaller than the 8.97 pt caption, never too small).
- Colorblind-safe Okabe-Ito inspired palette, open top/right spines, frameless legends,
  vector PDF + 300 DPI PNG outputs.
"""

from __future__ import annotations

import json
import os
from pathlib import Path
import sys

import matplotlib as mpl
import matplotlib.pyplot as plt
import numpy as np

CODE_REPO = Path(
    os.environ.get("RENEWAL_QEC_ROOT", str(Path(__file__).resolve().parents[1]))
)
if str(CODE_REPO / "src") not in sys.path:
    sys.path.insert(0, str(CODE_REPO / "src"))

from renewal_qec.exact import (  # noqa: E402
    LAW_A,
    LAW_B,
    cross_check_moments,
    two_round_difference_table,
    witness_all_zero_posteriors,
)

OUT_DIR = CODE_REPO / "figures"
OUT_DIR.mkdir(parents=True, exist_ok=True)
DATA_DIR = CODE_REPO / "data"
RESULTS_DIR = CODE_REPO / "results"

LABELS_DIFF = ["000", "100", "010", "001", "110", "101", "011"]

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
    "legend.fontsize": 7.9,
    "figure.titlesize": 9.2,
    "axes.linewidth": 0.8,
    "xtick.major.width": 0.8,
    "ytick.major.width": 0.8,
    "xtick.major.size": 3.4,
    "ytick.major.size": 3.4,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "savefig.bbox": "tight",
    "savefig.pad_inches": 0.05,
})

# Colorblind-safe Okabe-Ito inspired palette harmonized with DrnBlue (#1B365D)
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


def set_panel_title(
    ax: plt.Axes, letter: str, title: str, pad: float = 7.0, size: float = 8.9
) -> None:
    """Set a clean left-aligned title prefixed by the bold panel letter."""
    ax.set_title(
        f"{letter}   {title}",
        loc="left",
        pad=pad,
        fontsize=size,
        fontweight="bold",
        color="#111111",
    )


def switching_boundary_b_star(p: float) -> float:
    """Solve 2 b^3 = a c (a + c) for b in (p(1-p), p), where a = 1 - p - b and c = p - b."""
    lo, hi = p * (1.0 - p), p
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        a = 1.0 - p - mid
        c = p - mid
        if 2.0 * (mid ** 3) > a * c * (a + c):
            hi = mid
        else:
            lo = mid
    return 0.5 * (lo + hi)


def build_figure_1() -> None:
    """Figure 1: Exact three-round ambiguity witness and two-round switching boundary."""
    table_a = two_round_difference_table(LAW_A)
    table_b = two_round_difference_table(LAW_B)
    assert table_a == table_b
    mat_27 = np.array([[int(round(float(x) * 27.0)) for x in row] for row in table_a], dtype=int)

    M_a, c_a = cross_check_moments(LAW_A)
    M_b, c_b = cross_check_moments(LAW_B)
    post_a = witness_all_zero_posteriors(LAW_A)
    post_b = witness_all_zero_posteriors(LAW_B)

    fig = plt.figure(figsize=(7.05, 5.55), dpi=300)
    gs = fig.add_gridspec(
        2, 2,
        width_ratios=[1.02, 1.05],
        height_ratios=[1.05, 1.0],
        hspace=0.47,
        wspace=0.42,
    )

    # Panel a: 7x7 transition probability matrix (27 * P(d1, d2))
    ax_a = fig.add_subplot(gs[0, 0])
    cmap_a = mpl.colors.ListedColormap(["#F4F6F7", PALETTE["blue"]])
    ax_a.imshow(mat_27, cmap=cmap_a, vmin=0, vmax=1, aspect="equal")
    ax_a.set_xticks(range(len(LABELS_DIFF)))
    ax_a.set_yticks(range(len(LABELS_DIFF)))
    ax_a.set_xticklabels(LABELS_DIFF, fontsize=8.0, rotation=30)
    ax_a.set_yticklabels(LABELS_DIFF, fontsize=8.0)
    ax_a.set_xlabel(r"Round-2 increment $d_2 = z_1 \oplus z_2$", labelpad=4)
    ax_a.set_ylabel(r"Round-1 increment $d_1 = z_1$", labelpad=4)
    set_panel_title(ax_a, "a", r"Shared 2-round law ($27\,\mathbb{P}$)")

    ax_a.set_xticks(np.arange(-0.5, len(LABELS_DIFF), 1), minor=True)
    ax_a.set_yticks(np.arange(-0.5, len(LABELS_DIFF), 1), minor=True)
    ax_a.grid(which="minor", color="white", linestyle="-", linewidth=1.2)
    ax_a.tick_params(which="minor", bottom=False, left=False)
    for i in range(len(LABELS_DIFF)):
        for j in range(len(LABELS_DIFF)):
            val = mat_27[i, j]
            txt_color = "white" if val == 1 else "#7F8C8D"
            weight = "bold" if val == 1 else "normal"
            ax_a.text(
                j, i, str(val),
                ha="center", va="center",
                color=txt_color, fontsize=8.1, fontweight=weight,
            )

    # Panel b: Parity moments M, C1, C2
    ax_b = fig.add_subplot(gs[0, 1])
    despine(ax_b)
    moments_labels = ["$M$\n(single)", "$C_1$\n(lag 1)", "$C_2$\n(lag 2)"]
    x_pos = np.arange(len(moments_labels))
    width = 0.32
    vals_a = [float(M_a), float(c_a[1]), float(c_a[2])]
    vals_b = [float(M_b), float(c_b[1]), float(c_b[2])]

    ax_b.bar(
        x_pos - width / 2, vals_a, width,
        label=r"Law A: gaps $\{2, 5\}$", color=PALETTE["blue"], edgecolor="black", linewidth=0.6
    )
    ax_b.bar(
        x_pos + width / 2, vals_b, width,
        label=r"Law B: gaps $\{2, 11\}$", color=PALETTE["orange"], edgecolor="black", linewidth=0.6
    )
    ax_b.axhline(0, color="#333333", linewidth=0.7, linestyle="--")
    ax_b.set_xticks(x_pos)
    ax_b.set_xticklabels(moments_labels, fontsize=8.1)
    ax_b.set_ylabel("Parity expectation", labelpad=3)
    ax_b.set_ylim(-0.076, 0.195)
    set_panel_title(ax_b, "b", "Check-change moments")
    ax_b.legend(frameon=False, loc="upper left", handlelength=1.2, borderpad=0.1, labelspacing=0.25)

    ax_b.text(x_pos[0], vals_a[0] + 0.006, r"$1/9$", ha="center", va="bottom", fontsize=8.0, color="#222222")
    ax_b.text(x_pos[1], vals_a[1] - 0.006, r"$-1/27$", ha="center", va="top", fontsize=8.0, color="#222222")
    ax_b.text(x_pos[2] - width / 2 - 0.05, vals_a[2] + 0.006, r"$5/81$", ha="center", va="bottom", fontsize=8.0, color=PALETTE["blue"], fontweight="bold")
    ax_b.text(x_pos[2] + width / 2 + 0.06, vals_b[2] + 0.006, r"$23/243$", ha="center", va="bottom", fontsize=8.0, color=PALETTE["orange"], fontweight="bold")

    # Panel c: Opposite optimal logical recovery on 3-round all-zero syndrome
    ax_c = fig.add_subplot(gs[1, 0])
    despine(ax_c)
    post_x_a = float(post_a["p_X123"]) * 100.0
    post_x_b = float(post_b["p_X123"]) * 100.0
    post_i_b = float(post_b["p_I"]) * 100.0

    y_pos = np.array([1.0, 0.0])
    bar_h = 0.42
    ax_c.barh(
        y_pos, [post_x_a, post_x_b], height=bar_h,
        color=[PALETTE["blue"], PALETTE["orange"]], edgecolor="black", linewidth=0.6,
    )
    ax_c.axvline(50.0, color=PALETTE["red"], linestyle="--", linewidth=1.1)
    ax_c.set_yticks(y_pos)
    ax_c.set_yticklabels(["Law A\n($C_2 = 5/81$)", "Law B\n($C_2 = 23/243$)"], fontsize=8.0)
    ax_c.set_xlabel(r"Posterior $\mathbb{P}(L = X_1X_2X_3 \mid y=0)$ (%)", labelpad=4)
    ax_c.set_xlim(0, 96)
    ax_c.set_ylim(-0.48, 1.58)
    set_panel_title(ax_c, "c", "3-round zero-record flip")

    ax_c.text(
        post_x_a + 1.5, 1.0,
        f"{post_x_a:.1f}% ($29/45$)\n$\\hat{{L}} = X_1X_2X_3$",
        va="center", ha="left", fontsize=7.8, fontweight="bold", color=PALETTE["blue"],
    )
    ax_c.text(
        post_x_b / 2.0, 0.0,
        f"{post_x_b:.1f}%\n($731/1755$)",
        va="center", ha="center", fontsize=7.6, fontweight="bold", color="white",
    )
    ax_c.text(
        52.0, 0.0,
        f"$\\hat{{L}} = I$ ({post_i_b:.1f}%)",
        va="center", ha="left", fontsize=7.8, fontweight="bold", color=PALETTE["orange"],
    )
    ax_c.text(48.3, 1.42, "50% threshold", fontsize=7.8, color=PALETTE["red"], ha="right", va="center")

    # Panel d: Two-round switching boundary (Theorem 1) in (p, u = P(W=1)) space
    ax_d = fig.add_subplot(gs[1, 1])
    despine(ax_d)
    p_grid = np.linspace(0.02, 0.48, 200)
    u_star = np.array([1.0 - switching_boundary_b_star(float(p)) / float(p) for p in p_grid])

    ax_d.fill_between(p_grid, 0.0, u_star, color="#D6EAF8", alpha=0.65, label=r"Refractory ($\hat{L} = X_L$)")
    ax_d.fill_between(p_grid, u_star, 0.55, color="#FDEBD0", alpha=0.55, label=r"Standard ($\hat{L} = I$)")
    ax_d.plot(p_grid, u_star, color=PALETTE["navy"], linewidth=1.8, label=r"Switch curve $u_*(p)$")
    ax_d.plot(p_grid, p_grid, color=PALETTE["slate"], linestyle="--", linewidth=1.3, label=r"i.i.d. ($u = p$)")

    ax_d.scatter([1.0 / 3.0], [0.25], color=PALETTE["blue"], edgecolor="black", s=38, zorder=5)
    ax_d.scatter([1.0 / 3.0], [1.0 / 3.0], color=PALETTE["orange"], edgecolor="black", s=38, zorder=5)
    ax_d.annotate(
        r"Renewal ($u=1/4$)",
        xy=(1.0 / 3.0, 0.25),
        xytext=(0.15, 0.07),
        fontsize=7.8,
        fontweight="bold",
        color=PALETTE["navy"],
        arrowprops={"arrowstyle": "->", "color": PALETTE["navy"], "lw": 0.9},
    )
    ax_d.annotate(
        r"i.i.d. ($u=1/3$)",
        xy=(1.0 / 3.0, 1.0 / 3.0),
        xytext=(0.28, 0.43),
        fontsize=7.8,
        color="#222222",
        arrowprops={"arrowstyle": "->", "color": "#222222", "lw": 0.9},
    )

    ax_d.set_xlabel(r"Stationary fault rate $p = 1/\mu$", labelpad=4)
    ax_d.set_ylabel(r"Immediate return $u = \mathbb{P}(W=1)$", labelpad=3)
    ax_d.set_xlim(0.02, 0.48)
    ax_d.set_ylim(0.0, 0.52)
    set_panel_title(ax_d, "d", "2-round switch boundary")
    ax_d.legend(frameon=False, loc="upper left", fontsize=7.6, handlelength=1.2, labelspacing=0.22, borderpad=0.1)

    fig.savefig(OUT_DIR / "fig1_witness.pdf")
    fig.savefig(OUT_DIR / "fig1_witness.png", dpi=300)
    plt.close(fig)


def build_figure_2() -> None:
    """Figure 2: General odd-d scaling, sub-threshold minimax excess, and noisy calibration."""
    data = json.loads((RESULTS_DIR / "extended_theory_summary.json").read_text())

    fig = plt.figure(figsize=(7.05, 5.15), dpi=300)
    gs = fig.add_gridspec(2, 2, hspace=0.46, wspace=0.38)

    d_colors = {
        "3": PALETTE["blue"],
        "5": PALETTE["orange"],
        "7": PALETTE["teal"],
        "9": PALETTE["purple"],
    }
    d_markers = {"3": "o", "5": "s", "7": "^", "9": "d"}

    # Panel a: General odd-d two-round refractory threshold u_*(p; d) vs asymptotic 2 p^(d-1)
    ax_a = fig.add_subplot(gs[0, 0])
    despine(ax_a)
    for d_str in ("3", "5", "7", "9"):
        rows = data["two_round_refractory"][d_str]
        ps = np.array([r["p"] for r in rows])
        us = np.array([r["u_star"] for r in rows])
        asym = np.array([r["asym_2p_dm1"] for r in rows])
        col = d_colors[d_str]
        ax_a.loglog(ps, us, "-", marker=d_markers[d_str], markersize=3.8, linewidth=1.6,
                    color=col, label=f"$d={d_str}$")
        ax_a.loglog(ps, asym, ":", linewidth=1.1, color=col, alpha=0.85)
    # Dashed note for asymptotic
    ax_a.loglog([], [], ":", linewidth=1.2, color="#333333", label=r"$2p^{d-1}$ asym.")
    ax_a.set_xlabel(r"Stationary fault rate $p$", labelpad=3)
    ax_a.set_ylabel(r"Refractory threshold $u_*(p; d)$", labelpad=3)
    ax_a.set_xlim(8e-5, 0.45)
    ax_a.set_ylim(1e-34, 1.5)
    ax_a.set_yticks([1e-32, 1e-24, 1e-16, 1e-8, 1e0])
    set_panel_title(ax_a, "a", "Refractory boundary (odd $d$)")
    ax_a.legend(frameon=False, loc="lower right", ncol=2, fontsize=7.6,
                handlelength=1.4, columnspacing=0.8, labelspacing=0.22)

    # Panel b: Non-vanishing sub-threshold bursty thresholds (2-round solid, 3-round r1=0 dashed)
    ax_b = fig.add_subplot(gs[0, 1])
    despine(ax_b)
    ax_b.axhline(1.0 / 3.0, color="#7F8C8D", linestyle=":", linewidth=0.9)
    ax_b.axhline(0.5, color="#7F8C8D", linestyle=":", linewidth=0.9)
    for d_str in ("3", "5", "7", "9"):
        r2 = data["two_round_bursty"][d_str]
        r3 = data["three_round_bursty_r1_zero"][d_str]
        p2 = np.array([r["p"] for r in r2])
        u2 = np.array([r["u_burst"] for r in r2])
        p3 = np.array([r["p"] for r in r3])
        v3 = np.array([r["v_burst"] for r in r3])
        col = d_colors[d_str]
        ax_b.semilogx(p2, u2, "-", marker=d_markers[d_str], markersize=3.6,
                      linewidth=1.6, color=col, label=f"$d={d_str}$")
        ax_b.semilogx(p3, v3, "--", linewidth=1.2, color=col, alpha=0.85)
    ax_b.semilogx([], [], "-", color="#333333", linewidth=1.4, label="2-rd ($u$)")
    ax_b.semilogx([], [], "--", color="#333333", linewidth=1.2, label="3-rd ($v$)")
    ax_b.text(1.15e-4, 0.341, r"$1/3$ ($d=3$)", fontsize=7.7, color=PALETTE["blue"], fontweight="bold")
    ax_b.text(1.15e-4, 0.508, r"$1/2$ (odd $d \geq 5$)", fontsize=7.7, color="#333333", fontweight="bold")
    ax_b.set_xlabel(r"Stationary fault rate $p$", labelpad=3)
    ax_b.set_ylabel("Bursty threshold", labelpad=3)
    ax_b.set_xlim(8e-5, 0.42)
    ax_b.set_ylim(0.30, 0.545)
    set_panel_title(ax_b, "b", "Sub-threshold bursty limits")
    ax_b.legend(frameon=False, loc="center left", bbox_to_anchor=(0.0, 0.47),
                ncol=2, fontsize=7.4, handlelength=1.4, columnspacing=0.8, labelspacing=0.22)

    # Panel c: Full 3-round d=3 sub-threshold relative excess risk (v_A = p vs v_B = 3/4)
    ax_c = fig.add_subplot(gs[1, 0])
    despine(ax_c)
    rows_sub = data["subthreshold_3round_d3_markov_vs_bursty_v075"]
    ps_sub = np.array([r["p"] for r in rows_sub])
    ex_ab = np.array([(r["ratio_a_using_b"] - 1.0) * 100.0 for r in rows_sub])
    ex_ba = np.array([(r["ratio_b_using_a"] - 1.0) * 100.0 for r in rows_sub])
    ex_mm = np.array([r["minimax_rel_excess"] * 100.0 for r in rows_sub])

    ax_c.semilogx(ps_sub, ex_ab, "-o", color=PALETTE["blue"], linewidth=1.7, markersize=4.5,
                  label=r"Law A decoded with $\delta_B$")
    ax_c.semilogx(ps_sub, ex_ba, "-s", color=PALETTE["orange"], linewidth=1.7, markersize=4.5,
                  label=r"Law B decoded with $\delta_A$")
    ax_c.semilogx(ps_sub, ex_mm, "-^", color=PALETTE["red"], linewidth=1.9, markersize=4.8,
                  label=r"Minimax (limit $2/7$)")
    ax_c.axhline(200.0 / 7.0, color=PALETTE["red"], linestyle=":", linewidth=1.0)
    ax_c.text(0.00115, 200.0 / 7.0 + 2.4, r"$2/7 \approx 28.6\%$", fontsize=7.6,
              color=PALETTE["red"], fontweight="bold")
    ax_c.axhline(200.0 / 3.0, color=PALETTE["blue"], linestyle=":", linewidth=0.8, alpha=0.6)
    ax_c.axhline(50.0, color=PALETTE["orange"], linestyle=":", linewidth=0.8, alpha=0.6)
    ax_c.set_xlabel(r"Stationary fault rate $p$ ($r_1 = 0$)", labelpad=3)
    ax_c.set_ylabel("Relative excess risk (%)", labelpad=3)
    ax_c.set_xlim(0.0008, 0.125)
    ax_c.set_ylim(2, 76)
    set_panel_title(ax_c, "c", "3-round lag-2 penalty ($d=3$)")
    ax_c.legend(frameon=False, loc="lower left", fontsize=7.3, handlelength=1.4, labelspacing=0.20)

    # Panel d: Empirical noisy readout calibration curves (q_L=1/20, q_R=1/10)
    ax_d = fig.add_subplot(gs[1, 1])
    despine(ax_d)
    cal = data["empirical_calibration_noisy"]
    ca = cal["curves"]["law_a"]["rows"]
    cb = cal["curves"]["law_b"]["rows"]
    ns = np.array([r["N"] for r in ca])
    a_un = np.array([r["plugin_error_rate_unclipped"] * 100.0 for r in ca])
    a_cl = np.array([r["plugin_error_rate_clipped"] * 100.0 for r in ca])
    b_un = np.array([r["plugin_error_rate_unclipped"] * 100.0 for r in cb])
    b_cl = np.array([r["plugin_error_rate_clipped"] * 100.0 for r in cb])

    ax_d.semilogx(ns, a_un, "-o", color=PALETTE["blue"], linewidth=1.7, markersize=3.8,
                  label="Law A (unclipped)")
    ax_d.semilogx(ns, a_cl, "--", color=PALETTE["blue"], linewidth=1.2, alpha=0.8,
                  label="Law A (clipped)")
    ax_d.semilogx(ns, b_un, "-s", color=PALETTE["orange"], linewidth=1.7, markersize=3.8,
                  label="Law B (unclipped)")
    ax_d.semilogx(ns, b_cl, "--", color=PALETTE["orange"], linewidth=1.2, alpha=0.8,
                  label="Law B (clipped)")

    # Direct discrete-shot checks at N = 50,000 (400 trials)
    dc = cal["direct_discrete_check_50k"]
    ax_d.scatter([5e4], [dc["law_a"]["plugin_error_rate_unclipped"] * 100.0],
                 marker="*", s=65, color=PALETTE["navy"], zorder=6, label="50k discrete check")
    ax_d.scatter([5e4], [dc["law_b"]["plugin_error_rate_unclipped"] * 100.0],
                 marker="*", s=65, color=PALETTE["red"], zorder=6)

    ax_d.axhline(5.0, color="#444444", linestyle=":", linewidth=0.95)
    ax_d.text(1.05e3, 6.6, "5% error", fontsize=7.3, color="#333333")
    ax_d.axvline(cal["curves"]["law_a"]["n_for_5pct_plugin_error_clt"], color=PALETTE["blue"],
                 linestyle=":", linewidth=0.9, alpha=0.7)
    ax_d.axvline(cal["curves"]["law_b"]["n_for_5pct_plugin_error_clt"], color=PALETTE["orange"],
                 linestyle=":", linewidth=0.9, alpha=0.7)

    # Note comparison to conservative Hoeffding outer box (off-axis to the right)
    ax_d.text(
        1.32e6, 31.5,
        "Hoeffding box\n" + r"$6.6\!\times\!10^7$ $\rightarrow$",
        fontsize=6.9,
        color=PALETTE["navy"],
        ha="right",
        va="center",
        bbox={"boxstyle": "round,pad=0.20", "facecolor": "#F8F9F9", "edgecolor": "#BDC3C7", "lw": 0.7},
    )

    ax_d.set_xlabel(r"Calibration shots $N$ (unknown $q_L, q_R$)", labelpad=3)
    ax_d.set_ylabel("Plug-in sign error (%)", labelpad=3)
    ax_d.set_xlim(8e2, 1.45e6)
    ax_d.set_ylim(-2, 76)
    set_panel_title(ax_d, "d", "Noisy calibration curves")
    ax_d.legend(frameon=False, loc="upper right", fontsize=6.9,
                handlelength=1.3, labelspacing=0.18, borderpad=0.1)

    fig.savefig(OUT_DIR / "fig2_subthreshold_calibration.pdf")
    fig.savefig(OUT_DIR / "fig2_subthreshold_calibration.png", dpi=300)
    plt.close(fig)


def build_figure_3() -> None:
    """Figure 3: Disaggregated 36-cell surface-code scaling comparison + d_eff mechanism."""
    analysis = json.loads((DATA_DIR / "scaling_summary" / "scaling_analysis.json").read_text())
    cells = analysis["cells"]

    row_specs = [
        (7, "matched", "$d=7$, Nominal"),
        (7, "regime", "$d=7$, Regime"),
        (7, "row_burst", "$d=7$, Row bursts"),
        (11, "matched", "$d=11$, Nominal"),
        (11, "regime", "$d=11$, Regime"),
        (11, "row_burst", "$d=11$, Row bursts"),
        (15, "matched", "$d=15$, Nominal"),
        (15, "regime", "$d=15$, Regime"),
        (15, "row_burst", "$d=15$, Row bursts"),
    ]
    col_keys = ["independent_z", "independent_x", "shared_z", "shared_x"]
    col_labels = [
        "Indep. $Z$\n($d_{\\mathrm{eff}}=d$)",
        "Indep. $X$\n($d_{\\mathrm{eff}}=d$)",
        "Shared $Z$\n($d_{\\mathrm{eff}}=d$)",
        "Shared $X$\n($\\frac{d+1}{2}$)",
    ]

    mat = np.zeros((9, 4), dtype=float)
    for r_idx, (d, prof_key, _) in enumerate(row_specs):
        for c_idx, ck in enumerate(col_keys):
            entry = cells[f"d{d:02d}_{ck}_{prof_key}"]
            mat[r_idx, c_idx] = 100.0 * (float(entry["benefit"]) - float(entry["harm"])) / float(entry["n"])

    fig = plt.figure(figsize=(7.05, 3.85), dpi=300)
    gs = fig.add_gridspec(1, 2, width_ratios=[1.20, 1.0], wspace=0.45)

    # Panel a: 9x4 heatmap of Archived HMM - Renewal (percentage points)
    ax_a = fig.add_subplot(gs[0, 0])
    im = ax_a.imshow(mat, cmap="RdBu_r", vmin=-4.5, vmax=4.5, aspect="auto")
    ax_a.set_xticks(range(4))
    ax_a.set_xticklabels(col_labels, fontsize=7.6)
    ax_a.set_yticks(range(9))
    ax_a.set_yticklabels([r[2] for r in row_specs], fontsize=7.9)
    set_panel_title(ax_a, "a", r"Cell contrast: HMM $-$ Renewal (pp)")

    for sep in [2.5, 5.5]:
        ax_a.axhline(sep, color="#222222", linewidth=1.1)

    for i in range(9):
        for j in range(4):
            val = mat[i, j]
            txt_color = "white" if abs(val) > 2.3 else "#111111"
            weight = "bold" if j == 3 else "normal"
            ax_a.text(
                j, i, f"{val:+.2f}",
                ha="center", va="center",
                fontsize=7.8, color=txt_color, fontweight=weight,
            )
    cbar = fig.colorbar(im, ax=ax_a, fraction=0.045, pad=0.03)
    cbar.ax.tick_params(labelsize=7.7)

    # Panel b: Distance trajectory by source layout (averaging across the 3 noise profiles)
    ax_b = fig.add_subplot(gs[0, 1])
    despine(ax_b)
    distances = np.array([7, 11, 15])
    ind_means = [mat[0:3, 0:2].mean(), mat[3:6, 0:2].mean(), mat[6:9, 0:2].mean()]
    shz_means = [mat[0:3, 2].mean(), mat[3:6, 2].mean(), mat[6:9, 2].mean()]
    shx_means = [mat[0:3, 3].mean(), mat[3:6, 3].mean(), mat[6:9, 3].mean()]
    pooled_means = [mat[0:3, :].mean(), mat[3:6, :].mean(), mat[6:9, :].mean()]

    ax_b.axhline(0.0, color="#444444", linestyle="--", linewidth=0.9)
    ax_b.plot(
        distances, shx_means, "-o", color=PALETTE["red"], linewidth=2.0, markersize=5.0,
        label=r"Shared $X$: $d_{\mathrm{eff}}=(d+1)/2$ (9/9 $>0$)"
    )
    ax_b.plot(
        distances, pooled_means, "-s", color=PALETTE["navy"], linewidth=1.7, markersize=4.6,
        label="Pooled 4-cell mean"
    )
    ax_b.plot(
        distances, shz_means, "--^", color=PALETTE["amber"], linewidth=1.5, markersize=4.6,
        label=r"Shared $Z$: $d_{\mathrm{eff}}=d$ ($\perp$ pairs)"
    )
    ax_b.plot(
        distances, ind_means, ":d", color=PALETTE["blue"], linewidth=1.6, markersize=4.6,
        label=r"Indep. $Z, X$ (2/18 $>0$)"
    )

    for d_val, y_val in zip(distances, shx_means):
        ax_b.text(d_val, y_val + 0.22, f"{y_val:+.2f}", ha="center", va="bottom",
                  fontsize=7.8, color=PALETTE["red"], fontweight="bold")
    for d_val, y_val in zip(distances, ind_means):
        ax_b.text(d_val, y_val - 0.24, f"{y_val:+.2f}", ha="center", va="top",
                  fontsize=7.8, color=PALETTE["blue"])

    ax_b.set_xticks(distances)
    ax_b.set_xticklabels(["$d=7$\n($d_{\\mathrm{eff}}=4$)", "$d=11$\n($6$)", "$d=15$\n($8$)"], fontsize=7.8)
    ax_b.set_xlabel("Code distance $d$ (Shared $X$ $d_{\\mathrm{eff}}$ in parentheses)", labelpad=3)
    ax_b.set_ylabel("Mean gain over Archived HMM (pp)", labelpad=3)
    ax_b.set_ylim(-1.10, 5.55)
    ax_b.set_xlim(6.0, 16.0)
    set_panel_title(ax_b, "b", "Layout & chain-orientation split")
    ax_b.legend(frameon=False, loc="upper left", fontsize=7.3, handlelength=1.4, labelspacing=0.22)

    fig.savefig(OUT_DIR / "fig3_scaling_disaggregation.pdf")
    fig.savefig(OUT_DIR / "fig3_scaling_disaggregation.png", dpi=300)
    plt.close(fig)


def build_figure_4() -> None:
    """Figure 4: Expanded 19-condition (48,640-circuit) matched 4-arm surface-code replay."""
    exp = json.loads((RESULTS_DIR / "expanded_replay_summary.json").read_text())
    conds = exp["conditions"]

    fig = plt.figure(figsize=(7.15, 6.45), dpi=300)
    gs = fig.add_gridspec(
        2, 2,
        height_ratios=[0.80, 1.48],
        width_ratios=[1.08, 1.05],
        hspace=0.38,
        wspace=0.34,
    )

    # Panel a: Shared X nominal logical error rates at d=7, 11, 15
    ax_a = fig.add_subplot(gs[0, 0])
    despine(ax_a)
    arm_labels = ["Ren.\n(full)", "HMM\n(full)", "Ren.\n(off)", "HMM\n(off)", "Arch.\nHMM"]
    arm_keys = ["renewal", "hmm", "renewal_off", "hmm_off", "archived_hmm"]
    r7 = [conds["d07_shared_x_matched"]["error_rate_pct"][k] for k in arm_keys]
    r11 = [conds["d11_shared_x_matched"]["error_rate_pct"][k] for k in arm_keys]
    r15 = [conds["d15_shared_x_matched"]["error_rate_pct"][k] for k in arm_keys]

    x = np.arange(len(arm_labels))
    w = 0.26
    b7 = ax_a.bar(x - w, r7, w, label="$d=7$", color=PALETTE["sky"], edgecolor="black", linewidth=0.5)
    b11 = ax_a.bar(x, r11, w, label="$d=11$", color=PALETTE["blue"], edgecolor="black", linewidth=0.5)
    b15 = ax_a.bar(x + w, r15, w, label="$d=15$", color=PALETTE["orange"], edgecolor="black", linewidth=0.5)

    for rect, val in zip(b7, r7):
        ax_a.text(rect.get_x() + rect.get_width() / 2, val + 0.25, f"{val:.1f}",
                  ha="center", va="bottom", fontsize=6.8, color="#2C3E50", rotation=90)
    for rect, val in zip(b11, r11):
        ax_a.text(rect.get_x() + rect.get_width() / 2, val + 0.25, f"{val:.1f}",
                  ha="center", va="bottom", fontsize=6.8, color=PALETTE["navy"], rotation=90)
    for rect, val in zip(b15, r15):
        ax_a.text(rect.get_x() + rect.get_width() / 2, val + 0.25, f"{val:.1f}",
                  ha="center", va="bottom", fontsize=6.8, color=PALETTE["orange"], fontweight="bold", rotation=90)

    ax_a.set_xticks(x)
    ax_a.set_xticklabels(arm_labels, fontsize=7.7)
    ax_a.set_ylabel("Logical error rate (%)", labelpad=3)
    ax_a.set_ylim(0, 18.2)
    set_panel_title(ax_a, "a", "Shared $X$ nominal ($d=7,11,15$)")
    ax_a.legend(frameon=False, loc="upper left", ncol=3, fontsize=7.6,
                handlelength=1.1, columnspacing=0.8)

    # Panel b: Distance scaling of Shared X nominal contrasts (Bonf-3 95% CIs)
    ax_b = fig.add_subplot(gs[0, 1])
    despine(ax_b)
    ds = np.array([7, 11, 15])
    c_keys = ["d07_shared_x_matched", "d11_shared_x_matched", "d15_shared_x_matched"]

    def get_series(cname: str) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        m = np.array([conds[ck]["contrasts"][cname]["ci_bonf3"]["mean_pp"] for ck in c_keys])
        lo = np.array([conds[ck]["contrasts"][cname]["ci_bonf3"]["lo_pp"] for ck in c_keys])
        hi = np.array([conds[ck]["contrasts"][cname]["ci_bonf3"]["hi_pp"] for ck in c_keys])
        return m, m - lo, hi - m

    ax_b.axhline(0.0, color="#444444", linestyle="--", linewidth=0.9)
    for cname, lbl, col, mk, dx in [
        ("renewal_off_minus_renewal", r"Ren. off $-$ Ren.", PALETTE["blue"], "o", -0.25),
        ("hmm_off_minus_hmm", r"HMM off $-$ HMM", PALETTE["teal"], "s", 0.25),
        ("archived_hmm_minus_hmm", r"Arch. $-$ Matched HMM", PALETTE["orange"], "^", 0.0),
        ("hmm_minus_renewal", r"HMM $-$ Ren. (matched)", PALETTE["red"], "d", 0.0),
    ]:
        m, elo, ehi = get_series(cname)
        ax_b.errorbar(ds + dx, m, yerr=[elo, ehi], fmt=f"-{mk}", color=col,
                      linewidth=1.6, markersize=4.6, capsize=2.5, label=lbl)

    ax_b.set_xticks(ds)
    ax_b.set_xticklabels(["$d=7$", "$d=11$", "$d=15$"], fontsize=8.0)
    ax_b.set_xlabel("Code distance $d$", labelpad=3)
    ax_b.set_ylabel("Paired contrast (pp, 95% CI)", labelpad=3)
    ax_b.set_xlim(5.9, 16.1)
    ax_b.set_ylim(-1.1, 11.6)
    set_panel_title(ax_b, "b", "Memory & schedule scaling")
    ax_b.legend(frameon=False, loc="upper left", fontsize=7.1, handlelength=1.3, labelspacing=0.18)

    # Panels c & d: All 19 replayed conditions (48,640 paired circuits) sharing y-axis!
    order = [
        ("d07_independent_z_matched", "d7 Indep. Z (Nom.)"),
        ("d07_independent_x_matched", "d7 Indep. X (Nom.)"),
        ("d07_shared_z_matched", "d7 Shared Z (Nom.)"),
        ("d07_shared_x_matched", "d7 Shared X (Nom.)"),
        ("d07_independent_z_regime", "d7 Indep. Z (Reg.)"),
        ("d07_independent_x_regime", "d7 Indep. X (Reg.)"),
        ("d07_shared_z_regime", "d7 Shared Z (Reg.)"),
        ("d07_shared_x_regime", "d7 Shared X (Reg.)"),
        ("d07_independent_z_row_burst", "d7 Indep. Z (Burst)"),
        ("d07_independent_x_row_burst", "d7 Indep. X (Burst)"),
        ("d07_shared_z_row_burst", "d7 Shared Z (Burst)"),
        ("d07_shared_x_row_burst", "d7 Shared X (Burst)"),
        ("d11_independent_z_matched", "d11 Indep. Z (Nom.)"),
        ("d11_independent_x_matched", "d11 Indep. X (Nom.)"),
        ("d11_shared_z_matched", "d11 Shared Z (Nom.)"),
        ("d11_shared_x_matched", "d11 Shared X (Nom.)"),
        ("d11_shared_x_regime", "d11 Shared X (Reg.)"),
        ("d11_shared_x_row_burst", "d11 Shared X (Burst)"),
        ("d15_shared_x_matched", "d15 Shared X (Nom.)"),
    ]
    n_rows = len(order)
    ys = np.arange(n_rows)[::-1]  # top to bottom

    ax_c = fig.add_subplot(gs[1, 0])
    ax_d = fig.add_subplot(gs[1, 1], sharey=ax_c)
    despine(ax_c)
    despine(ax_d)

    for ax_sub in (ax_c, ax_d):
        ax_sub.axvline(0.0, color="#444444", linestyle="--", linewidth=0.85)
        for sep_y in [6.5, 0.5]:  # between d7/d11 and d11/d15
            ax_sub.axhline(sep_y, color="#CCCCCC", linestyle="-", linewidth=0.75)

    for idx, (ck, _) in enumerate(order):
        y = ys[idx]
        ct = conds[ck]["contrasts"]
        # Highlight Shared X rows subtly
        if "shared_x" in ck:
            ax_c.axhspan(y - 0.44, y + 0.44, color="#FDEDEC", alpha=0.65, zorder=0)
            ax_d.axhspan(y - 0.44, y + 0.44, color="#FDEDEC", alpha=0.65, zorder=0)

        rm = ct["renewal_off_minus_renewal"]["ci_bonf3"]
        hm = ct["hmm_off_minus_hmm"]["ci_bonf3"]
        ax_c.plot([rm["lo_pp"], rm["hi_pp"]], [y + 0.14, y + 0.14], "-", color=PALETTE["blue"], lw=1.4)
        ax_c.plot(rm["mean_pp"], y + 0.14, "o", color=PALETTE["blue"], ms=3.5,
                  label=r"Ren. off $-$ Ren." if idx == 0 else None)
        ax_c.plot([hm["lo_pp"], hm["hi_pp"]], [y - 0.14, y - 0.14], "-", color=PALETTE["teal"], lw=1.4)
        ax_c.plot(hm["mean_pp"], y - 0.14, "s", color=PALETTE["teal"], ms=3.3,
                  label=r"HMM off $-$ HMM" if idx == 0 else None)

        hr = ct["hmm_minus_renewal"]["ci_bonf3"]
        ah = ct["archived_hmm_minus_hmm"]["ci_bonf3"]
        ax_d.plot([ah["lo_pp"], ah["hi_pp"]], [y + 0.14, y + 0.14], "-", color=PALETTE["orange"], lw=1.4)
        ax_d.plot(ah["mean_pp"], y + 0.14, "^", color=PALETTE["orange"], ms=3.6,
                  label=r"Arch. $-$ Matched HMM" if idx == 0 else None)
        ax_d.plot([hr["lo_pp"], hr["hi_pp"]], [y - 0.14, y - 0.14], "-", color=PALETTE["red"], lw=1.4)
        ax_d.plot(hr["mean_pp"], y - 0.14, "d", color=PALETTE["red"], ms=3.4,
                  label=r"HMM $-$ Ren. (matched)" if idx == 0 else None)

    ax_c.set_yticks(ys)
    ax_c.set_yticklabels([lbl for _, lbl in order], fontsize=7.4)
    plt.setp(ax_d.get_yticklabels(), visible=False)
    ax_c.set_ylim(-0.7, n_rows - 0.3)
    ax_c.set_xlim(-0.3, 9.6)
    ax_d.set_xlim(-2.0, 6.6)
    ax_c.set_xlabel("Temporal memory gain (pp, Bonf.-3 CI)", labelpad=3)
    ax_d.set_xlabel("Family vs. schedule gap (pp, Bonf.-3 CI)", labelpad=3)
    set_panel_title(ax_c, "c", "Memory gain (19/19 cells $>0$)")
    set_panel_title(ax_d, "d", "Matched parity vs. confound")
    ax_c.legend(frameon=False, loc="upper right", fontsize=7.3, handlelength=1.2)
    ax_d.legend(frameon=False, loc="upper right", fontsize=7.3, handlelength=1.2)

    fig.savefig(OUT_DIR / "fig4_matched_replay.pdf")
    fig.savefig(OUT_DIR / "fig4_matched_replay.png", dpi=300)
    plt.close(fig)


def build_figure_5() -> None:
    """Figure 5: Superconducting hardware transfer (72Q d=29 rep code + 105Q Willow surface)."""
    hw_ext = json.loads((RESULTS_DIR / "extended_hardware_summary.json").read_text())
    hw_rep = json.loads((RESULTS_DIR / "hardware_transfer_summary.json").read_text())
    rep = hw_ext["repetition_d29"]
    willow = hw_ext["willow_surface_code"]

    fig = plt.figure(figsize=(7.25, 5.45), dpi=300)
    gs = fig.add_gridspec(2, 2, hspace=0.48, wspace=0.56)

    # Panel a: Held-out Bernoulli log-loss gain (Lag-1 vs Full elapsed age h(a)) across 5 memories
    ax_a = fig.add_subplot(gs[0, 0])
    despine(ax_a)
    ds_labels = [
        "Rep. $Z$\n($d=29$)",
        "Surf. $Z$\n($d=5$)",
        "Surf. $X$\n($d=5$)",
        "Surf. $Z$\n($d=7$)",
        "Surf. $X$\n($d=7$)",
    ]
    w_keys = ["d5_at_q6_5_Z_r50", "d5_at_q6_5_X_r50", "d7_at_q6_7_Z_r70", "d7_at_q6_7_X_r70"]
    rep_tot = (hw_rep["static_logloss"] - hw_rep["age_logloss"]) * 1000.0
    rep_l1 = (hw_rep["static_logloss"] - hw_rep["lag1_logloss"]) * 1000.0
    tot_gains = [rep_tot] + [willow[k]["forecast"]["total_gain_nats"] * 1000.0 for k in w_keys]
    l1_gains = [rep_l1] + [willow[k]["forecast"]["lag1_gain_nats"] * 1000.0 for k in w_keys]
    shares = [100.0 * rep_l1 / rep_tot] + [willow[k]["forecast"]["lag1_share_pct"] for k in w_keys]

    x_a = np.arange(len(ds_labels))
    wa = 0.36
    ax_a.bar(x_a - wa / 2, l1_gains, wa, color=PALETTE["sky"], edgecolor="black", lw=0.55, label=r"Lag-1 ($D_{t-1}$)")
    ax_a.bar(x_a + wa / 2, tot_gains, wa, color=PALETTE["blue"], edgecolor="black", lw=0.55, label=r"Elapsed age $h(a)$")
    for xi, tg, lg, sh in zip(x_a, tot_gains, l1_gains, shares):
        top = max(tg, lg)
        ax_a.text(xi, top + 0.55, f"{sh:.1f}%", ha="center", va="bottom",
                  fontsize=7.3, fontweight="bold", color=PALETTE["navy"])
    ax_a.set_xticks(x_a)
    ax_a.set_xticklabels(ds_labels, fontsize=7.4)
    ax_a.set_ylabel(r"Log-loss gain ($\times 10^{-3}$ nats)", labelpad=3)
    ax_a.set_ylim(0, 20.4)
    set_panel_title(ax_a, "a", "Forecast gain (453.8M decisions)")
    ax_a.legend(frameon=False, loc="upper right", fontsize=7.5, handlelength=1.1)

    # Panel b: 72Q d=29 rightmost 5-qubit reweighting ablations (8,192 shots)
    ax_b = fig.add_subplot(gs[0, 1])
    despine(ax_b)
    abl = rep["ablations_rightmost_d5_8192"]
    abl_specs = [
        ("all_edges_age_a1.00", r"All edges ($\alpha=1.0$)", PALETTE["blue"]),
        ("all_edges_age_a0.50", r"All edges ($\alpha=0.5$)", PALETTE["sky"]),
        ("all_edges_age_a0.25", r"All edges ($\alpha=0.25$)", PALETTE["sky"]),
        ("spacelike_only_age", "Space-like only", PALETTE["orange"]),
        ("timelike_only_age", "Time-like only", PALETTE["amber"]),
        ("lag2plus_all_edges", r"Lag $\geq 2$ (all)", PALETTE["teal"]),
        ("lag2plus_spacelike", r"Lag $\geq 2$ (space)", PALETTE["teal"]),
    ]
    yb = np.arange(len(abl_specs))[::-1]
    ax_b.axvline(0.0, color="#444444", linestyle="--", linewidth=0.9)
    for yi, (akey, _, col) in zip(yb, abl_specs):
        entry = abl[akey]
        lo, hi = entry["ci95_pp"]
        m = entry["net_gain_pp"]
        churn = entry["rescued"] + entry["spoiled"]
        ax_b.plot([lo, hi], [yi, yi], "-", color=col, linewidth=1.8)
        ax_b.plot(m, yi, "o", color=col, markersize=4.8)
        ax_b.text(hi + 0.06, yi, f"{entry['rescued']}/{entry['spoiled']} ({churn})",
                  va="center", ha="left", fontsize=7.1, color="#222222")
    ax_b.set_yticks(yb)
    ax_b.set_yticklabels([lbl for _, lbl, _ in abl_specs], fontsize=7.5)
    ax_b.set_xlabel("Net gain vs. static MWPM (pp, 95% CI)", labelpad=3)
    ax_b.set_xlim(-1.05, 1.38)
    ax_b.set_ylim(-0.6, len(abl_specs) - 0.35)
    set_panel_title(ax_b, "b", "72Q 5-qubit ablations (R/S churn)")

    # Panel c: All 25 sliding 5-qubit windows across the 29-qubit chain (2,048 shots each)
    ax_c = fig.add_subplot(gs[1, 0])
    despine(ax_c)
    slide = rep["sliding_25_d5_windows_2048"]
    wins = slide["windows"]
    wx = np.array([w["start_check"] for w in wins])
    ga = np.array([w["all_age_gain_pp"] for w in wins])
    ga_lo = np.array([w["all_age_ci95_pp"][0] for w in wins])
    ga_hi = np.array([w["all_age_ci95_pp"][1] for w in wins])
    gs_ = np.array([w["spacelike_gain_pp"] for w in wins])

    ax_c.axhline(0.0, color="#444444", linestyle="--", linewidth=0.85)
    ax_c.fill_between(wx, ga_lo, ga_hi, color=PALETTE["blue"], alpha=0.14, linewidth=0)
    ax_c.plot(wx, ga, "-o", color=PALETTE["blue"], linewidth=1.4, markersize=3.4,
              label=f"All-edge age (mean {slide['mean_all_age_gain_pp']:+.2f} pp)")
    ax_c.plot(wx, gs_, "--s", color=PALETTE["orange"], linewidth=1.2, markersize=3.0, alpha=0.9,
              label=f"Space-like age (mean {slide['mean_spacelike_gain_pp']:+.2f} pp)")
    ax_c.axhline(slide["mean_all_age_gain_pp"], color=PALETTE["blue"], linestyle=":", linewidth=0.95)
    ax_c.set_xlabel("Window start check (4-check / 5-qubit slice)", labelpad=3)
    ax_c.set_ylabel("Net logical gain (pp)", labelpad=3)
    ax_c.set_xticks([0, 4, 8, 12, 16, 20, 24])
    ax_c.set_xlim(-0.7, 24.7)
    ax_c.set_ylim(-3.2, 2.7)
    set_panel_title(ax_c, "c", "All 25 sliding 5-qubit windows")
    ax_c.legend(frameon=False, loc="lower left", fontsize=7.2, handlelength=1.4, labelspacing=0.2)

    # Panel d: Full-code 105Q Willow rotated surface codes (8,192 shots each, ZERO truncation)
    ax_d = fig.add_subplot(gs[1, 1])
    despine(ax_d)
    mem_labels = ["$d=5, Z$\n($r=50$)", "$d=5, X$\n($r=50$)", "$d=7, Z$\n($r=70$)", "$d=7, X$\n($r=70$)"]
    arm_specs = [
        ("all_edges_age", "All-edge age", PALETTE["red"], "o", -0.26),
        ("spacelike_only_age", "Space-like", PALETTE["orange"], "s", -0.13),
        ("timelike_only_age", "Time-like", PALETTE["amber"], "^", 0.0),
        ("lag2plus_all_edges", r"Lag $\geq 2$ all", PALETTE["teal"], "d", 0.13),
        ("lag2plus_spacelike", r"Lag $\geq 2$ space", PALETTE["blue"], "v", 0.26),
    ]
    xd = np.arange(len(w_keys))
    ax_d.axhline(0.0, color="#444444", linestyle="--", linewidth=0.9)
    for akey, lbl, col, mk, dx in arm_specs:
        ms = np.array([willow[k]["decoding_8192"][akey]["net_gain_pp"] for k in w_keys])
        los = np.array([ms[i] - willow[k]["decoding_8192"][akey]["ci95_pp"][0] for i, k in enumerate(w_keys)])
        his = np.array([willow[k]["decoding_8192"][akey]["ci95_pp"][1] - ms[i] for i, k in enumerate(w_keys)])
        ax_d.errorbar(xd + dx, ms, yerr=[los, his], fmt=mk, color=col,
                      markersize=4.4, elinewidth=1.35, capsize=2.0, label=lbl)

    ax_d.set_xticks(xd)
    ax_d.set_xticklabels(mem_labels, fontsize=7.6)
    ax_d.set_ylabel("Net gain vs. static MWPM (pp)", labelpad=3)
    ax_d.set_xlim(-0.55, 3.55)
    ax_d.set_ylim(-1.28, 0.96)
    set_panel_title(ax_d, "d", "105Q Willow full-code MWPM")
    ax_d.legend(frameon=False, loc="upper center", ncol=2, fontsize=6.9,
                handlelength=1.0, columnspacing=0.8, labelspacing=0.18)

    fig.savefig(OUT_DIR / "fig5_hardware_transfer.pdf")
    fig.savefig(OUT_DIR / "fig5_hardware_transfer.png", dpi=300)
    plt.close(fig)


def build_figure_2_general() -> None:
    """New Fig. 2 (Priorities 2 & 5): Generalized theory & noisy calibration complexity ladder."""
    gen = json.loads((RESULTS_DIR / "general_theory_and_calibration.json").read_text())
    ext = json.loads((RESULTS_DIR / "extended_theory_summary.json").read_text())

    fig = plt.figure(figsize=(7.05, 5.15))
    gs = fig.add_gridspec(2, 2, wspace=0.31, hspace=0.38)

    # Panel a: Odd-d general weight-w two-round refractory ratio u_*(p; d, w) / p
    ax_a = fig.add_subplot(gs[0, 0])
    despine(ax_a)
    ds = [3, 5, 7, 9, 11, 15]
    part_a = gen["part_a_refractory_dw"]

    def _get_ratio(p_val: float, mode: str) -> np.ndarray:
        vals = []
        for d in ds:
            w = "1" if mode == "w1" else str((d - 1) // 2)
            row = [r for r in part_a[str(d)][w] if abs(r["p"] - p_val) < 1e-9][0]
            vals.append(row["ratio_to_p"])
        return np.array(vals, dtype=float)

    ax_a.semilogy(ds, _get_ratio(0.01, "half"), "-o", color=PALETTE["blue"], linewidth=1.8,
                  markersize=4.5, label=r"$w=(d{-}1)/2,\; p=10^{-2}$")
    ax_a.semilogy(ds, _get_ratio(0.001, "half"), "--s", color=PALETTE["teal"], linewidth=1.5,
                  markersize=4.0, label=r"$w=(d{-}1)/2,\; p=10^{-3}$")
    ax_a.semilogy(ds, _get_ratio(0.01, "w1"), "-^", color=PALETTE["red"], linewidth=1.6,
                  markersize=4.2, label=r"$w=1,\; p=10^{-2}$")
    ax_a.semilogy(ds, _get_ratio(0.001, "w1"), ":v", color=PALETTE["orange"], linewidth=1.3,
                  markersize=3.8, label=r"$w=1,\; p=10^{-3}$")
    ax_a.axhline(1.0, color="#555555", linestyle=":", linewidth=0.9)
    ax_a.text(3.2, 2.2, "i.i.d. line ($u/p = 1$)", fontsize=7.2, color="#444444")
    ax_a.annotate("0.58", xy=(15, 0.578), xytext=(12.2, 2e-4),
                  fontsize=7.3, color=PALETTE["blue"], fontweight="bold",
                  arrowprops={"arrowstyle": "->", "color": PALETTE["blue"], "lw": 0.9})
    ax_a.set_xlabel(r"Odd repetition-code distance $d$", labelpad=3)
    ax_a.set_ylabel(r"Normalized threshold $u_*(p; d, w) / p$", labelpad=3)
    ax_a.set_xticks(ds)
    ax_a.set_xlim(2.4, 15.6)
    ax_a.set_ylim(1e-28, 40)
    ax_a.set_yticks([1e-24, 1e-16, 1e-8, 1e0])
    set_panel_title(ax_a, "a", "Weight-$w$ refractory boundary")
    ax_a.legend(frameon=True, facecolor="white", framealpha=0.88, edgecolor="none",
                loc="lower left", fontsize=6.8, handlelength=1.35, labelspacing=0.20)

    # Panel b: Arbitrary finite calibration horizon K >= 2 unconditional d=3 minimax risk
    ax_b = fig.add_subplot(gs[0, 1])
    despine(ax_b)
    ks = np.array([2, 3, 4, 5, 6], dtype=int)
    k_cont = np.linspace(2.0, 6.0, 80)
    asym_pct = 100.0 * 10.0 / (21.0 * k_cont - 7.0)
    mm = gen["part_b_arbitrary_horizon_K"]["d3_unconditional_minimax_vA_p_vB_075"]
    ax_b.plot(k_cont, asym_pct, "-", color=PALETTE["navy"], linewidth=1.8,
              label=r"Exact limit $10/(21K{-}7)$")
    for p_val, lbl, col, mk in [
        (0.001, r"$p = 10^{-3}$", PALETTE["red"], "o"),
        (0.01, r"$p = 10^{-2}$", PALETTE["orange"], "s"),
        (0.03, r"$p = 0.03$", PALETTE["sky"], "^"),
    ]:
        ys = []
        for k in ks:
            row = [r for r in mm[str(k)] if abs(r["p"] - p_val) < 1e-9][0]
            ys.append(100.0 * row["minimax_rel_excess"])
        ax_b.plot(ks, ys, marker=mk, linestyle="none", markersize=5.0, color=col,
                  markeredgecolor="white", markeredgewidth=0.5, label=lbl, zorder=5)
    for k in ks:
        val = 100.0 * 10.0 / (21.0 * k - 7.0)
        ax_b.text(k + 0.05, val + 1.15, f"{val:.1f}%", fontsize=7.0,
                  color=PALETTE["navy"], ha="center", fontweight="bold")
    ax_b.set_xlabel(r"Calibration horizon $K$ (exact $K$-round match)", labelpad=3)
    ax_b.set_ylabel("Minimax relative excess risk (%)", labelpad=3)
    ax_b.set_xticks(ks)
    ax_b.set_xlim(1.7, 6.35)
    ax_b.set_ylim(0.0, 34.5)
    set_panel_title(ax_b, "b", "Arbitrary horizon-$K$ penalty ($d{=}3$)")
    ax_b.legend(frameon=False, loc="upper right", fontsize=7.3, handlelength=1.4, labelspacing=0.25)

    # Panel c: Universal odd-distance CSS stabilizer code bursty thresholds v_* = N0/(N0+N1)
    ax_c = fig.add_subplot(gs[1, 0])
    despine(ax_c)
    labels_c = [
        "Rep. [[3,1,3]]\n(1/3)",
        "Rep. [[5,1,5]]\n(1/2)",
        "Rep. [[7,1,7]]\n(1/2)",
        "Steane [[7,1,3]]\n(1/3)",
        "Surf. [[9,1,3]]\nbdry (2/5)",
        "Surf. [[9,1,3]]\ndegen. (1/4)",
        "Surf. [[9,1,3]]\ndegen. (1/5)",
        "Surf. [[25,1,5]]\nbdry (2/5)",
    ]
    v_lims = np.array([1/3, 0.5, 0.5, 1/3, 2/5, 0.25, 0.20, 2/5])
    bar_cols = [
        PALETTE["slate"], PALETTE["slate"], PALETTE["slate"],
        PALETTE["teal"],
        PALETTE["blue"], PALETTE["sky"], PALETTE["orange"],
        PALETTE["navy"],
    ]
    yc = np.arange(len(labels_c))[::-1]
    ax_c.barh(yc, v_lims, height=0.66, color=bar_cols, edgecolor="none", alpha=0.92)
    # Overlay exact finite-p (p=1e-4) markers where available
    css_map = {c["name"]: c for c in gen["part_c_css_stabilizer_codes"]}
    finite_pts = [
        (yc[0], css_map["Repetition [[3,1,3]]"]["exact_finite_p_K2"][0]["v_burst_exact_K2"]),
        (yc[1], css_map["Repetition [[5,1,5]]"]["exact_finite_p_K2"][0]["v_burst_exact_K2"]),
        (yc[2], css_map["Repetition [[7,1,7]]"]["exact_finite_p_K2"][0]["v_burst_exact_K2"]),
        (yc[3], css_map["Steane [[7,1,3]]"]["exact_finite_p_K2"][0]["v_burst_exact_K2"]),
        (yc[4], css_map["Rotated surface [[9,1,3]] (boundary string)"]["exact_finite_p_K2"][0]["v_burst_exact_K2"]),
    ]
    ax_c.scatter([v for _, v in finite_pts], [y for y, _ in finite_pts],
                 marker="D", s=22, color="#111111", zorder=5, label=r"Exact $p{=}10^{-4}$")
    for y, v, txt in zip(yc, v_lims, ["0.333", "0.500", "0.500", "0.333", "0.400 (×2)", "0.250 (×4)", "0.200 (×2)", "0.400"]):
        ax_c.text(v + 0.014, y, txt, va="center", ha="left", fontsize=6.8, color="#222222")
    ax_c.axvline(0.5, color="#888888", linestyle=":", linewidth=0.8)
    ax_c.set_yticks(yc)
    ax_c.set_yticklabels([s.replace("\n", " ") for s in labels_c], fontsize=6.7)
    ax_c.set_xlabel(r"Limiting bursty threshold $v_* = N_0 / (N_0 + N_1)$", labelpad=3)
    ax_c.set_xlim(0.0, 0.70)
    set_panel_title(ax_c, "c", "Universal CSS code thresholds")
    ax_c.legend(frameon=False, loc="center right", bbox_to_anchor=(1.01, 0.25),
                fontsize=6.8, handletextpad=0.3)

    # Panel d: Noisy-readout sample complexity (5-moment plug-in vs full 64-bin 3-round MLE)
    ax_d = fig.add_subplot(gs[1, 1])
    despine(ax_d)
    cal = ext["empirical_calibration_noisy"]
    ca = cal["curves"]["law_a"]["rows"]
    cb = cal["curves"]["law_b"]["rows"]
    ns_m = np.array([r["N"] for r in ca])
    ax_d.semilogx(ns_m, [100 * r["plugin_error_rate_unclipped"] for r in ca],
                  "--o", color=PALETTE["blue"], linewidth=1.35, markersize=3.0, alpha=0.85,
                  label="5-moment: Law A")
    ax_d.semilogx(ns_m, [100 * r["plugin_error_rate_unclipped"] for r in cb],
                  "--s", color=PALETTE["orange"], linewidth=1.35, markersize=3.0, alpha=0.85,
                  label="5-moment: Law B")

    pd_laws = gen["part_d_calibration_complexity"]["laws"]
    ma = pd_laws["law_a"]["empirical_mle_rows"]
    mb = pd_laws["law_b"]["empirical_mle_rows"]
    ns_e = np.array([r["N"] for r in ma if r["N"] <= 5000])
    ax_d.semilogx(ns_e, [100 * r["exact_mle_unconstrained_error_250"] for r in ma if r["N"] <= 5000],
                  "-o", color=PALETTE["navy"], linewidth=1.7, markersize=3.6,
                  label="64-bin MLE: Law A")
    ax_d.semilogx(ns_e, [100 * r["exact_mle_unconstrained_error_250"] for r in mb if r["N"] <= 5000],
                  "-s", color=PALETTE["red"], linewidth=1.7, markersize=3.6,
                  label="64-bin MLE: Law B")

    ax_d.axhline(5.0, color="#444444", linestyle=":", linewidth=0.9)
    ax_d.axvline(195, color=PALETTE["navy"], linestyle=":", linewidth=0.85, alpha=0.7)
    ax_d.axvline(395, color=PALETTE["red"], linestyle=":", linewidth=0.85, alpha=0.7)
    ax_d.axvline(185293, color=PALETTE["blue"], linestyle=":", linewidth=0.85, alpha=0.6)
    ax_d.axvline(627852, color=PALETTE["orange"], linestyle=":", linewidth=0.85, alpha=0.6)
    ax_d.axvline(66228968, color="#333333", linestyle="-.", linewidth=1.0, alpha=0.7)
    ax_d.text(5.2e7, 24.0, "Hoeffding box\n66.2M (dist.-free)", fontsize=6.2, color="#222222", ha="right", va="top")
    ax_d.annotate(r"$\sim\!10^3\times$ vs 5-mom." + "\n(same CLT criterion)",
                  xy=(395, 5.0), xytext=(2.4e3, 19.5),
                  fontsize=6.3, color=PALETTE["navy"], ha="center",
                  bbox={"boxstyle": "round,pad=0.18", "facecolor": "#F4F6F9", "edgecolor": "#BDC3C7", "lw": 0.6},
                  arrowprops={"arrowstyle": "->", "color": PALETTE["navy"], "lw": 0.85})
    ax_d.set_xlabel(r"Calibration shots $N$ (unknown $q_L, q_R$)", labelpad=3)
    ax_d.set_ylabel("Sign decision error (%)", labelpad=3)
    ax_d.set_xlim(40, 1.3e8)
    ax_d.set_ylim(-1.8, 49.0)
    ax_d.set_xticks([1e2, 1e3, 1e4, 1e5, 1e6, 1e7])
    set_panel_title(ax_d, "d", "Noisy calibration complexity")
    ax_d.legend(frameon=True, facecolor="white", framealpha=0.88, edgecolor="none",
                loc="upper right", fontsize=6.5, handlelength=1.35, labelspacing=0.18,
                bbox_to_anchor=(0.94, 1.00))

    fig.savefig(OUT_DIR / "fig2_general_theory.pdf")
    fig.savefig(OUT_DIR / "fig2_general_theory.png", dpi=300)
    plt.close(fig)


def build_figure_3_memory_hierarchy() -> None:
    """Fig. 3: Controlled 7/8-arm memory-length hierarchy (a-d, 40,960 paired circuits)
    + Exact Bayesian logical-coset decoding on [[9,1,3]] (e-f, MacWilliams FWHT)."""
    data = json.loads((RESULTS_DIR / "memory_hierarchy_summary.json").read_text())
    ex_data = json.loads((RESULTS_DIR / "exact_bayes_d3_validation.json").read_text())["part_a_exact_bayes_d3"]
    fig = plt.figure(figsize=(7.15, 7.25))
    gs = fig.add_gridspec(3, 2, wspace=0.33, hspace=0.43, height_ratios=[1.0, 1.0, 1.05])

    panels = [
        ("lag2_shared_x", "a", r"Lag-2 renewal, \texttt{Shared X}", (0, 0)),
        ("lag2_indep_x", "b", r"Lag-2 renewal, \texttt{Indep.\ X}", (0, 1)),
        ("lag3_shared_x", "c", r"Lag-3 renewal, \texttt{Shared X}", (1, 0)),
        ("nominal_shared_x", "d", r"Nominal bursty, \texttt{Shared X}", (1, 1)),
    ]
    arm_style = {
        "independent":  ("Independent",  "#7F8C8D", ":",  "x", 1.25, 4.0),
        "spatial_only": ("Spatial only", PALETTE["slate"], "--", "^", 1.35, 3.8),
        "markov_1":     ("Markov-1",     PALETTE["red"],   "-",  "s", 1.80, 4.4),
        "markov_2":     ("Markov-2",     PALETTE["orange"],"-",  "D", 1.65, 4.0),
        "markov_3":     ("Markov-3",     PALETTE["purple"],"-",  "v", 1.65, 4.0),
        "renewal_fit":  ("Renewal fit",  PALETTE["blue"],  "-",  "o", 1.85, 4.3),
        "hmm_fit":      ("HMM fit",      PALETTE["teal"],  "--", "P", 1.45, 4.0),
        "oracle":       ("Model oracle", "#111111",        ":",  ".", 1.40, 4.0),
    }
    handles_all: dict[str, any] = {}
    for rkey, letter, title, (ri, ci) in panels:
        ax = fig.add_subplot(gs[ri, ci])
        despine(ax)
        reg = data["regimes"][rkey]
        ds = np.array(reg["spec"]["distances"], dtype=int)
        for arm in reg["arms"]:
            lbl, col, ls, mk, lw, ms = arm_style[arm]
            ys = np.array([reg["distances"][str(d)]["error_rate_pct"][arm]["mean_pp"] for d in ds])
            lo = np.array([ys[i] - reg["distances"][str(d)]["error_rate_pct"][arm]["lo_pp"] for i, d in enumerate(ds)])
            hi = np.array([reg["distances"][str(d)]["error_rate_pct"][arm]["hi_pp"] - ys[i] for i, d in enumerate(ds)])
            line, = ax.plot(ds, ys, linestyle=ls, marker=mk, color=col, linewidth=lw,
                            markersize=ms, label=lbl, alpha=0.95)
            if arm in ("markov_1", "renewal_fit") or (rkey == "lag3_shared_x" and arm == "markov_2"):
                ax.fill_between(ds, ys - lo, ys + hi, color=col, alpha=0.10, linewidth=0)
            handles_all.setdefault(arm, line)

        # Annotate d=11 Markov-1 -> Renewal fit ratio cleanly at midpoint of arrow
        m1_11 = reg["distances"]["11"]["error_rate_pct"]["markov_1"]["mean_pp"]
        rf_11 = reg["distances"]["11"]["error_rate_pct"]["renewal_fit"]["mean_pp"]
        if m1_11 > rf_11 * 1.5:
            ax.annotate(
                "", xy=(11.0, rf_11 + 0.12), xytext=(11.0, m1_11 - 0.12),
                arrowprops={"arrowstyle": "<->", "color": PALETTE["navy"], "lw": 1.05},
            )
            ax.text(
                11.0, 0.5 * (m1_11 + rf_11), f"{m1_11/rf_11:.1f}×",
                ha="center", va="center", fontsize=6.9, fontweight="bold", color=PALETTE["navy"],
                bbox={"boxstyle": "round,pad=0.14", "facecolor": "white", "edgecolor": PALETTE["navy"], "lw": 0.55},
            )
        if rkey == "lag3_shared_x":
            ax.text(7.0, 12.6, "Markov-1 & 2 stall", fontsize=6.8, color=PALETTE["red"],
                    ha="center", fontweight="bold")
        elif rkey == "nominal_shared_x":
            ax.text(7.2, 4.7, "Markov-1 captures ~96%\nof memory gain", fontsize=6.6,
                    color=PALETTE["navy"], ha="center", va="top")
        ax.set_xticks(ds)
        ax.set_xlim(2.55, 11.75)
        ax.set_xlabel("Code distance $d$", labelpad=2.5)
        if ci == 0:
            ax.set_ylabel("Logical error rate (%)", labelpad=3)
        if rkey == "lag2_indep_x":
            ax.set_ylim(-0.2, 7.2)
        elif rkey == "lag2_shared_x":
            ax.set_ylim(0.0, 13.8)
        elif rkey == "lag3_shared_x":
            ax.set_ylim(0.0, 18.0)
        else:
            ax.set_ylim(0.0, 16.8)
        set_panel_title(ax, letter, title.replace(r"\texttt{", "").replace("}", "").replace(r".\ ", ". "))

    # Panel e: Zero-variance exact Bayes logical error rate vs. p (d=3, T=4, q_meas=0.002)
    ax_e = fig.add_subplot(gs[2, 0])
    despine(ax_e)
    sw_iz = ex_data["exact_p_sweeps"]["lag2_indep_z_t4_q002"]
    sw_sx = ex_data["exact_p_sweeps"]["lag2_shared_x_t4_q002"]
    ps = np.array([100.0 * r["p"] for r in sw_iz])
    ax_e.semilogy(ps, [r["markov_1_pct"] for r in sw_sx], "--s", color=PALETTE["red"], lw=1.45, ms=3.7,
                  label="Shared X: Markov-1")
    ax_e.semilogy(ps, [r["full_pct"] for r in sw_sx], "-o", color=PALETTE["navy"], lw=1.65, ms=3.9,
                  label="Shared X: Full renewal")
    ax_e.semilogy(ps, [r["markov_1_pct"] for r in sw_iz], "--^", color=PALETTE["orange"], lw=1.45, ms=3.8,
                  label="Indep. Z: Markov-1")
    ax_e.semilogy(ps, [r["full_pct"] for r in sw_iz], "-D", color=PALETTE["teal"], lw=1.65, ms=3.5,
                  label="Indep. Z: Full renewal")
    ax_e.annotate("3.55×", xy=(0.5, 0.0522), xytext=(1.35, 0.052),
                  fontsize=6.5, fontweight="bold", color=PALETTE["teal"], va="center",
                  arrowprops={"arrowstyle": "->", "color": PALETTE["teal"], "lw": 0.8})
    ax_e.annotate("3.07×", xy=(3.0, 0.953), xytext=(4.05, 0.44),
                  fontsize=6.5, fontweight="bold", color=PALETTE["teal"], va="center",
                  arrowprops={"arrowstyle": "->", "color": PALETTE["teal"], "lw": 0.8})
    ax_e.set_xlabel("Stationary fault rate $p$ (%)", labelpad=2.5)
    ax_e.set_ylabel("Exact Bayes logical error (%)", labelpad=3)
    ax_e.set_xlim(0.2, 8.4)
    ax_e.set_ylim(0.035, 32.0)
    set_panel_title(ax_e, "e", "Exact Bayes ($d{=}3, T{=}4, q{=}0.2\\%$)")
    ax_e.legend(frameon=False, loc="lower right", fontsize=6.1, handlelength=1.45, labelspacing=0.16)

    # Panel f: Paired M1 - Full misspecification gain (pp, 16,384 shots, 95% CI): Exact Bayes vs. FastExchange
    ax_f = fig.add_subplot(gs[2, 1])
    despine(ax_f)
    paired = ex_data["paired_16384_shots"]
    specs_f = [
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
    yf = np.arange(len(specs_f))[::-1]
    hf = 0.36
    vb = [paired[k]["decomposition"]["intrinsic_trunc_m1_minus_full_exact_pp"] for k, _ in specs_f]
    vfe = [paired[k]["decomposition"]["fe_trunc_m1_minus_full_samp"]["delta_pp"] for k, _ in specs_f]
    efe = [1.96 * paired[k]["decomposition"]["fe_trunc_m1_minus_full_samp"]["se_pp"] for k, _ in specs_f]
    ax_f.barh(yf + hf / 2, vb, height=hf, color=PALETTE["navy"], alpha=0.92, label="Exact Bayes (zero-var.)")
    ax_f.barh(yf - hf / 2, vfe, height=hf, xerr=efe, color=PALETTE["sky"], alpha=0.92,
              error_kw={"elinewidth": 0.95, "capsize": 1.6, "ecolor": "#1B2631"},
              label="FastExchange (16.4k shots)")
    ax_f.axvline(0.0, color="#444444", lw=0.75)
    ax_f.set_yticks(yf)
    ax_f.set_yticklabels([lbl for _, lbl in specs_f], fontsize=6.2)
    ax_f.set_xlabel(r"Truncation gain $\Delta R_{\mathrm{trunc}}$ (pp)", labelpad=2.5)
    ax_f.set_xlim(-0.1, 6.45)
    set_panel_title(ax_f, "f", "Exact vs. approximate gain ($d{=}3$)")
    ax_f.legend(frameon=False, loc="lower right", fontsize=6.0, handlelength=1.15, labelspacing=0.20)

    order = ["independent", "spatial_only", "markov_1", "markov_2", "markov_3", "renewal_fit", "hmm_fit", "oracle"]
    fig.legend(
        [handles_all[a] for a in order],
        [arm_style[a][0] for a in order],
        loc="upper center", bbox_to_anchor=(0.51, 0.992),
        ncol=4, frameon=False, fontsize=7.5, handlelength=1.8, columnspacing=1.2, labelspacing=0.22,
    )
    fig.subplots_adjust(top=0.905, left=0.10, right=0.985, bottom=0.065)
    fig.savefig(OUT_DIR / "fig3_memory_hierarchy.pdf")
    fig.savefig(OUT_DIR / "fig3_memory_hierarchy.png", dpi=300)
    plt.close(fig)


def build_figure_4_scaling_phase() -> None:
    """New Fig. 4 (Priorities 1 & 4): Dense d=5..15 effective decoding thresholds (FSS 95% CIs),
    5-category paired-bootstrap (p, v) phase diagram, & duration scaling."""
    data = json.loads((RESULTS_DIR / "scaling_phase_diagram.json").read_text())
    val = json.loads((RESULTS_DIR / "threshold_fss_validation.json").read_text())
    fig = plt.figure(figsize=(7.15, 5.40))
    gs = fig.add_gridspec(2, 2, wspace=0.30, hspace=0.41)

    d_cols = {
        5: PALETTE["sky"],
        7: PALETTE["blue"],
        9: PALETTE["teal"],
        11: PALETTE["orange"],
        13: PALETTE["red"],
        15: PALETTE["navy"],
    }
    d_show = [5, 7, 9, 11, 13, 15]

    def _plot_dense_panel(ax, reg_key: str, letter: str, label_name: str, xlim: tuple, m1_ha: str, fu_ha: str, fu_y: float, show_leg: bool):
        despine(ax)
        rv = val["regimes"][reg_key]
        ps_m1 = rv["p_grid_m1"]
        ps_fu = rv["p_grid_full"]
        for d in d_show:
            cm1 = rv["counts"]["markov_1"][str(d)]
            cfu = rv["counts"]["full_renewal"][str(d)]
            ym1 = [100.0 * cm1[f"{p:.3f}"][0] / cm1[f"{p:.3f}"][1] for p in ps_m1]
            yfu = [100.0 * cfu[f"{p:.3f}"][0] / cfu[f"{p:.3f}"][1] for p in ps_fu]
            ax.plot(np.array(ps_fu) * 100.0, yfu, "-o", color=d_cols[d], linewidth=1.35, markersize=2.6, label=f"$d={d}$")
            ax.plot(np.array(ps_m1) * 100.0, ym1, "--", color=d_cols[d], linewidth=0.95, alpha=0.65)
        fm1 = rv["fss"]["markov_1"]["d5_15"]["logistic_quad"]
        ffu = rv["fss"]["full_renewal"]["d5_15"]["logistic_quad"]
        rat = rv["fss"]["ratio"]["d5_15"]["pt"]
        t_m1, lo_m1, hi_m1 = fm1["p_c"] * 100.0, fm1["p_c_ci95"][0] * 100.0, fm1["p_c_ci95"][1] * 100.0
        t_fu, lo_fu, hi_fu = ffu["p_c"] * 100.0, ffu["p_c_ci95"][0] * 100.0, ffu["p_c_ci95"][1] * 100.0
        ax.axvspan(t_m1, t_fu, color=PALETTE["teal"], alpha=0.07, zorder=0)
        ax.axvspan(lo_m1, hi_m1, color=PALETTE["red"], alpha=0.20, zorder=1)
        ax.axvspan(lo_fu, hi_fu, color=PALETTE["navy"], alpha=0.20, zorder=1)
        ax.axvline(t_m1, color=PALETTE["red"], linestyle=":", linewidth=1.1)
        ax.axvline(t_fu, color=PALETTE["navy"], linestyle=":", linewidth=1.1)
        dx1 = -0.18 if m1_ha == "right" else 0.18
        dx2 = -0.18 if fu_ha == "right" else 0.22
        ax.text(t_m1 + dx1, 46.0, f"M1\n{t_m1:.2f}%", fontsize=6.7, color=PALETTE["red"],
                ha=m1_ha, va="top", fontweight="bold")
        ax.text(t_fu + dx2, fu_y, f"Full\n{t_fu:.2f}%", fontsize=6.7, color=PALETTE["navy"],
                ha=fu_ha, va="top", fontweight="bold",
                bbox={"boxstyle": "round,pad=0.13", "facecolor": "white", "alpha": 0.86, "edgecolor": "none"})
        ax.set_xlabel("Stationary fault rate $p$ (%)", labelpad=3)
        ax.set_ylabel("Logical error rate (%)", labelpad=3)
        ax.set_xlim(*xlim)
        ax.set_ylim(0.0, 48.5)
        set_panel_title(ax, letter, f"Eff. threshold: {label_name} ({rat:.2f}×)")
        if show_leg:
            ax.plot([], [], "-", color="#333333", linewidth=1.35, label="Full")
            ax.plot([], [], "--", color="#333333", linewidth=0.95, label="Markov-1")
            ax.legend(frameon=True, facecolor="white", framealpha=0.90, edgecolor="none",
                      loc="lower right", bbox_to_anchor=(1.0, 0.0), ncol=2, fontsize=6.5,
                      handlelength=1.2, columnspacing=0.6, labelspacing=0.15)

    _plot_dense_panel(fig.add_subplot(gs[0, 0]), "shared_x", "a", "Shared X", (1.2, 8.3), "right", "right", 46.0, True)
    _plot_dense_panel(fig.add_subplot(gs[0, 1]), "indep_z",  "b", "Indep. Z", (1.6, 12.4), "right", "left", 41.5, False)

    # Panel c: 5-category paired-bootstrap (B=2,000) 2D (p, v) phase diagram
    ax_c = fig.add_subplot(gs[1, 0])
    ph = val["phase_diagram_bootstrap"]
    p_grid = ph["p_grid"]
    v_grid = ph["v_grid"]
    cat_to_code = {
        "both_above_confirmed": 0,
        "boundary_uncertain": 1,
        "memory_stabilized_uncertain": 2,
        "memory_stabilized_confirmed": 3,
        "both_sub_confirmed": 4,
    }
    mat_full = np.zeros((len(v_grid), len(p_grid)))
    mat_m1 = np.zeros((len(v_grid), len(p_grid)))
    mat_cat = np.zeros((len(v_grid), len(p_grid)), dtype=int)
    for vi, v in enumerate(v_grid):
        for pi, p in enumerate(p_grid):
            cell = ph["cells"][f"p{int(round(p*1000)):03d}_v{int(round(v*100)):02d}"]
            mat_full[vi, pi] = cell["lambda_full"]
            mat_m1[vi, pi] = cell["lambda_m1"]
            mat_cat[vi, pi] = cat_to_code[cell["category"]]

    cmap = mpl.colors.ListedColormap(["#F2D7D5", "#ECEFF1", "#A3E4D7", "#117864", "#D4E6F1"])
    ax_c.imshow(mat_cat, origin="lower", aspect="auto", cmap=cmap, vmin=-0.5, vmax=4.5)
    for vi in range(len(v_grid)):
        for pi in range(len(p_grid)):
            lf, lm = mat_full[vi, pi], mat_m1[vi, pi]
            code = mat_cat[vi, pi]
            txt_col = "white" if code == 3 else "#1B2631"
            wt = "bold" if code in (2, 3) else "normal"
            suffix = "*" if code == 3 else ""
            ax_c.text(pi, vi, f"{lf:.2f}{suffix}\n({lm:.2f})", ha="center", va="center",
                      fontsize=6.2, color=txt_col, fontweight=wt, linespacing=1.06)
    ax_c.set_xticks(np.arange(len(p_grid)))
    ax_c.set_xticklabels([f"{100*p:.1f}" for p in p_grid], fontsize=7.2)
    ax_c.set_yticks(np.arange(len(v_grid)))
    ax_c.set_yticklabels([f"{v:.2f}" for v in v_grid], fontsize=7.2)
    ax_c.set_xticks(np.arange(-0.5, len(p_grid), 1), minor=True)
    ax_c.set_yticks(np.arange(-0.5, len(v_grid), 1), minor=True)
    ax_c.grid(which="minor", color="white", linestyle="-", linewidth=1.1)
    ax_c.tick_params(which="minor", bottom=False, left=False)
    ax_c.axhline(1.5, color="#111111", linestyle="--", linewidth=0.9, alpha=0.6)
    ax_c.set_xlabel("Stationary fault rate $p$ (%)", labelpad=3)
    ax_c.set_ylabel(r"Lag-2 return prob. $v = h(1)$", labelpad=3)
    set_panel_title(ax_c, "c", "Bootstrap regime map: $\\Lambda_{\\mathrm{full}}$ ($\\Lambda_{\\mathrm{M1}}$)")
    from matplotlib.patches import Patch
    leg_p = [
        Patch(facecolor="#D4E6F1", edgecolor="#999999", lw=0.5, label="Both >1 (10)"),
        Patch(facecolor="#117864", edgecolor="#999999", lw=0.5, label="Mem.-stab. conf. (5*)"),
        Patch(facecolor="#A3E4D7", edgecolor="#999999", lw=0.5, label="Mem.-stab. bdry (6)"),
        Patch(facecolor="#ECEFF1", edgecolor="#999999", lw=0.5, label="Uncertain (9)"),
        Patch(facecolor="#F2D7D5", edgecolor="#999999", lw=0.5, label="Both <1 (6)"),
    ]
    ax_c.legend(handles=leg_p, frameon=False, loc="upper center", bbox_to_anchor=(0.48, -0.21),
                ncol=3, fontsize=5.8, handlelength=0.85, columnspacing=0.5, handletextpad=0.25, labelspacing=0.2)

    # Panel d: Fixed d=7 varying memory duration T -> clean per-round eps_L scaling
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
        ax_d.plot(t_cont, fit_y, linestyle=ls, color=col, linewidth=1.25, alpha=0.65)
        ax_d.errorbar(ts, ys, yerr=ses, fmt=mk, color=col, markersize=4.4,
                      elinewidth=1.2, capsize=2.0,
                      label=f"{lbl} ($\\varepsilon_L={ep['eps_per_round_pct']:.2f}\\%$/rd)")
    ax_d.annotate(
        "", xy=(21, 8.2), xytext=(21, 22.6),
        arrowprops={"arrowstyle": "<->", "color": PALETTE["navy"], "lw": 1.05},
    )
    ax_d.text(20.5, 15.4, "−15.1 pp\n(4.6× $\\varepsilon_L$)", ha="right", va="center",
              fontsize=6.6, fontweight="bold", color=PALETTE["navy"])
    ax_d.set_xlabel("Memory duration $T$ (stabilizer rounds)", labelpad=3)
    ax_d.set_ylabel("Logical error rate (%) at $d=7$", labelpad=3)
    ax_d.set_xticks([3, 5, 7, 11, 15, 21])
    ax_d.set_xlim(2.0, 22.2)
    ax_d.set_ylim(0.0, 27.5)
    set_panel_title(ax_d, "d", "Per-round error scaling ($d=7$)")
    ax_d.legend(frameon=False, loc="upper left", fontsize=6.5, handlelength=1.2, labelspacing=0.22)

    fig.savefig(OUT_DIR / "fig4_scaling_phase_diagram.pdf")
    fig.savefig(OUT_DIR / "fig4_scaling_phase_diagram.png", dpi=300)
    plt.close(fig)


def build_figure_5_hardware_new() -> None:
    """New Fig. 5 (Priority 3): Multi-release Willow hardware correlation taxonomy & temporal decoding."""
    hw = json.loads((RESULTS_DIR / "hardware_joint_temporal.json").read_text())
    pa = hw["part_a_willow_105q"]
    pb = hw["part_b_willow_2026_rl"]
    pc = hw["part_c_joint_inference"]
    cdir = DATA_DIR / "hardware_joint_temporal"

    fig = plt.figure(figsize=(7.25, 5.65))
    gs = fig.add_gridspec(2, 2, wspace=0.40, hspace=0.60)

    # Panel a: Slow cross-shot TLS/drift trace on d7 X r70 site (0,8) + inset of within-shot L2..L10
    ax_a = fig.add_subplot(gs[0, 0])
    despine(ax_a)
    m7x = pa["memories"]["d7_at_q6_7_X_r70"]["correlations"]
    trace = np.array(m7x["cross_shot_ac1_full"]["top_site_block_rates"], dtype=float) * 100.0
    xs_blk = np.arange(len(trace)) * 0.5 + 0.25  # in thousands of shots (0..50k)
    ax_a.axvspan(0, 25, color="#EAEDED", alpha=0.65, zorder=0)
    ax_a.axvline(25, color="#444444", linestyle="--", linewidth=0.9)
    ax_a.plot(xs_blk, trace, "-", color=PALETTE["navy"], linewidth=1.25)
    tr_mean = trace[:50].mean()
    ax_a.axhline(tr_mean, color=PALETTE["red"], linestyle=":", linewidth=1.0)
    ax_a.text(12.5, 12.15, "Train (0–25k)", ha="center", va="bottom",
              fontsize=6.6, color="#555555", fontweight="bold")
    ax_a.text(37.5, 12.15, "Held-out test", ha="center", va="bottom",
              fontsize=6.6, color=PALETTE["navy"], fontweight="bold")
    ax_a.text(1.2, 10.6, "Site (0,8)\n" + r"$\mathrm{ac}_1 = 0.927$", fontsize=6.5,
              color=PALETTE["navy"], fontweight="bold", va="top")
    ax_a.text(1.2, tr_mean + 0.22, f"Train mean ({tr_mean:.1f}%)", fontsize=6.0,
              color=PALETTE["red"], va="bottom")
    ax_a.set_xlabel("Sequential shot index (thousands)", labelpad=3)
    ax_a.set_ylabel("Stabilizer firing rate (%)", labelpad=3)
    ax_a.set_xlim(0, 50)
    ax_a.set_ylim(4.4, 13.3)
    set_panel_title(ax_a, "a", "Willow multi-round drift (DEM: $\\Delta t{\\leq}1$)")

    # Clean inset in wide-open upper-right area over test region
    ax_in = ax_a.inset_axes([0.66, 0.43, 0.32, 0.35])
    despine(ax_in)
    ax_in.set_facecolor("white")
    lags = [2, 3, 4, 5, 10]
    lx = np.arange(len(lags))
    m_r = [1e3 * m7x["within_shot_same_site"][str(k)]["mean_r"] for k in lags]
    mx_r = [1e3 * m7x["within_shot_same_site"][str(k)]["max_r"] for k in lags]
    ax_in.plot(lx, mx_r, "-o", color=PALETTE["orange"], linewidth=1.15, markersize=2.6, label="Max")
    ax_in.plot(lx, m_r, "-s", color=PALETTE["blue"], linewidth=1.15, markersize=2.4, label="Mean")
    ax_in.set_xticks(lx)
    ax_in.set_xticklabels([f"L{k}" for k in lags], fontsize=5.8)
    ax_in.tick_params(axis="y", labelsize=5.8)
    ax_in.set_ylabel(r"$r\ (\times 10^{-3})$", fontsize=5.8, labelpad=1)
    ax_in.set_title("Within-shot", fontsize=6.0, pad=1.5, color="#333333")
    ax_in.set_ylim(0, 31)
    ax_in.legend(frameon=False, fontsize=5.4, loc="upper right", handlelength=0.85, labelspacing=0.10, borderaxespad=0.2)

    # Panel b: 2024 105Q Willow 12 memories (300,000 held-out shots) — stratified 500-shot block bootstrap (B=10,000)
    val_boot = json.loads((RESULTS_DIR / "validation_css_burst_bootstrap.json").read_text())
    p3 = val_boot["part3_hardware_bootstrap_factorial"]
    b24 = p3["boot_2024"]
    ax_b = fig.add_subplot(gs[0, 1])
    despine(ax_b)
    groups_b = [
        ("All 12\n(300k)", "all_12_300k"),
        ("$d=5$\n(200k)", "d5_8_200k"),
        ("$d=7$\n(100k)", "d7_4_100k"),
        ("$Z$-basis\n(150k)", "Z_basis_150k"),
        ("$X$-basis\n(150k)", "X_basis_150k"),
    ]
    yb = np.arange(len(groups_b))[::-1]
    ax_b.axvline(0.0, color="#444444", linestyle="--", linewidth=0.9)
    for off, ckey, lbl, col, mk in [
        (+0.22, "lag23_corr_b500",       r"Spitz lag 2–3 edges ($\Delta t{\geq}2$)", PALETTE["red"], "^"),
        (0.00,  "tls_shrunk_corr_b500",  "Causal TLS (shrunk)", PALETTE["blue"], "o"),
        (-0.22, "tls_unshrunk_corr_b500","Causal TLS (unshrunk)", PALETTE["teal"], "s"),
    ]:
        ms, los, his, ps_b = [], [], [], []
        for _, gkey in groups_b:
            entry = b24[gkey][ckey]
            dm = entry["delta_pp"]
            lo, hi = entry["boot_ci95_pp"]
            ms.append(dm); los.append(dm - lo); his.append(hi - dm); ps_b.append(entry["boot_p_two"])
        ax_b.errorbar(ms, yb + off, xerr=[los, his], fmt=mk, color=col, markersize=4.4,
                      elinewidth=1.35, capsize=2.0, label=lbl)
        for yi, dm, lo_w, hi_w, pv in zip(yb, ms, los, his, ps_b):
            if pv < 0.05:
                star = "**" if pv < 0.01 else "*"
                xpos = dm + hi_w + 0.006 if dm >= 0 else dm - lo_w - 0.006
                ha = "left" if dm >= 0 else "right"
                ax_b.text(xpos, yi + off, star, va="center", ha=ha, fontsize=7.5,
                          color=col, fontweight="bold")
    ax_b.set_yticks(yb)
    ax_b.set_yticklabels([g[0] for g in groups_b], fontsize=7.0)
    ax_b.set_xlabel("Gain vs. static corr. MWPM (pp, block boot.)", labelpad=3)
    ax_b.set_xlim(-0.165, 0.145)
    ax_b.set_ylim(-0.62, len(groups_b) - 0.42)
    set_panel_title(ax_b, "b", "2024 Willow (12 memories, 300k shots)")
    ax_b.legend(frameon=False, loc="upper center", bbox_to_anchor=(0.48, -0.24),
                ncol=2, fontsize=6.1, handlelength=1.1, columnspacing=0.7, labelspacing=0.16)

    # Panel c: 2026 Nature RL-control Willow d=7 r=70 (200,000 held-out shots) — 500-shot block bootstrap (B=10,000)
    ax_c = fig.add_subplot(gs[1, 0])
    despine(ax_c)
    b26 = p3["boot_2026"]
    rng_b = np.random.default_rng(2026)

    def _blk_boot_single(e_base: np.ndarray, e_alt: np.ndarray, blk: int = 500, n_boot: int = 10000):
        diff = (e_base.astype(np.int8) - e_alt.astype(np.int8)).reshape(-1, blk).mean(axis=1) * 100.0
        nb = len(diff)
        idx = rng_b.integers(0, nb, size=(n_boot, nb))
        boots = diff[idx].mean(axis=1)
        dm = float(diff.mean())
        lo, hi = float(np.percentile(boots, 2.5)), float(np.percentile(boots, 97.5))
        p_two = float(2.0 * min(np.mean(boots <= 0.0), np.mean(boots >= 0.0)))
        return dm, lo, hi, min(p_two, 1.0)

    rows_c = [
        ("All 4\n(200k)", "json", "all_4_200k"),
        ("Trad. $Z$\n(50k)", "npz", "trad_d7_0+0j_Z_r070"),
        ("Trad. $X$\n(50k)", "npz", "trad_d7_0+0j_X_r070"),
        ("RL $Z$\n(50k)", "npz", "rl_d7_0+0j_Z_r070"),
        ("RL $X$\n(50k)", "npz", "rl_d7_0+0j_X_r070"),
    ]
    yc = np.arange(len(rows_c))[::-1]
    ax_c.axvline(0.0, color="#444444", linestyle="--", linewidth=0.9)
    for off, pname, akey, jkey, lbl, col, mk in [
        (+0.19, "si1000",   "e_sh", "si1000_tls_shrunk_b500",   "SI1000 + TLS (shrunk)",   PALETTE["blue"], "o"),
        (0.00,  "si1000",   "e_un", "si1000_tls_unshrunk_b500", "SI1000 + TLS (unshrunk)", PALETTE["teal"], "s"),
        (-0.19, "freq_cal", "e_sh", "freq_cal_tls_shrunk_b500", "Freq.-cal. + TLS (shr.)", PALETTE["orange"], "D"),
    ]:
        ms, los, his, ps_c = [], [], [], []
        for _, kind, key in rows_c:
            if kind == "json":
                st = b26[key][jkey]
                dm = st["delta_pp"]; lo, hi = st["boot_ci95_pp"]; pv = st["boot_p_two"]
            else:
                z = np.load(cdir / f"B_{key}_{pname}_errs.npz")
                dm, lo, hi, pv = _blk_boot_single(z["e_cor"], z[akey])
            ms.append(dm); los.append(dm - lo); his.append(hi - dm); ps_c.append(pv)
        ax_c.errorbar(ms, yc + off, xerr=[los, his], fmt=mk, color=col, markersize=4.3,
                      elinewidth=1.3, capsize=2.0, label=lbl)
        for yi, dm, lo_w, hi_w, pv in zip(yc, ms, los, his, ps_c):
            if pv < 0.05:
                star = "**" if pv < 0.01 else "*"
                xpos = dm + hi_w + 0.005 if dm >= 0 else dm - lo_w - 0.005
                ha = "left" if dm >= 0 else "right"
                ax_c.text(xpos, yi + off, star, va="center", ha=ha, fontsize=7.5,
                          color=col, fontweight="bold")
    ax_c.set_yticks(yc)
    ax_c.set_yticklabels([r[0] for r in rows_c], fontsize=7.0)
    ax_c.set_xlabel("Gain vs. static corr. MWPM (pp, block boot.)", labelpad=3)
    ax_c.set_xlim(-0.075, 0.225)
    ax_c.set_ylim(-0.62, len(rows_c) - 0.42)
    set_panel_title(ax_c, "c", "2026 RL Willow ($d{=}7$, 200k shots)")
    ax_c.legend(frameon=False, loc="upper center", bbox_to_anchor=(0.48, -0.24),
                ncol=2, fontsize=6.1, handlelength=1.1, columnspacing=0.7, labelspacing=0.16)

    # Panel d: Matched 2x2 factorial decoding hierarchy (2024 Willow, 32,768 identical shots)
    ax_d = fig.add_subplot(gs[1, 1])
    despine(ax_d)
    f2_rates = p3["factorial_2x2"]["pooled_rates_pct"]
    eu_c = np.concatenate([
        np.load(cdir / f"A_{k}_errs.npz")["e_unc"][:8192].astype(bool)
        for k in ("d5_at_q6_5_Z_r50", "d5_at_q6_5_X_r50", "d7_at_q6_7_Z_r70", "d7_at_q6_7_X_r70")
    ])
    labels_d = [
        "Uncorr. MWPM",
        "A: Static corr.",
        "B: TLS corr.",
        "Pub. RL corr.",
        "HMM + BP",
        "C: Static BP",
        "D: TLS + BP",
    ]
    vals_d = [
        100.0 * eu_c.mean(),
        f2_rates["A_pm_static"],
        f2_rates["B_pm_tls"],
        f2_rates["pub_corr_rl"],
        f2_rates["within_shot_hmm_bm"],
        f2_rates["C_bm_static"],
        f2_rates["D_bm_tls"],
    ]
    cols_d = ["#95A5A6", PALETTE["slate"], PALETTE["teal"], PALETTE["orange"], PALETTE["sky"], PALETTE["blue"], PALETTE["navy"]]
    yd = np.arange(len(labels_d))[::-1]
    ax_d.barh(yd, vals_d, height=0.62, color=cols_d, alpha=0.93)
    for y, v in zip(yd, vals_d):
        ax_d.text(v + 0.30, y, f"{v:.2f}%", va="center", ha="left", fontsize=6.5,
                  color="#1B2631", fontweight="bold" if v < 13.7 else "normal")
    ax_d.axvline(vals_d[1], color=PALETTE["slate"], linestyle=":", linewidth=0.85, alpha=0.7)
    ax_d.annotate(
        r"$A{-}C$: $+0.59$ pp" + "\n(BP, $p<10^{-4}$)\n" + r"$C{-}D$: $+0.003$ pp" + "\n(TLS, $p=0.94$)",
        xy=(vals_d[-1] + 4.3, 0.5), xytext=(23.1, 2.35),
        fontsize=5.8, color=PALETTE["navy"], fontweight="bold", ha="center", va="center",
        bbox={"boxstyle": "round,pad=0.18", "facecolor": "#F4F6F9", "edgecolor": PALETTE["navy"], "lw": 0.55},
        arrowprops={"arrowstyle": "->", "color": PALETTE["navy"], "lw": 0.8},
    )
    ax_d.set_yticks(yd)
    ax_d.set_yticklabels(labels_d, fontsize=6.8)
    ax_d.set_xlabel("Pooled logical error rate (%)", labelpad=3)
    ax_d.set_xlim(0.0, 28.6)
    set_panel_title(ax_d, "d", "Matched $2{\\times}2$ factorial (32.8k shots)")

    fig.savefig(OUT_DIR / "fig5_hardware_transfer.pdf")
    fig.savefig(OUT_DIR / "fig5_hardware_transfer.png", dpi=300)
    plt.close(fig)


def build_figure_s3_all4_layouts() -> None:
    """Supplementary Fig. S3: All 4 layout/basis cells (Sweep D, p=0.04, v=0.75, d=3..13)."""
    data = json.loads((RESULTS_DIR / "scaling_phase_diagram.json").read_text())["sweep_d_all_4_layouts_p040"]
    ds = np.array(data["distances"], dtype=int)
    fig, axes = plt.subplots(1, 4, figsize=(7.15, 2.35), sharex=True, sharey=False)
    specs = [
        ("indep_z", "a", "Indep. Z"),
        ("indep_x", "b", "Indep. X"),
        ("shared_z", "c", "Shared Z"),
        ("shared_x", "d", "Shared X"),
    ]
    handles = None
    for ax, (ck, letter, title) in zip(axes, specs):
        despine(ax)
        c = data["cells"][ck]
        pts = c["points"]
        for arm, lbl, col, ls, mk in [
            ("spatial_only", "Spatial only", PALETTE["slate"], "--", "^"),
            ("markov_1", "Markov-1", PALETTE["red"], "-", "s"),
            ("full_renewal", "Full renewal", PALETTE["blue"], "-", "o"),
        ]:
            ys = [pts[str(d)][arm]["rate_pct"] for d in ds]
            ses = [1.96 * pts[str(d)][arm]["se_pct"] for d in ds]
            ax.errorbar(ds, ys, yerr=ses, linestyle=ls, marker=mk, color=col,
                        linewidth=1.35, markersize=3.5, capsize=1.6, label=lbl)
        lm1 = c["lambda"]["markov_1"]["lambda"]
        lfu = c["lambda"]["full_renewal"]["lambda"]
        ax.text(0.04, 0.94, f"$\\Lambda_{{\\mathrm{{M1}}}}={lm1:.2f}$\n$\\Lambda_{{\\mathrm{{full}}}}={lfu:.2f}$",
                transform=ax.transAxes, va="top", ha="left", fontsize=6.4,
                color=PALETTE["navy"],
                bbox={"boxstyle": "round,pad=0.14", "facecolor": "white", "alpha": 0.85, "edgecolor": "#CCCCCC", "lw": 0.5})
        ax.set_xticks(ds)
        ax.set_xlabel("$d$", labelpad=2)
        ymax_cur = ax.get_ylim()[1]
        ax.set_ylim(0.0, ymax_cur * 1.16)
        set_panel_title(ax, letter, title, size=8.4)
        if handles is None:
            handles, labels = ax.get_legend_handles_labels()
    axes[0].set_ylabel("Logical error (%)", labelpad=3)
    fig.legend(handles, labels, loc="upper center", bbox_to_anchor=(0.5, 1.03),
               ncol=3, frameon=False, fontsize=7.4)
    fig.tight_layout(rect=(0, 0, 1, 0.92))
    fig.savefig(OUT_DIR / "figS3_all4_layouts.pdf")
    fig.savefig(OUT_DIR / "figS3_all4_layouts.png", dpi=300)
    plt.close(fig)


def build_figure_s5_validation() -> None:
    """Supplementary Fig. S5: FSS collapses, hardware-informed burst sweep, & 127-code CSS audit."""
    from scipy.special import expit
    fss_d = json.loads((RESULTS_DIR / "threshold_fss_validation.json").read_text())
    aud = json.loads((RESULTS_DIR / "validation_css_burst_bootstrap.json").read_text())

    fig = plt.figure(figsize=(7.20, 5.30))
    gs = fig.add_gridspec(2, 2, wspace=0.31, hspace=0.41)
    d_cols = {5: PALETTE["sky"], 7: PALETTE["blue"], 9: PALETTE["teal"],
              11: PALETTE["orange"], 13: PALETTE["red"], 15: PALETTE["navy"]}
    d_mks = {5: "o", 7: "s", 9: "^", 11: "D", 13: "v", 15: "P"}

    def _collapse_panel(ax, reg_key: str, letter: str, title: str, show_leg: bool):
        despine(ax)
        rv = fss_d["regimes"][reg_key]
        for arm, ls_fit, c_fit, offset_lbl in [
            ("full_renewal", "-", PALETTE["navy"], "Full"),
            ("markov_1", "--", PALETTE["red"], "M1"),
        ]:
            fit = rv["fss"][arm]["d5_15"]["logistic_quad"]
            pc, inu, a0, a1, a2 = fit["params"]
            p_win = fit["p_grid_used"]
            xs_all = []
            for d in [5, 7, 9, 11, 13, 15]:
                cnt = rv["counts"][arm][str(d)]
                ps = np.array(p_win, dtype=float)
                xs = (ps - pc) * (d ** inu)
                ys = np.array([100.0 * cnt[f"{p:.3f}"][0] / cnt[f"{p:.3f}"][1] for p in p_win])
                xs_all.extend(xs)
                ax.scatter(xs, ys, s=16 if arm == "full_renewal" else 13,
                           marker=d_mks[d],
                           color=d_cols[d] if arm == "full_renewal" else "none",
                           edgecolors=d_cols[d], linewidths=0.85,
                           alpha=0.9, label=f"$d={d}$" if (show_leg and arm == "full_renewal") else None)
            xg = np.linspace(min(xs_all), max(xs_all), 120)
            ax.plot(xg, 100.0 * expit(a0 + a1 * xg + a2 * xg * xg),
                    linestyle=ls_fit, color=c_fit, linewidth=1.35, alpha=0.85,
                    label=f"{offset_lbl} ($\\chi^2$/dof={fit['chi2_per_dof']:.2f})")
        ax.axvline(0.0, color="#666666", linestyle=":", linewidth=0.85)
        ax.set_xlabel(r"Scaling variable $(p - p_c)\,d^{1/\nu}$", labelpad=3)
        ax.set_ylabel("Logical error rate (%)", labelpad=3)
        ax.set_ylim(0.0, 48.0)
        set_panel_title(ax, letter, title)
        ax.legend(frameon=False, loc="upper left", fontsize=6.1, ncol=2 if show_leg else 1,
                  handlelength=1.1, columnspacing=0.55, labelspacing=0.16)

    _collapse_panel(fig.add_subplot(gs[0, 0]), "indep_z",  "a", "FSS collapse: Indep. Z ($d=5$–$15$)", True)
    _collapse_panel(fig.add_subplot(gs[0, 1]), "shared_x", "b", "FSS collapse: Shared X ($d=5$–$15$)", False)

    # Panel c: Hardware-informed 2-state Markov-modulated burst/leakage sweep (d=11, lambda=0.72)
    ax_c = fig.add_subplot(gs[1, 0])
    despine(ax_c)
    p2 = aud["part2_hw_informed_burst"]["regimes"]
    r_keys = ["willow_mean_L2_004", "willow_max_L2_021", "elevated_L2_060", "strong_L2_120", "severe_L2_200"]
    l2_vals = np.array([p2[k]["hmm_params"]["r_lag2"] for k in r_keys])
    xc = np.arange(len(r_keys))
    ax_c.axvspan(-0.4, 1.35, color="#EAEDED", alpha=0.75, zorder=0)
    ax_c.text(0.47, 21.0, "Willow range\n(null gap)", ha="center", va="top",
              fontsize=6.2, color="#444444", fontweight="bold")
    for ak, lbl, col, ls, mk in [
        ("independent_pct", "Independent", "#7F8C8D", ":", "x"),
        ("markov_1_pct",    "Markov-1",    PALETTE["red"], "-", "s"),
        ("markov_2_pct",    "Markov-2",    PALETTE["orange"], "--", "D"),
        ("full_hmm_pct",    "Full 2-st. HMM", PALETTE["blue"], "-", "o"),
    ]:
        ys = np.array([p2[k]["by_d"]["11"][ak] for k in r_keys])
        ax_c.plot(xc, ys, linestyle=ls, marker=mk, color=col, linewidth=1.55, markersize=4.3, label=lbl)
    ax_c.annotate(
        "+1.76 pp\n(±1.17)", xy=(2, p2["elevated_L2_060"]["by_d"]["11"]["full_hmm_pct"]),
        xytext=(2.0, 9.0), ha="center", va="top", fontsize=6.2, fontweight="bold", color=PALETTE["navy"],
        arrowprops={"arrowstyle": "->", "color": PALETTE["navy"], "lw": 0.85},
    )
    ax_c.set_xticks(xc)
    ax_c.set_xticklabels([f"{v:.3f}" for v in l2_vals], fontsize=7.0)
    ax_c.set_xlabel(r"Latent fault lag-2 autocorr.\ $L_2$ ($\lambda=0.72$)", labelpad=3)
    ax_c.set_ylabel("Logical error (%) at $d=11$", labelpad=3)
    ax_c.set_ylim(3.0, 22.0)
    set_panel_title(ax_c, "c", "Phenomenological burst sweep")
    ax_c.legend(frameon=False, loc="lower left", fontsize=6.4, handlelength=1.3, labelspacing=0.18)

    # Panel d: Independent audit of 120 random + 7 standard CSS codes (Theorem 3)
    ax_d = fig.add_subplot(gs[1, 1])
    despine(ax_d)
    p1 = aud["part1_css_audit"]
    vs_r = np.array(p1["random_v_star_samples"], dtype=float)
    dx_r = np.array(p1["random_dx_samples"], dtype=int)
    # Count exact unique rational bins rounded to 4 decimals
    cats = sorted(set(np.round(vs_r, 4)) | {0.2000, 0.2500, 0.4000})
    lbl_map = {0.2: "1/5\n(Surf.)", 0.25: "1/4\n(Surf.)", 0.3333: "1/3", 0.4: "2/5\n(Surf.)", 0.5: "1/2", 0.6667: "2/3"}
    x_pos = np.arange(len(cats))
    c_d3 = [int(((np.round(vs_r, 4) == v) & (dx_r == 3)).sum()) for v in cats]
    c_d5 = [int(((np.round(vs_r, 4) == v) & (dx_r == 5)).sum()) for v in cats]
    c_d7 = [int(((np.round(vs_r, 4) == v) & (dx_r == 7)).sum()) for v in cats]
    ax_d.bar(x_pos, c_d3, width=0.62, color=PALETTE["blue"], label="Random $d_X=3$ (93)")
    ax_d.bar(x_pos, c_d5, width=0.62, bottom=c_d3, color=PALETTE["teal"], label="Random $d_X=5$ (25)")
    ax_d.bar(x_pos, c_d7, width=0.62, bottom=np.array(c_d3) + np.array(c_d5), color=PALETTE["orange"], label="Random $d_X=7$ (2)")
    for xi, tot in zip(x_pos, np.array(c_d3) + np.array(c_d5) + np.array(c_d7)):
        if tot > 0:
            ax_d.text(xi, tot + 1.8, str(tot), ha="center", va="bottom", fontsize=6.6, fontweight="bold", color="#222222")
    # Annotate non-monotonicity: 2 random codes > 1/2 and surface code < 1/3!
    ax_d.annotate("2 deg. codes\n$v_*=2/3>1/2$", xy=(len(cats) - 1, 2.5), xytext=(len(cats) - 1.55, 36),
                  ha="center", fontsize=6.1, color=PALETTE["red"], fontweight="bold",
                  arrowprops={"arrowstyle": "->", "color": PALETTE["red"], "lw": 0.8})
    ax_d.text(0.02, 0.72, "127/127 verified\n0 violations\nmax $|\\Delta v|$\n$=5.2{\\times}10^{-5}$",
              transform=ax_d.transAxes, va="top", ha="left", fontsize=5.8, color=PALETTE["navy"],
              bbox={"boxstyle": "round,pad=0.18", "facecolor": "#F4F6F9", "edgecolor": "#BDC3C7", "lw": 0.55})
    ax_d.set_xticks(x_pos)
    ax_d.set_xticklabels([lbl_map.get(v, f"{v:.2f}") for v in cats], fontsize=6.4)
    ax_d.set_xlabel(r"Limiting bursty threshold $v_* = N_0 / (N_0 + N_1)$", labelpad=3)
    ax_d.set_ylabel("Random CSS code count", labelpad=3)
    ax_d.set_xlim(-0.65, len(cats) - 0.35)
    ax_d.set_ylim(0, 108)
    set_panel_title(ax_d, "d", "120 random CSS codes")
    ax_d.legend(frameon=False, loc="upper right", fontsize=6.0, handlelength=1.0, labelspacing=0.18)

    fig.savefig(OUT_DIR / "figS5_validation_audits.pdf")
    fig.savefig(OUT_DIR / "figS5_validation_audits.png", dpi=300)
    plt.close(fig)


def build_figure_s6_exact_bayes() -> None:
    """Supplementary Fig. S6: Exact d=3 rotated surface-code Bayesian coset decoding vs. FastExchange."""
    data = json.loads((RESULTS_DIR / "exact_bayes_d3_validation.json").read_text())["part_a_exact_bayes_d3"]
    fig, (ax_a, ax_b) = plt.subplots(1, 2, figsize=(7.20, 2.85), gridspec_kw={"width_ratios": [1.0, 1.18], "wspace": 0.42})

    # Panel a: Zero-variance exact Bayes logical error rate vs. p (T=4, q_meas=0.002)
    despine(ax_a)
    sw_iz = data["exact_p_sweeps"]["lag2_indep_z_t4_q002"]
    sw_sx = data["exact_p_sweeps"]["lag2_shared_x_t4_q002"]
    ps = np.array([100.0 * r["p"] for r in sw_iz])
    ax_a.semilogy(ps, [r["markov_1_pct"] for r in sw_sx], "--s", color=PALETTE["red"], lw=1.45, ms=3.8,
                  label="Shared X: Markov-1")
    ax_a.semilogy(ps, [r["full_pct"] for r in sw_sx], "-o", color=PALETTE["navy"], lw=1.65, ms=4.0,
                  label="Shared X: Full renewal")
    ax_a.semilogy(ps, [r["markov_1_pct"] for r in sw_iz], "--^", color=PALETTE["orange"], lw=1.45, ms=3.9,
                  label="Indep. Z: Markov-1")
    ax_a.semilogy(ps, [r["full_pct"] for r in sw_iz], "-D", color=PALETTE["teal"], lw=1.65, ms=3.6,
                  label="Indep. Z: Full renewal")
    # Annotate 3.55x at p=0.5% and 3.07x at p=3% for Indep. Z
    ax_a.annotate("3.55×", xy=(0.5, 0.0522), xytext=(1.35, 0.052),
                  fontsize=6.4, fontweight="bold", color=PALETTE["teal"], va="center",
                  arrowprops={"arrowstyle": "->", "color": PALETTE["teal"], "lw": 0.8})
    ax_a.annotate("3.07×", xy=(3.0, 0.953), xytext=(4.05, 0.46),
                  fontsize=6.4, fontweight="bold", color=PALETTE["teal"], va="center",
                  arrowprops={"arrowstyle": "->", "color": PALETTE["teal"], "lw": 0.8})
    ax_a.set_xlabel("Stationary fault rate $p$ (%)", labelpad=3)
    ax_a.set_ylabel("Exact Bayes logical error (%)", labelpad=3)
    ax_a.set_xlim(0.2, 8.4)
    ax_a.set_ylim(0.035, 32.0)
    set_panel_title(ax_a, "a", "Exact Bayes ($d{=}3, T{=}4, q{=}0.2\\%$)")
    ax_a.legend(frameon=False, loc="lower right", fontsize=6.1, handlelength=1.45, labelspacing=0.18)

    # Panel b: Paired M1 - Full gain (pp, 16,384 shots, 95% CI): Exact Bayes vs. FastExchange
    despine(ax_b)
    paired = data["paired_16384_shots"]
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
    h = 0.36
    vb = [paired[k]["decomposition"]["intrinsic_trunc_m1_minus_full_exact_pp"] for k, _ in specs_b]
    vfe = [paired[k]["decomposition"]["fe_trunc_m1_minus_full_samp"]["delta_pp"] for k, _ in specs_b]
    efe = [1.96 * paired[k]["decomposition"]["fe_trunc_m1_minus_full_samp"]["se_pp"] for k, _ in specs_b]
    ax_b.barh(yb + h / 2, vb, height=h, color=PALETTE["navy"], alpha=0.92, label="Exact Bayes (zero-var.)")
    ax_b.barh(yb - h / 2, vfe, height=h, xerr=efe, color=PALETTE["sky"], alpha=0.92,
              error_kw={"elinewidth": 0.95, "capsize": 1.6, "ecolor": "#1B2631"},
              label="FastExchange (16.4k shots)")
    ax_b.axvline(0.0, color="#444444", lw=0.75)
    ax_b.set_yticks(yb)
    ax_b.set_yticklabels([lbl for _, lbl in specs_b], fontsize=6.4)
    ax_b.set_xlabel(r"Truncation gain $\mathrm{M1} - \mathrm{Full}$ (pp)", labelpad=3)
    ax_b.set_xlim(-0.1, 6.45)
    set_panel_title(ax_b, "b", "Intrinsic vs. approximate gain")
    ax_b.legend(frameon=False, loc="lower right", fontsize=6.1, handlelength=1.15, labelspacing=0.22)

    fig.subplots_adjust(left=0.09, right=0.985, top=0.87, bottom=0.18)
    fig.savefig(OUT_DIR / "figS6_exact_bayes_d3.pdf")
    fig.savefig(OUT_DIR / "figS6_exact_bayes_d3.png", dpi=300)
    plt.close(fig)


if __name__ == "__main__":
    only = set(sys.argv[1:])
    if not only or "1" in only:
        build_figure_1()
    if not only or "2" in only:
        build_figure_2_general()
    if not only or "3" in only:
        build_figure_3_memory_hierarchy()
    if not only or "4" in only:
        build_figure_4_scaling_phase()
    if not only or "5" in only:
        build_figure_5_hardware_new()
    if not only or "s1" in only:
        build_figure_3()
    if not only or "s2" in only:
        build_figure_4()
    if not only or "s3" in only:
        build_figure_s3_all4_layouts()
    if not only or "s5" in only:
        build_figure_s5_validation()
    if not only or "s6" in only:
        build_figure_s6_exact_bayes()
    print("Successfully generated requested figures in:", OUT_DIR)
