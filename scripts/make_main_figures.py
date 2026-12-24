#!/usr/bin/env python3
"""Replot the six main-text figures using ``results/*.json``, ``results/truncation_risks.csv``
and ``renewal_qec.exact``.
Default panels include the matched Markov, spatial sharing and IBM comparisons.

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
import json
from pathlib import Path

import matplotlib as mpl

mpl.use("Agg")
import matplotlib.patches as mpatches
import matplotlib.pyplot as plt
import numpy as np

if __package__:
    from . import plot_calibration_limits, plot_calibration_hardware, plot_theorem3
else:
    import plot_calibration_limits, plot_calibration_hardware, plot_theorem3

figure3_distances = plot_theorem3.figure3_distances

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

def _save(fig: plt.Figure, out_dir: Path, stem: str) -> None:
    if out_dir.resolve().is_relative_to((ROOT / "figures").resolve()):
        raise ValueError("Choose a replot directory outside the archived figures/ folder")
    out_dir.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_dir / f"{stem}.pdf", metadata={"CreationDate": None})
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
    # Draw each of the 36 categorical cells as a vector path in the PDF.
    ax_c.pcolormesh(np.arange(len(p_grid)+1)-.5, np.arange(len(v_grid)+1)-.5,
                    mat_cat, shading="flat", cmap=cmap_c, vmin=-.5, vmax=4.5,
                    rasterized=False, antialiased=False)
    ax_c.set(xlim=(-.5, len(p_grid)-.5), ylim=(-.5, len(v_grid)-.5))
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


BUILDERS = {
    "1": plot_calibration_limits.build_fig1_witness,
    "2": plot_calibration_limits.build_fig2_general_theory,
    "3": plot_theorem3.build_fig3_memory_hierarchy,
    "4": build_fig4_scaling_phase,
    "5": plot_calibration_hardware.build_fig5_decision_calibration,
    "6": plot_calibration_hardware.build_fig6_experimental_hardware,
}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--results-dir", type=Path, default=DEFAULT_RESULTS_DIR)
    parser.add_argument("--out-dir", type=Path, default=DEFAULT_OUT_DIR)
    parser.add_argument("--figures", nargs="+", choices=sorted(BUILDERS), default=sorted(BUILDERS))
    args = parser.parse_args()
    for fid in args.figures:
        BUILDERS[fid](args.results_dir, args.out_dir)
        print(f"Generated main Figure {fid} -> {args.out_dir}")


if __name__ == "__main__":
    main()
