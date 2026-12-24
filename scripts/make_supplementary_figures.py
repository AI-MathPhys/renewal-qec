#!/usr/bin/env python3
"""Regenerate S1–S15 from tracked results, using printed numbers.

Use --latex-names to write the source filenames expected by main.tex.
The artwork in figures/ is read-only to this command.
"""
from __future__ import annotations

import argparse
from collections import Counter
from functools import partial
from tempfile import TemporaryDirectory
import shutil
import json
from pathlib import Path

import matplotlib as mpl

mpl.use("Agg")
import matplotlib.patches as mpatches
import matplotlib.pyplot as plt
import numpy as np
from scipy.special import expit
from scipy.stats import spearmanr

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_RESULTS_DIR = ROOT / "results"
DEFAULT_OUT_DIR = ROOT / "figures_reproduced"

mpl.rcParams.update({
    "font.family": "sans-serif",
    "font.sans-serif": ["DejaVu Sans", "Arial", "Helvetica"],
    "mathtext.fontset": "dejavusans",
    "font.size": 8.2,
    "axes.titlesize": 8.8,
    "axes.titleweight": "bold",
    "axes.labelsize": 8.4,
    "xtick.labelsize": 7.8,
    "ytick.labelsize": 7.8,
    "legend.fontsize": 7.4,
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


def set_panel_title(ax: plt.Axes, letter: str, title: str, pad: float = 6.0, size: float = 8.6) -> None:
    ax.set_title(f"{letter}   {title}", loc="left", pad=pad, fontsize=size, fontweight="bold", color="#111111")


def _save(fig: plt.Figure, out_dir: Path, stem: str) -> None:
    if out_dir.resolve().is_relative_to((ROOT / "figures").resolve()):
        raise ValueError("Choose a replot directory outside the archived figures/ folder")
    out_dir.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_dir / f"{stem}.pdf")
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
    header_h: float = 0.052,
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
    bg.add_patch(
        mpatches.Rectangle(
            (0.006, 1.0 - hh), 0.988, hh * 0.45,
            facecolor=CARD["header_bg"], edgecolor="none", zorder=2,
        )
    )
    bg.text(
        0.032, 1.0 - 0.52 * hh, letter,
        ha="left", va="center", fontsize=10.8, fontweight="bold", color=CARD["title"], zorder=3,
    )
    bg.text(
        0.090, 1.0 - 0.52 * hh, title,
        ha="left", va="center", fontsize=9.8, fontweight="bold", color=CARD["title"], zorder=3,
    )


def _style_card_axes(ax: plt.Axes) -> None:
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    ax.spines["left"].set_color(CARD["title"])
    ax.spines["bottom"].set_color(CARD["title"])
    ax.spines["left"].set_linewidth(0.85)
    ax.spines["bottom"].set_linewidth(0.85)
    ax.tick_params(colors=CARD["subtitle"], labelsize=7.7, length=3.0)
    ax.xaxis.label.set_color(CARD["title"])
    ax.yaxis.label.set_color(CARD["title"])


def build_figS1(results_dir: Path, out_dir: Path) -> None:
    """Supplementary Fig. S1: Exact two-round switching boundary & odd-d weight-w thresholds."""
    import renewal_qec as rq

    gen = json.loads((results_dir / "general_theory_and_calibration.json").read_text())
    part_a = gen["part_a_refractory_dw"]

    fig, axes = plt.subplots(1, 3, figsize=(9.5, 2.95), gridspec_kw={"wspace": 0.45})

    # Panel a: Exact two-round switching boundary u_*(p; 3, 1)
    ax_a = axes[0]
    despine(ax_a)
    ps = np.linspace(0.001, 0.499, 250)
    us = np.array([rq.general_d_weight_w_threshold(float(p), 3, 1) for p in ps])
    ax_a.fill_between(ps, 0.0, us, color="#FADBD8", alpha=0.55, label="Flips to $X_L$")
    ax_a.fill_between(ps, us, .5, color="#D4E6F1", alpha=0.55, label="Stays $I$")
    ax_a.plot(ps, us, "-", color=PALETTE["navy"], lw=1.6, label=r"$u_*(p; 3, 1)$")
    ax_a.plot(ps, ps, ":", color="#555555", lw=1.0, label="i.i.d. ($u=p$)")
    ax_a.scatter([1 / 3, 1 / 3], [0.25, 1 / 3], color=[PALETTE["red"], PALETTE["teal"]], s=26, zorder=5)
    ax_a.set_xlabel("Stationary fault rate $p$")
    ax_a.set_ylabel("Immediate return $u = r_1$")
    ax_a.set_xlim(0.0, 0.5)
    ax_a.set_ylim(0.0, 0.5)
    ax_a.legend(frameon=False, loc="upper left", fontsize=7)
    set_panel_title(ax_a, "a", "Two-round switching ($d{=}3$)")

    # Panels b & c: Normalized critical recurrence u_*/p for w=1 and w=(d-1)/2
    ds = [3, 5, 7, 9, 11, 15]
    for ax, letter, mode, title in [
        (axes[1], "b", "w1", "Single-site ($w{=}1$)"),
        (axes[2], "c", "half", "Half-distance ($w{=}(d{-}1)/2$)"),
    ]:
        despine(ax)
        for pv, lbl, col, mk in [
            (0.01, r"$p=10^{-2}$", PALETTE["blue"], "o"),
            (0.001, r"$p=10^{-3}$", PALETTE["teal"], "s"),
        ]:
            vals = []
            for d in ds:
                w = "1" if mode == "w1" else str((d - 1) // 2)
                row = next(r for r in part_a[str(d)][w] if abs(r["p"] - pv) < 1e-9)
                vals.append(row["ratio_to_p"])
            plot = ax.semilogy if mode == "w1" else ax.plot
            plot(ds, vals, f"-{mk}", color=col, lw=1.4, ms=3.8, label=lbl)
            if mode == "half" and pv == .01:
                ax.annotate(f"{vals[-1]:.3f}", (ds[-1], vals[-1]), xytext=(-24, 6),
                            textcoords="offset points", fontsize=7, color=col)
        if mode == "half":
            ax.set_ylim(0, 1.04)
        ax.axhline(1.0, color="#666666", ls=":", lw=0.8)
        ax.set_xticks(ds)
        ax.set_xlabel("Odd distance $d$")
        ax.set_ylabel(r"$u_*(p; d, w) / p$")
        ax.legend(frameon=False, loc="lower left" if mode == "w1" else "upper left", fontsize=7)
        set_panel_title(ax, letter, title)

    _save(fig, out_dir, "figS1_recurrence_switching")


def build_figS2(results_dir: Path, out_dir: Path) -> None:
    """Supplementary Fig. S2: 199-sector CSS verification, v_* distribution, agreement, subleading classes, and families."""
    aud = json.loads((results_dir / "validation_css_burst_bootstrap.json").read_text())["part1_css_audit"]
    ml = json.loads((results_dir / "multilogical_css_qldpc.json").read_text())
    gen = json.loads((results_dir / "general_theory_and_calibration.json").read_text())

    fig = plt.figure(figsize=(9.2, 9.6), facecolor="white")
    _draw_card(fig, 0.012, 0.678, 0.480, 0.310, "a", "Breadth of CSS verification", header_h=0.036)
    _draw_card(fig, 0.508, 0.678, 0.480, 0.310, "b", "Distribution of reversal thresholds", header_h=0.036)
    _draw_card(fig, 0.012, 0.348, 0.480, 0.316, "c", "Finite-rate threshold agreement", header_h=0.036)
    _draw_card(fig, 0.508, 0.348, 0.480, 0.316, "d", "Other logical classes are subleading", header_h=0.036)
    _draw_card(fig, 0.012, 0.012, 0.976, 0.322, "e", "Reversal thresholds across quantum code families", header_h=0.036)

    # Panel a: (n, k, d_X) sector coverage across all 199 sectors
    ax_a = fig.add_axes([0.082, 0.742, 0.392, 0.168], zorder=2)
    _style_card_axes(ax_a)
    ax_a.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.75)
    pts: list[tuple[int, int, int]] = []
    for c in aud["standard_codes"]:
        pts.append((int(c["n"]), int(c["k"]), int(c["d_x"])))
    for n, dx in zip(aud["random_n_samples"], aud["random_dx_samples"]):
        pts.append((int(n), 1, int(dx)))
    for c in ml["standard_codes"] + ml["random_codes"]:
        pts.append((int(c["n"]), int(c["k"]), int(c["d_x"])))
    counts = Counter(pts)
    d_cols = {3: CARD["blue"], 5: CARD["teal"], 7: CARD["amber"]}
    for dx in (3, 5, 7):
        sub = [(n, k, cnt) for (n, k, d), cnt in counts.items() if d == dx]
        if sub:
            ax_a.scatter([n for n, _, _ in sub], [k for _, k, _ in sub],
                         s=[14.0 + 4.5 * cnt for _, _, cnt in sub], color=d_cols[dx],
                         alpha=0.85, edgecolors="white", lw=0.5, label=f"$d_X = {dx}$")
    ax_a.set_yscale("log")
    ax_a.set_yticks([1, 2, 4, 8, 16, 21])
    ax_a.set_yticklabels(["1", "2", "4", "8", "16", "21"], fontsize=7.5)
    ax_a.set_title("199 sectors \u00b7 72 multi-logical", fontsize=8.2, fontweight="bold", color=CARD["blue"], pad=5)
    ax_a.set_xlabel("Physical qubits $n$", fontsize=8.0)
    ax_a.set_ylabel("Logical qubits $k$", fontsize=8.0)
    ax_a.legend(loc="upper center", bbox_to_anchor=(0.48, -0.26), ncol=3, frameon=False, fontsize=7.4)

    # Panel b: Distribution of limiting v_* across all 199 sectors
    ax_b = fig.add_axes([0.580, 0.742, 0.390, 0.175], zorder=2)
    _style_card_axes(ax_b)
    ax_b.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.75)
    v_single = [round(c["v_star"], 4) for c in aud["standard_codes"]] + [round(v, 4) for v in aud["random_v_star_samples"]]
    v_multi = [round(c["v_star"], 4) for c in ml["standard_codes"] + ml["random_codes"]]
    cats = sorted(set(v_single) | set(v_multi))
    lbl_map = {0.2: "1/5", 0.25: "1/4", 0.3333: "1/3", 0.4: "2/5", 0.5: "1/2", 0.6667: "2/3"}
    xb = np.arange(len(cats))
    cs = [v_single.count(v) for v in cats]
    cm = [v_multi.count(v) for v in cats]
    ax_b.bar(xb, cs, width=0.58, color=CARD["blue"], label=f"Single-logical ({len(v_single)})")
    ax_b.bar(xb, cm, width=0.58, bottom=cs, color=CARD["teal"], label=f"Multi-logical ({len(v_multi)})")
    for xi, s_v, m_v in zip(xb, cs, cm):
        ax_b.text(xi, s_v + m_v + 4, str(s_v + m_v), ha="center", va="bottom", fontsize=7.9, fontweight="bold", color=CARD["title"])
    ax_b.set_xticks(xb)
    ax_b.set_xticklabels([lbl_map.get(v, f"{v:.2f}") for v in cats], fontsize=7.7)
    ax_b.set_xlabel(r"Representative limiting threshold $v_*$", fontsize=8.0)
    ax_b.set_ylabel("Code sectors", fontsize=8.0)
    ax_b.set_ylim(0, 180)
    ax_b.legend(loc="upper center", bbox_to_anchor=(0.48, -0.26), ncol=2, frameon=False, fontsize=7.4)

    # Panel c: Finite-rate threshold agreement max |v_burst - v_*|
    ax_c = fig.add_axes([0.092, 0.422, 0.380, 0.165], zorder=2)
    _style_card_axes(ax_c)
    ax_c.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.75)
    s_ml = ml["summary"]
    xc = np.array([0.0, 1.0, 2.0])
    y_sing = [aud["max_abs_err_K2_p1e3"], aud["max_abs_err_K2_p1e4"], aud["max_abs_err_K3_p1e4"]]
    y_mult = [s_ml["random_max_abs_diff_K2_p1e3"], s_ml["overall_exact_max_abs_diff_p1e4"],
              max(s_ml["standard_max_abs_diff_K3_p1e4"], s_ml["random_max_abs_diff_K3_p1e4"])]
    ax_c.semilogy(xc - 0.12, y_sing, "o", color=CARD["blue"], ms=5.5, label="Single-logical")
    ax_c.semilogy(xc + 0.12, y_mult, "s", color=CARD["teal"], ms=5.2, label="Multi-logical")
    ax_c.set_xticks(xc)
    ax_c.set_xticklabels(["$K=2$\n$p=10^{-3}$", "$K=2$\n$p=10^{-4}$", "$K=3$\n$p=10^{-4}$"], fontsize=7.6)
    ax_c.set_ylabel(r"Max. $|v_{\mathrm{burst}} - v_*|$", fontsize=8.0)
    ax_c.set_xlim(-0.5, 2.5)
    ax_c.set_ylim(2e-5, 1.4e-3)
    ax_c.legend(loc="upper center", bbox_to_anchor=(0.48, -0.28), ncol=2, frameon=False, fontsize=7.4)

    # Panel d: Subleading non-competing logical classes W_other / W_0 (63 exact multi-logical codes)
    ax_d = fig.add_axes([0.588, 0.422, 0.382, 0.165], zorder=2)
    _style_card_axes(ax_d)
    ax_d.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.75)
    ratios_all = []
    for c in ml["standard_codes"]:
        if c.get("exact_all_interior"):
            ratios_all.append((c["exact_all_interior"]["max_other_class_ratio_K2_p1e4"], True))
    for c in ml["random_codes"]:
        if c.get("exact_all_interior"):
            ratios_all.append((c["exact_all_interior"]["max_other_class_ratio_K2_p1e4"], False))
    ratios_all.sort(key=lambda t: t[0])
    for idx_r, (val_r, is_can) in enumerate(ratios_all, start=1):
        if is_can:
            ax_d.semilogy([idx_r], [max(val_r, 1e-18)], "D", color=CARD["amber"], ms=4.5, zorder=4)
        else:
            ax_d.semilogy([idx_r], [max(val_r, 1e-18)], "o", color=CARD["teal"], ms=2.8, zorder=3)
    ax_d.set_xlabel("Multi-logical code rank (sorted)", fontsize=8.0)
    ax_d.set_ylabel(r"Max. $W_{\mathrm{other}} / W_0$", fontsize=8.0)
    ax_d.set_ylim(1e-18, 1e-2)
    leg_d = [
        mpl.lines.Line2D([], [], color=CARD["teal"], ls="none", marker="o", ms=3.8, label="Random (60)"),
        mpl.lines.Line2D([], [], color=CARD["amber"], ls="none", marker="D", ms=4.2, label="Canonical (3)"),
    ]
    ax_d.legend(handles=leg_d, loc="upper center", bbox_to_anchor=(0.48, -0.28), ncol=2, frameon=False, fontsize=7.4)

    # Panel e: Reversal thresholds across representative quantum code families
    ax_e = fig.add_axes([0.230, 0.088, 0.540, 0.185], zorder=2)
    _style_card_axes(ax_e)
    ax_e.spines["left"].set_visible(False)
    ax_e.grid(axis="x", linestyle=":", color=CARD["grid"], lw=0.75)
    css_single = {c["name"]: c for c in gen["part_c_css_stabilizer_codes"]}
    css_multi = {c["name"]: c for c in ml["standard_codes"]}
    fams_e = [
        ("Rep. [[3,1,3]]", [(css_single["Repetition [[3,1,3]]"]["v_limit"], True)], CARD["blue"]),
        ("Steane [[7,1,3]]", [(css_single["Steane [[7,1,3]]"]["v_limit"], True)], CARD["blue"]),
        ("Surface [[9,1,3]]", [(0.20, True), (0.25, False), (0.40, True)], CARD["blue"]),
        ("Toric [[18,2,3]]", [(css_multi["Toric [[18,2,3]]"]["v_star"], True)], CARD["teal"]),
        ("GB [[14,6,3]]", [(css_multi["GB [[14,6,3]]"]["v_star"], True)], CARD["teal"]),
        ("Hamming [[15,7,3]]", [(css_multi["Quantum Hamming [[15,7,3]]"]["v_star"], True)], CARD["teal"]),
        ("HGP [[58,16,3]]", [(css_multi["HGP [[58,16,3]]"]["v_star"], False)], CARD["teal"]),
        ("Hamming [[31,21,3]]", [(css_multi["Quantum Hamming [[31,21,3]]"]["v_star"], False)], CARD["teal"]),
        ("GB [[42,6,5]]", [(css_multi["GB [[42,6,5]]"]["v_star"], False)], CARD["teal"]),
    ]
    ye = np.arange(len(fams_e))[::-1]
    for y_i, (_, pts_e, col) in zip(ye, fams_e):
        for v_pt, filled in pts_e:
            ax_e.scatter([v_pt], [y_i], s=32, facecolor=col if filled else "white", edgecolor=col, lw=1.2, zorder=3)
    ax_e.set_yticks(ye)
    ax_e.set_yticklabels([nm for nm, _, _ in fams_e], fontsize=7.8)
    ax_e.tick_params(axis="y", length=0)
    ax_e.set_xticks([0.2, 1.0 / 3.0, 0.5])
    ax_e.set_xticklabels(["1/5", "1/3", "1/2"], fontsize=7.8)
    ax_e.set_xlim(0.16, 0.55)
    ax_e.set_xlabel(r"$v_* = N_0 / (N_0 + N_{\ell(\bar{L})})$", fontsize=8.1)

    _save(fig, out_dir, "figS2_css_verification")


def build_figS5(results_dir: Path, out_dir: Path, *,
                stem: str = "figS5_calibration_reliability") -> None:
    """Supplementary Fig. S6 (figS5_calibration_reliability.pdf): 600-trial MLE boundary audit, shared checks, and sample scales."""
    p4 = json.loads((results_dir / "validation_css_burst_bootstrap.json").read_text())["part4_mle_boundary_audit"]
    gen = json.loads((results_dir / "general_theory_and_calibration.json").read_text())["part_d_calibration_complexity"]
    emp = p4["empirical_600trials"]
    sens = p4["interior_r1_crlb_sensitivity"]

    fig = plt.figure(figsize=(9.2, 9.4), facecolor="white")
    _draw_card(fig, 0.012, 0.678, 0.480, 0.310, "a", "Constraints and decision error", header_h=0.036)
    _draw_card(fig, 0.508, 0.678, 0.480, 0.310, "b", "Likelihood estimates at the boundary", header_h=0.036)
    _draw_card(fig, 0.012, 0.348, 0.480, 0.316, "c", "Empirical Wald interval coverage", header_h=0.036)
    _draw_card(fig, 0.508, 0.348, 0.480, 0.316, "d", "Efficiency away from the boundary", header_h=0.036)
    _draw_card(fig, 0.012, 0.012, 0.480, 0.322, "e", "Recover memory from shared checks", header_h=0.036)
    _draw_card(fig, 0.508, 0.012, 0.480, 0.322, "f", "Local calibration sample scales", header_h=0.036)

    # Panel a: Constrained vs unconstrained sign-decision error with CP 95% CIs
    ax_a = fig.add_axes([0.088, 0.742, 0.386, 0.172], zorder=2)
    _style_card_axes(ax_a)
    ax_a.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.75)
    for lname, lbl, col in [("law_a", "A", CARD["blue"]), ("law_b", "B", CARD["amber"])]:
        rows = emp[lname]
        ns = np.array([r["N"] for r in rows], dtype=float)
        yc = np.array([100 * r["err_con"] for r in rows])
        yu = np.array([100 * r["err_unc"] for r in rows])
        ec_lo = yc - np.array([100 * r["err_con_cp95"][0] for r in rows])
        ec_hi = np.array([100 * r["err_con_cp95"][1] for r in rows]) - yc
        ax_a.errorbar(ns, yc, yerr=[ec_lo, ec_hi], fmt="-o" if lname == "law_a" else "-s", color=col, lw=1.35, ms=3.5, capsize=1.6, label=f"{lbl} con.")
        ax_a.plot(ns, yu, "--o" if lname == "law_a" else "--s", color=col, lw=1.1, ms=3.0, alpha=0.75, label=f"{lbl} unc.")
    ax_a.set_xscale("log")
    ax_a.axhline(5.0, color=CARD["blue"], ls=":", lw=0.85)
    ax_a.set_xlabel("Calibration shots", fontsize=7.9)
    ax_a.set_ylabel("Decision error (%)", fontsize=7.9)
    ax_a.legend(loc="upper center", bbox_to_anchor=(0.48, -0.26), ncol=4, frameon=False, fontsize=6.7, columnspacing=0.6)

    # Panel b: Boundary r1 = 0 hit fraction
    ax_b = fig.add_axes([0.584, 0.742, 0.386, 0.172], zorder=2)
    _style_card_axes(ax_b)
    ax_b.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.75)
    for lname, col, mk in [("law_a", CARD["blue"], "o"), ("law_b", CARD["amber"], "s")]:
        rows = emp[lname]
        ax_b.semilogx([r["N"] for r in rows], [100 * r["frac_r1_at_boundary"] for r in rows], f"-{mk}", color=col, lw=1.35, ms=3.6)
    ax_b.axhline(50.0, color=CARD["blue"], ls=":", lw=0.85)
    ax_b.set_xlabel("Calibration shots", fontsize=7.9)
    ax_b.set_ylabel(r"Fits with $\hat r_1 = 0$ (%)", fontsize=7.9)
    ax_b.set_ylim(40, 60)

    # Panel c: Empirical 95% Wald coverage
    ax_c = fig.add_axes([0.088, 0.412, 0.386, 0.172], zorder=2)
    _style_card_axes(ax_c)
    ax_c.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.75)
    for lname, col, mk in [("law_a", CARD["blue"], "o"), ("law_b", CARD["amber"], "s")]:
        rows = emp[lname]
        ns = [r["N"] for r in rows]
        ax_c.semilogx(ns, [100 * r["wald95_cov_con"] for r in rows], f"-{mk}", color=col, lw=1.35, ms=3.5)
        ax_c.semilogx(ns, [100 * r["wald95_cov_unc"] for r in rows], f"--{mk}", color=col, lw=1.1, ms=3.0)
    ax_c.axhline(95.0, color=CARD["blue"], ls=":", lw=0.85)
    ax_c.set_xlabel("Calibration shots", fontsize=7.9)
    ax_c.set_ylabel("95% Wald coverage (%)", fontsize=7.9)
    ax_c.set_ylim(82, 100)

    # Panel d: Efficiency away from r1=0 boundary
    ax_d = fig.add_axes([0.584, 0.412, 0.386, 0.172], zorder=2)
    _style_card_axes(ax_d)
    ax_d.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.75)
    r1_vals = [0.0, 0.005, 0.020]
    r1_keys = ["r1_0.000", "r1_0.005", "r1_0.020"]
    va = [sens["law_a"][k]["n_5pct_crlb"] for k in r1_keys]
    vb = [sens["law_b"][k]["n_5pct_crlb"] for k in r1_keys]
    ax_d.plot(r1_vals, va, "-o", color=CARD["blue"], lw=1.45, ms=4.2, label="Law A")
    ax_d.plot(r1_vals, vb, "-s", color=CARD["amber"], lw=1.45, ms=4.2, label="Law B")
    ax_d.set_xticks(r1_vals)
    ax_d.set_xticklabels(["0", ".005", ".020"], fontsize=7.7)
    ax_d.set_xlabel("Immediate return probability $r_1$", fontsize=7.9)
    ax_d.set_ylabel("Shots for 5% sign error", fontsize=7.9)
    ax_d.set_ylim(80, 660)

    # Panel e: Recover memory from shared checks schematic (Propositions S7-S8)
    ax_e = fig.add_axes([0.024, 0.024, 0.456, 0.256], zorder=2)
    ax_e.set_xlim(0.0, 10.0)
    ax_e.set_ylim(0.0, 6.2)
    ax_e.axis("off")
    xs_q = [2.2, 5.0, 7.8]
    for xq, ql in zip(xs_q, ["$q_1$", "$q_2$", "$q_3$"]):
        ax_e.text(xq, 5.75, ql, ha="center", va="center", fontsize=8.0, color=CARD["subtitle"])
    ax_e.text(0.7, 4.45, "$t$", ha="center", va="center", fontsize=8.2, color=CARD["subtitle"])
    ax_e.text(0.7, 2.75, "$t+k$", ha="center", va="center", fontsize=8.2, color=CARD["subtitle"])
    ax_e.plot([2.2, 5.0], [5.15, 5.15], color=CARD["blue"], lw=1.2)
    ax_e.text(3.6, 5.38, "$D_{12,t}$", ha="center", va="bottom", fontsize=7.8, color=CARD["blue"])
    ax_e.plot([5.0, 7.8], [2.05, 2.05], color=CARD["teal"], lw=1.2)
    ax_e.text(6.4, 1.85, "$D_{23,t+k}$", ha="center", va="top", fontsize=7.8, color=CARD["teal"])
    ax_e.plot([5.0, 5.0], [3.15, 4.05], color=CARD["teal"], ls="--", lw=1.2)
    ax_e.text(5.35, 3.60, "Shared qubit", ha="left", va="center", fontsize=7.7, color=CARD["teal"])
    for y_r, cols_r in [(4.45, [CARD["blue"], CARD["teal"], "#B7C8D6"]), (2.75, ["#B7C8D6", CARD["teal"], CARD["blue"]])]:
        for j, (xq, c_q) in enumerate(zip(xs_q, cols_r), start=1):
            ax_e.scatter([xq], [y_r], s=260, facecolor="white", edgecolor=c_q, lw=1.3, zorder=3)
            ax_e.text(xq, y_r, f"$S_{j}$", ha="center", va="center", fontsize=7.8, color=c_q, zorder=4)
    ax_e.text(5.0, 1.05, r"$C_k / M = \mathbb{E}[S_{2,t} S_{2,t+k}]$", ha="center", va="center", fontsize=8.2, color=CARD["title"])
    ax_e.text(5.0, 0.35, r"Noisy readout: $C_k / C_0$ cancels attenuation (Prop. S7--S8)",
              ha="center", va="center", fontsize=7.4, color=CARD["subtitle"])

    # Panel f: Local calibration sample scales (Full likelihood vs 5 moments)
    ax_f = fig.add_axes([0.584, 0.118, 0.380, 0.140], zorder=2)
    _style_card_axes(ax_f)
    ax_f.spines["left"].set_visible(False)
    ax_f.grid(axis="x", linestyle=":", color=CARD["grid"], lw=0.75)
    la, lb = gen["laws"]["law_a"], gen["laws"]["law_b"]
    for yi, (lbl, l_d, col) in enumerate([("Law B", lb, CARD["amber"]), ("Law A", la, CARD["blue"])]):
        n_mle = l_d["full_mle_5param_n_5pct_crlb"]
        n_mom = l_d["moment_5_n_5pct_clt"]
        ax_f.plot([n_mle, n_mom], [yi, yi], "-", color=col, lw=1.8, zorder=2)
        ax_f.scatter([n_mle], [yi], s=36, color=col, zorder=3)
        ax_f.scatter([n_mom], [yi], s=36, facecolor="white", edgecolor=col, lw=1.3, marker="s", zorder=3)
        ax_f.text(np.sqrt(n_mle * n_mom), yi + 0.18, f"~{int(round(n_mom / n_mle)):,}\u00d7",
                  ha="center", va="bottom", fontsize=8.0, fontweight="bold", color=col)
    ax_f.set_xscale("log")
    ax_f.set_yticks([0, 1])
    ax_f.set_yticklabels(["Law B", "Law A"], fontsize=7.9)
    ax_f.tick_params(axis="y", length=0)
    ax_f.set_ylim(-0.5, 1.7)
    ax_f.set_xlim(1e2, 2e6)
    ax_f.set_xlabel("Local 5% sign-error scale (shots)", fontsize=7.9)

    _save(fig, out_dir, stem)


def build_figS6(results_dir: Path, out_dir: Path, *,
                stem: str = "figS6_threshold_robustness") -> None:
    """Supplementary Fig. S8: Scaling collapses and sensitivity across code distances and fitting models."""
    fss_d = json.loads((results_dir / "threshold_fss_validation.json").read_text())
    fig = plt.figure(figsize=(8.6, 7.2), facecolor="white")
    cards = [
        (0.014, 0.512, 0.476, 0.472, "a", "Scaling collapse \u00b7 independent Z"),
        (0.510, 0.512, 0.476, 0.472, "b", "Scaling collapse \u00b7 coupled X"),
        (0.014, 0.016, 0.476, 0.474, "c", "Sensitivity to minimum code distance"),
        (0.510, 0.016, 0.476, 0.474, "d", "Sensitivity to fitting procedure"),
    ]
    for x0, y0, w, h, let, ttl in cards:
        _draw_card(fig, x0, y0, w, h, let, ttl, header_h=0.050)

    d_cols = {5: CARD["blue"], 7: CARD["teal"], 9: CARD["amber"], 11: CARD["purple"], 13: CARD["rust"], 15: "#1E4B73"}
    d_mks = {5: "o", 7: "s", 9: "^", 11: "D", 13: "v", 15: "P"}
    for reg_key, x0 in [("indep_z", 0.014), ("shared_x", 0.510)]:
        rv = fss_d["regimes"][reg_key]
        fm1 = rv["fss"]["markov_1"]["d5_15"]["logistic_quad"]
        ffu = rv["fss"]["full_renewal"]["d5_15"]["logistic_quad"]
        fig.text(
            x0 + 0.022, 0.908,
            f"$\\chi^2$/dof: M1 {fm1['chi2_per_dof']:.2f} \u00b7 Full {ffu['chi2_per_dof']:.2f}",
            fontsize=8.0, color=CARD["subtitle"],
        )
        ax = fig.add_axes([x0 + 0.072, 0.652, 0.382, 0.232], zorder=2)
        _style_card_axes(ax)
        ax.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.75)
        for arm, ls_fit, c_fit in [("full_renewal", "-", CARD["blue"]), ("markov_1", "--", CARD["rust"])]:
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
                ax.scatter(
                    xs, ys, s=16 if arm == "full_renewal" else 14, marker=d_mks[d],
                    facecolor=d_cols[d] if arm == "full_renewal" else "none",
                    edgecolors=d_cols[d], lw=0.85, zorder=3,
                )
            xg = np.linspace(min(xs_all), max(xs_all), 120)
            ax.plot(xg, 100.0 * expit(a0 + a1 * xg + a2 * xg * xg), ls=ls_fit, color=c_fit, lw=1.45, zorder=4)
        ax.axvline(0.0, color=CARD["slate"], ls=":", lw=0.9)
        ax.set_xlabel(r"Scaling variable $(p - p_c)d^{1/\nu}$", fontsize=8.1)
        ax.set_ylabel("Logical error (%)", fontsize=8.1)
        ax.set_ylim(0.0, 48.0)

        leg_d = [
            mpl.lines.Line2D([], [], color=d_cols[d], ls="none", marker=d_mks[d], ms=4.0, label=str(d))
            for d in [5, 7, 9, 11, 13, 15]
        ]
        ax.legend(handles=leg_d, loc="upper center", bbox_to_anchor=(0.48, -0.25),
                  ncol=6, frameon=False, fontsize=7.4, handletextpad=0.25, columnspacing=0.7)
        leg_arm = [
            mpl.lines.Line2D([], [], color=CARD["rust"], ls="--", lw=1.4, label="Markov-1 (open)"),
            mpl.lines.Line2D([], [], color=CARD["blue"], ls="-", lw=1.4, label="Full renewal (filled)"),
        ]
        fig.legend(handles=leg_arm, loc="upper center", bbox_to_anchor=(x0 + 0.25, 0.560),
                   ncol=2, frameon=False, fontsize=7.5, handlelength=1.4, columnspacing=1.0)

    # Panel c: Horizontal minimum-distance sensitivity
    ax_c = fig.add_axes([0.098, 0.125, 0.370, 0.285], zorder=2)
    _style_card_axes(ax_c)
    ax_c.grid(axis="x", linestyle=":", color=CARD["grid"], lw=0.75)
    ax_c.axvline(1.0, color=CARD["slate"], ls="--", lw=0.95)
    tags = ["d5_15", "d7_15", "d9_15"]
    yc = np.array([2.0, 1.0, 0.0])
    for off, reg, lbl, col, mk in [
        (+0.12, "indep_z", "Independent Z", CARD["blue"], "o"),
        (-0.12, "shared_x", "Coupled X", CARD["teal"], "s"),
    ]:
        rv = fss_d["paired_joint_bootstrap_audit"]["regimes"][reg]["fss_logistic_quad"]
        pts = [rv[t]["pt"] for t in tags]
        lo = [rv[t]["pt"] - rv[t]["ci95"][0] for t in tags]
        hi = [rv[t]["ci95"][1] - rv[t]["pt"] for t in tags]
        ax_c.errorbar(pts, yc + off, xerr=[lo, hi], fmt=mk, color=col, ms=4.5, lw=1.25, capsize=2.2, label=lbl)
    ax_c.set_yticks(yc)
    ax_c.set_yticklabels(["5\u201315", "7\u201315", "9\u201315"], fontsize=8.0)
    ax_c.set_ylabel("Distance range", fontsize=8.1)
    ax_c.set_xlabel("Full / Markov-1 crossover ratio", fontsize=8.1)
    ax_c.set_xlim(0.92, 2.32)
    ax_c.set_ylim(-0.45, 2.50)
    ax_c.legend(loc="upper center", bbox_to_anchor=(0.48, -0.22), ncol=2, frameon=False, fontsize=7.6)

    # Panel d: Horizontal fitting-procedure sensitivity
    ax_d = fig.add_axes([0.660, 0.125, 0.305, 0.285], zorder=2)
    _style_card_axes(ax_d)
    ax_d.grid(axis="x", linestyle=":", color=CARD["grid"], lw=0.75)
    ax_d.axvline(1.0, color=CARD["slate"], ls="--", lw=0.95)
    yd = np.array([3.0, 2.0, 1.0, 0.0])
    methods = ["Logistic quad.", "Polynomial quad.", r"$\Lambda = 1$", "7-param. correction"]
    for off, reg, col, mk in [
        (+0.13, "indep_z", CARD["blue"], "o"),
        (-0.13, "shared_x", CARD["teal"], "s"),
    ]:
        rv = fss_d["regimes"][reg]
        paired = fss_d["paired_joint_bootstrap_audit"]["regimes"][reg]
        f_lq = paired["fss_logistic_quad"]["d5_15"]
        f_pq_pt = rv["fss"]["full_renewal"]["d5_15"]["poly_quad"]["p_c"] / rv["fss"]["markov_1"]["d5_15"]["poly_quad"]["p_c"]
        f_ir_pt = rv["fss"]["full_renewal"]["d5_15"]["logistic_quad_irrel"]["p_c"] / rv["fss"]["markov_1"]["d5_15"]["logistic_quad_irrel"]["p_c"]
        l_un = paired["lambda_unweighted"]["d5_15"]
        ax_d.errorbar([f_lq["pt"]], [3.0 + off], xerr=[[f_lq["pt"] - f_lq["ci95"][0]], [f_lq["ci95"][1] - f_lq["pt"]]],
                      fmt=mk, color=col, ms=4.3, lw=1.2, capsize=2.0)
        ax_d.scatter([f_pq_pt], [2.0 + off], marker=mk, facecolors="none", edgecolors=col, s=24, lw=1.15)
        ax_d.errorbar([l_un["pt"]], [1.0 + off],
                      xerr=[[l_un["pt"] - l_un["ci95"][0]], [l_un["ci95"][1] - l_un["pt"]]],
                      fmt=mk, color=col, ms=4.3, lw=1.2, capsize=2.0)
        ax_d.scatter([f_ir_pt], [0.0 + off], marker=mk, facecolors="none", edgecolors=col, s=24, lw=1.15)
    ax_d.set_yticks(yd)
    ax_d.set_yticklabels(methods, fontsize=7.6)
    ax_d.set_xlabel("Full / Markov-1 crossover ratio", fontsize=8.1)
    ax_d.set_xlim(0.92, 2.55)
    ax_d.set_ylim(-0.45, 3.55)
    fig.text(0.750, 0.048, "Open symbols: point estimates only", ha="center", fontsize=7.4, color=CARD["subtitle"])
    fig.text(0.750, 0.028, "All fits: distances 5\u201315", ha="center", fontsize=7.4, color=CARD["subtitle"])

    _save(fig, out_dir, stem)


def build_figS7(results_dir: Path, out_dir: Path, *,
                stem: str = "figS7_geometry_and_suppression") -> None:
    """Supplementary Fig. S9: All 4 layout/basis combinations (a-d) and 36-cell Lambda heatmaps (e, f)."""
    sp = json.loads((results_dir / "scaling_phase_diagram.json").read_text())["sweep_d_all_4_layouts_p040"]
    ph = json.loads((results_dir / "threshold_fss_validation.json").read_text())["phase_diagram_bootstrap"]

    fig = plt.figure(figsize=(7.25, 5.15))
    gs = fig.add_gridspec(2, 4, hspace=0.50, wspace=0.52, height_ratios=[1.0, 1.15])
    ds = np.array(sp["distances"], dtype=int)

    for idx, (ck, letter, title) in enumerate([
        ("indep_z", "a", "Indep. Z"),
        ("indep_x", "b", "Indep. X"),
        ("shared_z", "c", "Coupled Z"),
        ("shared_x", "d", "Coupled X"),
    ]):
        ax = fig.add_subplot(gs[0, idx])
        despine(ax)
        c = sp["cells"][ck]
        pts = c["points"]
        for arm, lbl, col, ls, mk in [
            ("spatial_only", "Spatial only", PALETTE["slate"], "--", "^"),
            ("markov_1", "Markov-1", PALETTE["red"], "-", "s"),
            ("full_renewal", "Full renewal", PALETTE["blue"], "-", "o"),
        ]:
            ys = [pts[str(d)][arm]["rate_pct"] for d in ds]
            ses = [1.96 * pts[str(d)][arm]["se_pct"] for d in ds]
            ax.errorbar(ds, ys, yerr=ses, ls=ls, marker=mk, color=col, lw=1.3, ms=3.2, capsize=1.5, label=lbl)
        lm1 = c["lambda"]["markov_1"]["lambda"]
        lfu = c["lambda"]["full_renewal"]["lambda"]
        ax.set_ylim(0, ax.get_ylim()[1] * 1.21)
        ax.text(0.05, 0.98, f"$\\Lambda_{{M1}}={lm1:.2f}$\n$\\Lambda_{{\\mathrm{{full}}}}={lfu:.2f}$",
                transform=ax.transAxes, va="top", fontsize=6.0, color=PALETTE["navy"])
        ax.set_xticks(ds)
        ax.set_xlabel("$d$")
        if idx == 0:
            ax.set_ylabel("Logical error (%)")
        set_panel_title(ax, letter, title, size=8.2)

    fig.legend(*ax.get_legend_handles_labels(), loc="upper center", ncol=3,
               bbox_to_anchor=(.5, 1.005), frameon=False)
    fig.text(.5, .007, "* The pointwise 95% interval includes 1.", ha="center", fontsize=7)
    p_grid, v_grid = ph["p_grid"], ph["v_grid"]
    for idx, (key, ci_key, letter, title) in enumerate([
        ("lambda_m1", "lambda_m1_ci95", "e", r"Markov-1 $\Lambda_{\mathrm{M1}}$"),
        ("lambda_full", "lambda_full_ci95", "f", r"Full renewal $\Lambda_{\mathrm{full}}$"),
    ]):
        ax = fig.add_subplot(gs[1, 2 * idx : 2 * idx + 2])
        mat = np.zeros((len(v_grid), len(p_grid)))
        for vi, v in enumerate(v_grid):
            for pi, p in enumerate(p_grid):
                cell = ph["cells"][f"p{int(round(p*1000)):03d}_v{int(round(v*100)):02d}"]
                val = cell[key]
                lo, hi = cell[ci_key]
                mat[vi, pi] = np.log(val)
                star = "*" if (lo <= 1.0 <= hi) else ""
                ax.text(pi, vi, f"{val:.2f}{star}", ha="center", va="center", fontsize=6.4, color="white" if val > 1.5 else "#111111")
        ax.imshow(mat, origin="lower", aspect="auto", cmap="RdBu", vmin=-0.65, vmax=0.65)
        ax.set_xticks(np.arange(len(p_grid)))
        ax.set_xticklabels([f"{100*p:.1f}" for p in p_grid], fontsize=7.0)
        ax.set_yticks(np.arange(len(v_grid)))
        ax.set_yticklabels([f"{v:.2f}" for v in v_grid], fontsize=7.0)
        ax.set_xlabel("Stationary fault rate $p$ (%)")
        if idx == 0:
            ax.set_ylabel("Lag-2 return prob. $v$")
        set_panel_title(ax, letter, title)

    _save(fig, out_dir, stem)


def build_figS8(results_dir: Path, out_dir: Path, *,
                stem: str = "figS8_matched_memory_models") -> None:
    """Supplementary Fig. S10: Expanded 19-condition matched replay (48,640 circuits, Bonferroni-3 CIs)."""
    exp = json.loads((results_dir / "expanded_replay_summary.json").read_text())["conditions"]
    keys = list(exp.keys())

    fig = plt.figure(figsize=(7.25, 6.20))
    gs = fig.add_gridspec(2, 2, height_ratios=[0.75, 1.35], wspace=0.35, hspace=0.38)

    # Panel a: Nominal coupled X logical error with and without cross-round dependence
    ax_a = fig.add_subplot(gs[0, :])
    despine(ax_a)
    ds = [7, 11, 15]
    for arm, lbl, col, ls, mk in [
        ("renewal", "Renewal (memory on)", PALETTE["blue"], "-", "o"),
        ("hmm", "HMM (memory on)", PALETTE["teal"], "--", "s"),
        ("renewal_off", "Renewal (memory off)", PALETTE["orange"], "-", "^"),
        ("hmm_off", "HMM (memory off)", PALETTE["red"], "--", "v"),
    ]:
        ys = [exp[f"d{d:02d}_shared_x_matched"]["error_rate_pct"][arm] for d in ds]
        ax_a.plot(ds, ys, ls=ls, marker=mk, color=col, lw=1.5, ms=4.5, label=lbl)
    ax_a.set_xticks(ds)
    ax_a.set_ylim(0, 15)
    ax_a.set_xlabel("Code distance $d$ (nominal Coupled X)")
    ax_a.set_ylabel("Logical error rate (%)")
    ax_a.legend(frameon=False, loc="lower center", ncol=2, fontsize=7.0)
    set_panel_title(ax_a, "a", "Matched two-pass inference: memory on vs. off")

    profiles = {"matched": "Nominal", "regime": "Regime", "row_burst": "Burst"}
    labels = [
        f"{exp[k]['distance']} · {'Shared' if exp[k]['layout']=='shared' else 'Ind.'} "
        f"{exp[k]['basis']} · {profiles[exp[k]['profile']]}"
        for k in keys
    ]
    y = np.arange(len(keys))[::-1]

    # Panel b: Memory-off minus memory-on Bonferroni-3 CIs across all 19 conditions
    ax_b = fig.add_subplot(gs[1, 0])
    despine(ax_b)
    ax_b.axvline(0.0, color="#444444", ls="--", lw=0.85)
    for yi, k in zip(y, keys):
        if exp[k]["layout"] == "shared" and exp[k]["basis"] == "X":
            ax_b.axhspan(yi - 0.45, yi + 0.45, color="#EBF5FB", alpha=0.65, zorder=0)
        for off, ckey, col, mk in [
            (+0.16, "renewal_off_minus_renewal", PALETTE["blue"], "o"),
            (-0.16, "hmm_off_minus_hmm", PALETTE["teal"], "s"),
        ]:
            ci = exp[k]["contrasts"][ckey]["ci_bonf3"]
            m = ci["mean_pp"]
            ax_b.errorbar([m], [yi + off], xerr=[[m - ci["lo_pp"]], [ci["hi_pp"] - m]],
                          fmt=mk, color=col, ms=3.2, lw=1.0, capsize=1.5)
    ax_b.set_yticks(y)
    ax_b.set_yticklabels(labels, fontsize=6.2)
    ax_b.plot([], [], "o", color=PALETTE["blue"], ms=3.2, label="Renewal")
    ax_b.plot([], [], "s", color=PALETTE["teal"], ms=3.2, label="HMM")
    ax_b.legend(loc="upper right", fontsize=6.2, frameon=False)
    ax_b.set_xlabel("Memory-off $-$ memory-on (pp, Bonf.-3)")
    set_panel_title(ax_b, "b", "Temporal gain (19/19 positive)")

    # Panel c: Paired HMM minus Renewal Bonferroni-3 CIs across all 19 conditions
    ax_c = fig.add_subplot(gs[1, 1])
    despine(ax_c)
    ax_c.axvline(0.0, color="#444444", ls="--", lw=0.85)
    for yi, k in zip(y, keys):
        if exp[k]["layout"] == "shared" and exp[k]["basis"] == "X":
            ax_c.axhspan(yi - 0.45, yi + 0.45, color="#EBF5FB", alpha=0.65, zorder=0)
        ci = exp[k]["contrasts"]["hmm_minus_renewal"]["ci_bonf3"]
        m = ci["mean_pp"]
        ax_c.errorbar([m], [yi], xerr=[[m - ci["lo_pp"]], [ci["hi_pp"] - m]],
                      fmt="D", color=PALETTE["navy"], ms=3.5, lw=1.05, capsize=1.6)
    ax_c.set_yticks(y)
    ax_c.set_yticklabels(["" for _ in keys])
    ax_c.set_xlabel("HMM $-$ Renewal (pp, Bonf.-3)")
    set_panel_title(ax_c, "c", "Matched HMM vs. Renewal (19/19 span 0)")

    _save(fig, out_dir, stem)


def build_figS9(results_dir: Path, out_dir: Path) -> None:
    """Supplementary Fig. S11: Calibration reliability, sensitivity, misspecification rescue (V0-V3), and V3 recovery."""
    rob = json.loads((results_dir / "adaptive_robustness.json").read_text())
    rac = json.loads((results_dir / "robust_adaptive_calibration.json").read_text())["part_a_b_synthetic_robustness"]

    fig = plt.figure(figsize=(9.2, 5.75), facecolor="white")
    _draw_card(fig, 0.012, 0.515, 0.480, 0.470, "a", "Coverage and errors at stopping", header_h=0.052)
    _draw_card(fig, 0.508, 0.515, 0.480, 0.470, "b", "Decision-oriented calibration cost", header_h=0.052)
    _draw_card(fig, 0.012, 0.014, 0.480, 0.482, "c", "Spurious certification (% of runs)", header_h=0.052)
    _draw_card(fig, 0.508, 0.014, 0.480, 0.482, "d", "Reference-guarded recovery (V3)", header_h=0.052)

    # Panel a: Optional-stopping coverage & false certificates at 90%, 95%, 99%
    c8 = rob["check8_optional_stopping_coverage"]
    alphas = [("alpha_10", "90%"), ("alpha_05", "95%"), ("alpha_01", "99%")]
    pols = [
        ("decision_oriented", "Decision-oriented", CARD["teal"], "o", -0.22),
        ("info_gain", "Information gain", CARD["amber"], "^", 0.0),
        ("fixed_full", "Fixed full", CARD["blue"], "s", +0.22),
    ]
    ax_a1 = fig.add_axes([0.072, 0.665, 0.172, 0.195], zorder=2)
    ax_a2 = fig.add_axes([0.298, 0.665, 0.172, 0.195], zorder=2)
    for ax_sub, metric, ci_k, ttl, ylim, yticks in [
        (ax_a1, "coverage_rate", "coverage_ci95", "Coverage (%)", (98.2, 100.12), [98.5, 99.0, 99.5, 100.0]),
        (ax_a2, "cert_error_rate", "cert_error_ci95", "False certificates (%)", (-0.05, 0.82), [0.0, 0.2, 0.4, 0.6, 0.8]),
    ]:
        _style_card_axes(ax_sub)
        ax_sub.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.75)
        ax_sub.set_title(ttl, fontsize=8.1, fontweight="bold", color=CARD["title"], pad=5)
        for pkey, plbl, col, mk, off in pols:
            xs, ys, lo, hi = [], [], [], []
            for idx_a, (ak, _) in enumerate(alphas):
                rec = c8[f"{ak}__{pkey}"]
                v = 100.0 * rec[metric]
                c_lo, c_hi = 100.0 * rec[ci_k][0], 100.0 * rec[ci_k][1]
                xs.append(idx_a + off)
                ys.append(v)
                lo.append(max(0.0, v - c_lo))
                hi.append(max(0.0, c_hi - v))
            ax_sub.errorbar(xs, ys, yerr=[lo, hi], fmt=mk, color=col, ms=4.2, lw=1.1, capsize=2.0, label=plbl)
        ax_sub.set_xticks([0, 1, 2])
        ax_sub.set_xticklabels([lbl for _, lbl in alphas], fontsize=7.8)
        ax_sub.set_xlim(-0.55, 2.55)
        ax_sub.set_ylim(*ylim)
        ax_sub.set_yticks(yticks)
    fig.text(0.252, 0.598, "Nominal confidence (exact 95% intervals)", ha="center", fontsize=7.9, color=CARD["title"])
    handles_a, labels_a = ax_a1.get_legend_handles_labels()
    fig.legend(handles_a, labels_a, loc="upper center", bbox_to_anchor=(0.252, 0.568),
               ncol=3, frameon=False, fontsize=7.4, handletextpad=0.3, columnspacing=0.9)

    # Panel b: Cost sensitivity bars (+ rounds/shot, Batch size, Tolerance)
    ax_b = fig.add_axes([0.585, 0.620, 0.388, 0.215], zorder=2)
    _style_card_axes(ax_b)
    ax_b.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.75)
    c5 = rob["check5_cost_overhead"]
    c6 = rob["check6_batch_size"]
    c7 = rob["check7_tolerance_tradeoff"]
    bars_b = [
        ("0", c5["c0_0"]["lag3_v75"]["decision_oriented"], CARD["blue"], 0.0),
        ("1", c5["c0_1"]["lag3_v75"]["decision_oriented"], CARD["blue"], 1.0),
        ("5", c5["c0_5"]["lag3_v75"]["decision_oriented"], CARD["blue"], 2.0),
        ("16", c6["batch_16"]["decision_oriented"], CARD["blue"], 3.5),
        ("32", c6["batch_32"]["decision_oriented"], CARD["blue"], 4.5),
        ("64", c6["batch_64"]["decision_oriented"], CARD["blue"], 5.5),
        ("128", c6["batch_128"]["decision_oriented"], CARD["blue"], 6.5),
        ("5%", c7["tol_5pct"]["memoryless"]["decision_oriented"], CARD["teal"], 8.0),
        ("10%", c7["tol_10pct"]["memoryless"]["decision_oriented"], CARD["teal"], 9.0),
        ("20%", c7["tol_20pct"]["memoryless"]["decision_oriented"], CARD["teal"], 10.0),
    ]
    for lbl, st, col, xp in bars_b:
        val_c = st["median_cost"]
        abst = 100.0 * (1.0 - st["certified_rate"])
        ax_b.bar([xp], [val_c], width=0.68, color=col, alpha=0.92, zorder=3)
        ax_b.text(xp, val_c + 24, f"{int(round(val_c))}", ha="center", va="bottom", fontsize=7.6, color=CARD["title"])
        abst_s = f"{abst:g}" if abst > 0 else "0"
        ax_b.text(xp, -295, abst_s, ha="center", va="center", fontsize=7.6,
                  fontweight="bold" if abst > 0 else "normal",
                  color=CARD["amber"] if abst > 0 else CARD["subtitle"], clip_on=False)
    ax_b.axvline(2.75, color=CARD["grid"], lw=0.8)
    ax_b.axvline(7.25, color=CARD["grid"], lw=0.8)
    ax_b.set_xticks([b[3] for b in bars_b])
    ax_b.set_xticklabels([b[0] for b in bars_b], fontsize=7.7)
    ax_b.set_ylabel("Median cost (rounds)", fontsize=8.0)
    ax_b.set_xlim(-0.6, 10.6)
    ax_b.set_ylim(0, 930)
    ax_b.set_yticks([0, 400, 800])
    ax_b.text(-1.55, -295, "Abst. (%)", ha="center", va="center", fontsize=7.5, color=CARD["subtitle"], clip_on=False)
    for gx, ghead, gsub in [
        (1.0, "+ rounds/shot", "Lag 3"),
        (5.0, "Batch size", "Lag 3"),
        (9.0, "Tolerance", "Memoryless"),
    ]:
        ax_b.text(gx, 1180, ghead, ha="center", va="center", fontsize=8.0, fontweight="bold", color=CARD["title"], clip_on=False)
        ax_b.text(gx, 1040, gsub, ha="center", va="center", fontsize=7.6, color=CARD["subtitle"], clip_on=False)

    # Panel c: Spurious certification (% of runs) heatmap table across V0-V3
    row_specs = [
        ("Included", "Two-state HMM", "nonrenewal_regime_hmm"),
        ("", "Burst HMM", "persistent_burst_hmm"),
        ("", "50/50 mixture", "mixture_mem_lag3"),
        ("", "Noisy readout", "noisy_readout_005_010"),
        ("Withheld", "Cyclic HMM", "withheld_3state_cyclic_hmm"),
        ("", "65/35 mixture", "withheld_asym_mix_lag1_lag4"),
        ("", "Extreme readout", "withheld_extreme_noisy_readout"),
        ("Control", "Lag 3", "infamily_lag3_v75"),
    ]
    v_keys = [
        ("V0", "v0_renewal_unguarded"),
        ("V1", "v1_renewal_lowdim_guard"),
        ("V2", "v2_heterogeneous_lowdim_guard"),
        ("V3", "v3_heterogeneous_plus_ref_guard"),
    ]
    ax_c = fig.add_axes([0.022, 0.025, 0.460, 0.395], zorder=2)
    ax_c.set_xlim(0.0, 10.0)
    ax_c.set_ylim(0.0, 10.2)
    ax_c.axis("off")
    ax_c.text(0.05, 9.55, "Library", fontsize=7.8, fontweight="bold", color=CARD["subtitle"], va="center")
    ax_c.text(2.05, 9.55, "Generator", fontsize=7.8, fontweight="bold", color=CARD["subtitle"], va="center")
    x_vs = [5.55, 6.80, 8.05, 9.30]
    for xv, (vlbl, _) in zip(x_vs, v_keys):
        ax_c.text(xv, 9.55, vlbl, fontsize=8.0, fontweight="bold", color=CARD["title"], ha="center", va="center")
    ax_c.plot([0.05, 9.90], [9.10, 9.10], color=CARD["grid"], lw=0.75)

    y_rows = [8.55, 7.72, 6.89, 6.06, 5.05, 4.22, 3.39, 2.38]
    ax_c.plot([0.05, 9.90], [5.56, 5.56], color=CARD["grid"], lw=0.65)
    ax_c.plot([0.05, 9.90], [2.88, 2.88], color=CARD["grid"], lw=0.65)
    cmap_sp = mpl.colors.LinearSegmentedColormap.from_list("sp_amber", ["#F1F5F8", "#FAD9A1", "#E67E22", "#A93B08"])
    for yr, (grp, gen_lbl, rkey) in zip(y_rows, row_specs):
        if grp:
            ax_c.text(0.05, yr, grp, fontsize=7.7, fontweight="bold", color=CARD["title"], va="center")
        ax_c.text(2.05, yr, gen_lbl, fontsize=7.7, color=CARD["title"], va="center")
        for xv, (_, vk) in zip(x_vs, v_keys):
            val_sp = 100.0 * rac[rkey][vk]["spurious_cert_rate"]
            if val_sp <= 0.6:
                fc, tc = "#F1F5F8", CARD["title"]
            else:
                norm = np.clip(val_sp / 100.0, 0.08, 1.0)
                fc = cmap_sp(norm)
                tc = "white" if val_sp >= 60.0 else CARD["title"]
            txt = f"{val_sp:g}" if abs(val_sp - round(val_sp)) < 0.05 else f"{val_sp:.1f}"
            ax_c.add_patch(mpatches.Rectangle((xv - 0.59, yr - 0.36), 1.18, 0.72, facecolor=fc, edgecolor="white", lw=0.7))
            ax_c.text(xv, yr, txt, ha="center", va="center", fontsize=7.7, color=tc)
    ax_c.text(0.05, 1.25, "V0", fontsize=7.3, fontweight="bold", color=CARD["title"])
    ax_c.text(0.75, 1.25, "Renewal", fontsize=7.3, color=CARD["subtitle"])
    ax_c.text(5.10, 1.25, "V1", fontsize=7.3, fontweight="bold", color=CARD["title"])
    ax_c.text(5.80, 1.25, "Renewal + adequacy", fontsize=7.3, color=CARD["subtitle"])
    ax_c.text(0.05, 0.55, "V2", fontsize=7.3, fontweight="bold", color=CARD["title"])
    ax_c.text(0.75, 0.55, "Expanded + adequacy", fontsize=7.3, color=CARD["subtitle"])
    ax_c.text(5.10, 0.55, "V3", fontsize=7.3, fontweight="bold", color=CARD["title"])
    ax_c.text(5.80, 0.55, "V2 + reference guard", fontsize=7.3, color=CARD["subtitle"])

    # Panel d: Reference-guarded recovery (V3) aligned row-by-row with Panel c
    ax_d = fig.add_axes([0.520, 0.025, 0.456, 0.395], zorder=2)
    ax_d.set_xlim(0.0, 10.0)
    ax_d.set_ylim(0.0, 10.2)
    ax_d.axis("off")
    for xh, h1, h2 in [
        (1.50, "Fallback", "(% of runs)"),
        (4.80, "Mean gain", "vs ref. (pp)"),
        (8.25, "Mean excess", "vs Bayes (%)"),
    ]:
        ax_d.text(xh, 9.75, h1, ha="center", va="center", fontsize=7.8, fontweight="bold", color=CARD["title"])
        ax_d.text(xh, 9.25, h2, ha="center", va="center", fontsize=7.3, color=CARD["subtitle"])
    ax_d.plot([3.12, 3.12], [1.70, 9.90], color=CARD["grid"], lw=0.7)
    ax_d.plot([6.45, 6.45], [1.70, 9.90], color=CARD["grid"], lw=0.7)
    ax_d.plot([0.05, 9.90], [5.56, 5.56], color=CARD["grid"], lw=0.65)
    ax_d.plot([0.05, 9.90], [2.88, 2.88], color=CARD["grid"], lw=0.65)

    # Log scale helper for right-hand Mean excess column: log10(val) in [0, 3.2] -> x in [6.70, 8.55]
    def _logx(v: float) -> float:
        lv = np.clip(np.log10(max(v, 0.8)), 0.0, 3.2)
        return 6.72 + (lv / 3.2) * 1.85

    for gv in [1.0, 10.0, 100.0, 1000.0]:
        ls_g = "--" if gv == 10.0 else ":"
        col_g = CARD["title"] if gv == 10.0 else CARD["grid"]
        ax_d.plot([_logx(gv), _logx(gv)], [1.85, 8.95], ls=ls_g, color=col_g, lw=0.75, zorder=1)
    for gv, gl in [(1.0, "1"), (10.0, "10"), (100.0, "100"), (1000.0, "1k")]:
        ax_d.text(_logx(gv), 0.90, gl, ha="center", va="center", fontsize=7.3, color=CARD["subtitle"])

    v3k = "v3_heterogeneous_plus_ref_guard"
    for yr, (_, _, rkey) in zip(y_rows, row_specs):
        st = rac[rkey][v3k]
        fb = 100.0 * st["fallback_to_ref_rate"]
        gain = -st["mean_deterioration_vs_ref_pp"]
        exc = st["mean_rel_excess_pct"]
        # Column 1: Fallback bar (0..100%)
        ax_d.add_patch(mpatches.Rectangle((0.08, yr - 0.24), 1.80, 0.48, facecolor="#E8EFF5", edgecolor="none"))
        ax_d.add_patch(mpatches.Rectangle((0.08, yr - 0.24), 1.80 * (fb / 100.0), 0.48, facecolor=CARD["blue"], edgecolor="none"))
        ax_d.text(2.98, yr, f"{fb:g}" if abs(fb - round(fb)) < 0.05 else f"{fb:.1f}",
                  ha="right", va="center", fontsize=7.6, color=CARD["title"])
        # Column 2: Mean gain bar (max ~0.11 pp)
        ax_d.add_patch(mpatches.Rectangle((3.35, yr - 0.24), 1.75, 0.48, facecolor="#E8EFF5", edgecolor="none"))
        ax_d.add_patch(mpatches.Rectangle((3.35, yr - 0.24), 1.75 * np.clip(gain / 0.11, 0.0, 1.0), 0.48, facecolor=CARD["teal"], edgecolor="none"))
        ax_d.text(6.30, yr, f"{max(0.0, gain):.3f}", ha="right", va="center", fontsize=7.6, color=CARD["title"])
        # Column 3: Log-scale excess dot
        ax_d.plot([6.72, 8.58], [yr, yr], color=CARD["grid"], lw=0.65, zorder=1)
        dot_col = CARD["teal"] if exc <= 10.0 else CARD["amber"]
        ax_d.scatter([_logx(exc)], [yr], color=dot_col, s=22, zorder=3)
        ax_d.text(9.92, yr, f"{exc:,.1f}", ha="right", va="center", fontsize=7.6, color=CARD["title"])
    ax_d.text(0.10, 0.90, "Rows as in c", fontsize=7.4, color=CARD["subtitle"], va="center")
    ax_d.text(4.30, 0.90, "--- 10% tolerance", ha="center", fontsize=7.4, color=CARD["subtitle"], va="center")

    _save(fig, out_dir, "figS9_calibration_reliability_and_robustness")


def build_figS10(results_dir: Path, out_dir: Path) -> None:
    """Supplementary Fig. S12: Known/joint nuisance calibration, KL lower bounds, and risk-matrix certification."""
    rep = json.loads((results_dir / "adaptive_repetition.json").read_text())
    rmb = json.loads((results_dir / "risk_matrix_and_info_bounds.json").read_text())

    fig = plt.figure(figsize=(9.2, 5.8), facecolor="white")
    _draw_card(fig, 0.012, 0.515, 0.480, 0.470, "a", "Calibration cost and certification", header_h=0.052)
    _draw_card(fig, 0.508, 0.515, 0.480, 0.470, "b", "Calibration rounds and KL bounds", header_h=0.052)
    _draw_card(fig, 0.012, 0.014, 0.480, 0.482, "c", "Stopping and certification rates (%)", header_h=0.052)
    _draw_card(fig, 0.508, 0.014, 0.480, 0.482, "d", "Analytical risk bounds at $d = 11$", header_h=0.052)

    # Panel a: Known vs Joint nuisance table
    ax_a = fig.add_axes([0.020, 0.525, 0.464, 0.395], zorder=2)
    ax_a.set_xlim(0.0, 10.0)
    ax_a.set_ylim(0.0, 10.6)
    ax_a.axis("off")
    ax_a.text(4.75, 10.15, "Median rounds", ha="center", va="center", fontsize=8.0, fontweight="bold", color=CARD["title"])
    ax_a.text(8.55, 10.15, "Certified (%)", ha="center", va="center", fontsize=8.0, fontweight="bold", color=CARD["title"])
    ax_a.plot([2.55, 6.95], [9.68, 9.68], color=CARD["grid"], lw=0.75)
    ax_a.plot([7.30, 9.85], [9.68, 9.68], color=CARD["grid"], lw=0.75)
    ax_a.text(0.50, 9.15, "Rate", ha="center", va="center", fontsize=7.5, color=CARD["subtitle"])
    ax_a.text(1.85, 9.15, "Lag", ha="center", va="center", fontsize=7.5, color=CARD["subtitle"])
    x_m = [3.10, 4.20, 5.30, 6.40]
    for xm, ml in zip(x_m, ["DO", "IG", "Full", r"IG$_{\mathrm{stat}}$"]):
        ax_a.text(xm, 9.15, ml, ha="center", va="center", fontsize=7.5, color=CARD["subtitle"])
    x_c = [7.90, 9.20]
    for xc, cl in zip(x_c, ["DO", "Short"]):
        ax_a.text(xc, 9.15, cl, ha="center", va="center", fontsize=7.5, color=CARD["subtitle"])

    pr = rep["primary_multilag_p003"]
    jn = rep["joint_unknown_readout_nuisance"]
    rows_a = [
        ("None", pr["memoryless"]["policies"]),
        ("2", pr["lag2_v75"]["policies"]),
        ("3", pr["lag3_v75"]["policies"]),
        ("5", pr["lag5_v75"]["policies"]),
        ("None", jn["memoryless_p30_q5_8"]["policies"]),
        ("2", jn["lag2_v75_p30_q5_8"]["policies"]),
        ("3", jn["lag3_v75_p30_q5_8"]["policies"]),
        ("5", jn["lag5_v75_p30_q5_8"]["policies"]),
    ]
    y_ra = [8.35, 7.55, 6.75, 5.95, 4.80, 4.00, 3.20, 2.40]
    ax_a.plot([0.10, 9.85], [5.38, 5.38], color=CARD["grid"], lw=0.75)
    ax_a.text(0.55, 7.15, "Known", ha="center", va="center", fontsize=7.8, fontweight="bold", color=CARD["title"])
    ax_a.text(0.55, 3.60, "Joint", ha="center", va="center", fontsize=7.8, fontweight="bold", color=CARD["title"])
    cmap_nav = mpl.colors.LinearSegmentedColormap.from_list("s10_nav", ["#EFF4F8", "#9DB5CB", "#2D5275"])
    for yr, (lglbl, pols_r) in zip(y_ra, rows_a):
        ax_a.text(1.85, yr, lglbl, ha="center", va="center", fontsize=7.7, color=CARD["title"])
        for xm, pk in zip(x_m, ["decision_oriented", "info_gain", "fixed_full", "info_gain_param_stop"]):
            v = pols_r[pk]["median_cost"]
            norm = np.clip((np.log10(max(v, 150.0)) - np.log10(180.0)) / (np.log10(2000.0) - np.log10(180.0)), 0.0, 1.0)
            fc = cmap_nav(norm)
            tc = "white" if norm > 0.65 else CARD["title"]
            ax_a.add_patch(mpatches.Rectangle((xm - 0.52, yr - 0.35), 1.04, 0.70, facecolor=fc, edgecolor="white", lw=0.6))
            ax_a.text(xm, yr, f"{int(round(v)):,}", ha="center", va="center", fontsize=7.5, color=tc)
        for xc, pk in zip(x_c, ["decision_oriented", "fixed_short"]):
            cr = 100.0 * pols_r[pk]["certified_rate"]
            if cr >= 95.0:
                fc, tc = "#D8EFE7", CARD["teal"]
            else:
                fc, tc = "#F5E2D2", CARD["amber"]
            txt = f"{cr:g}" if abs(cr - round(cr)) < 0.05 else f"{cr:.1f}"
            ax_a.add_patch(mpatches.Rectangle((xc - 0.61, yr - 0.35), 1.22, 0.70, facecolor=fc, edgecolor="white", lw=0.6))
            ax_a.text(xc, yr, txt, ha="center", va="center", fontsize=7.5, fontweight="bold", color=tc)
    ax_a.text(5.0, 1.25, "DO = decision-oriented. IG = information gain.", ha="center", va="center", fontsize=7.3, color=CARD["subtitle"])
    ax_a.text(5.0, 0.55, "Joint estimation covers rate and readout noise ($p = 3\\%$).", ha="center", va="center", fontsize=7.3, color=CARD["subtitle"])

    # Panel b: Multi-lag KL bounds dumbbell plot + Witness KL lower bound table
    pb = rmb["part_b_information_lower_bounds"]
    ml_b = pb["multilag_T6_hardest_rival"]
    wit = pb["witness_laws_AB"]
    fig.text(0.522, 0.896, "Multi-lag (10%)", fontsize=8.0, fontweight="bold", color=CARD["title"])
    fig.text(0.672, 0.896, "\u25cf Lag 3", fontsize=7.8, fontweight="bold", color=CARD["blue"])
    fig.text(0.746, 0.896, "\u25a0 Lag 5", fontsize=7.8, fontweight="bold", color=CARD["teal"])
    fig.text(0.522, 0.860, "\u25cf DO mean", fontsize=7.5, color=CARD["slate"])
    fig.text(0.672, 0.860, "\u25cb KL lower bound", fontsize=7.5, color=CARD["title"])

    ax_b1 = fig.add_axes([0.578, 0.610, 0.232, 0.222], zorder=2)
    _style_card_axes(ax_b1)
    ax_b1.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.75)
    p_keys = [("0.005", "0.5"), ("0.010", "1"), ("0.030", "3"), ("0.050", "5")]
    for pi, (pk, _) in enumerate(p_keys):
        for off, lg, col, mk in [(-0.15, "lag3_v75", CARD["blue"], "o"), (+0.15, "lag5_v75", CARD["teal"], "s")]:
            e = ml_b[pk][lg]
            lb, dm = e["exact_kl_lower_bound_rounds"], e["observed_do_mean_rounds"]
            ax_b1.plot([pi + off, pi + off], [lb, dm], "-", color=col, lw=1.5, zorder=2)
            ax_b1.scatter([pi + off], [dm], marker=mk, color=col, s=26, zorder=3)
            ax_b1.scatter([pi + off], [lb], marker=mk, facecolor="white", edgecolor=col, lw=1.3, s=28, zorder=4)
    ax_b1.set_yscale("log")
    ax_b1.set_xticks([0, 1, 2, 3])
    ax_b1.set_xticklabels([pl for _, pl in p_keys], fontsize=7.8)
    ax_b1.set_yticks([50, 100, 200, 500, 1000])
    ax_b1.set_yticklabels(["50", "100", "200", "500", "1,000"], fontsize=7.5)
    ax_b1.set_xlim(-0.55, 3.55)
    ax_b1.set_ylim(32, 1800)
    ax_b1.set_xlabel("Fault rate $p$ (%)", fontsize=8.0)

    ax_b2 = fig.add_axes([0.822, 0.535, 0.158, 0.380], zorder=2)
    ax_b2.set_xlim(0.0, 10.0)
    ax_b2.set_ylim(0.0, 10.0)
    ax_b2.axis("off")
    ax_b2.plot([0.0, 0.0], [0.2, 9.8], color=CARD["grid"], lw=0.75)
    ax_b2.text(5.2, 9.50, "Witness (2%)", ha="center", va="center", fontsize=8.0, fontweight="bold", color=CARD["title"])
    ax_b2.text(5.2, 8.60, "KL lower bound", ha="center", va="center", fontsize=7.6, color=CARD["subtitle"])
    ax_b2.text(5.3, 7.25, "A \u2192 B", ha="center", va="center", fontsize=7.3, color=CARD["subtitle"])
    ax_b2.text(8.5, 7.25, "B \u2192 A", ha="center", va="center", fontsize=7.3, color=CARD["subtitle"])
    ax_b2.plot([0.5, 9.8], [6.75, 6.75], color=CARD["grid"], lw=0.7)
    ax_b2.text(0.5, 6.10, "Ideal", ha="left", va="center", fontsize=7.6, color=CARD["title"])
    ax_b2.text(5.3, 6.10, f"{wit['ideal']['Law_A']['lower_bound_rounds']:.1f}", ha="center", va="center", fontsize=7.8, fontweight="bold", color=CARD["title"])
    ax_b2.text(8.5, 6.10, f"{wit['ideal']['Law_B']['lower_bound_rounds']:.1f}", ha="center", va="center", fontsize=7.8, fontweight="bold", color=CARD["title"])
    ax_b2.text(0.5, 4.95, "Noisy", ha="left", va="center", fontsize=7.6, color=CARD["title"])
    ax_b2.text(5.3, 4.95, f"{wit['noisy_005_010']['Law_A']['lower_bound_rounds']:.1f}", ha="center", va="center", fontsize=7.8, fontweight="bold", color=CARD["title"])
    ax_b2.text(8.5, 4.95, f"{wit['noisy_005_010']['Law_B']['lower_bound_rounds']:.1f}", ha="center", va="center", fontsize=7.8, fontweight="bold", color=CARD["title"])
    ax_b2.plot([0.5, 9.8], [4.25, 4.25], color=CARD["grid"], lw=0.7)
    ax_b2.text(5.2, 3.45, "Two rounds only", ha="center", va="center", fontsize=7.5, color=CARD["subtitle"])
    ax_b2.text(5.2, 2.45, r"$T = 2 \;\Rightarrow\; \infty$", ha="center", va="center", fontsize=8.3, color=CARD["title"])
    ax_b2.text(5.2, 0.85, r"$\alpha = \beta = 5\%$", ha="center", va="center", fontsize=7.6, color=CARD["subtitle"])

    # Panel c: Risk-matrix stopping & certification rates (%) at d=5, 7
    pa_rmb = rmb["part_a_risk_matrix_certification_audit"]
    ax_c = fig.add_axes([0.020, 0.026, 0.464, 0.398], zorder=2)
    ax_c.set_xlim(0.0, 10.0)
    ax_c.set_ylim(0.0, 10.2)
    ax_c.axis("off")
    for xh, hlbl, hcol, x1, x2 in [
        (2.85, "Plug-in stop", CARD["title"], 1.50, 4.20),
        (5.75, "Marginal", CARD["blue"], 4.40, 7.10),
        (8.60, "Paired", CARD["teal"], 7.25, 9.90),
    ]:
        ax_c.text(xh, 9.50, hlbl, ha="center", va="center", fontsize=8.0, fontweight="bold", color=hcol)
        ax_c.plot([x1, x2], [9.05, 9.05], color=hcol, lw=0.95)
    ax_c.text(0.25, 8.50, "$d$", ha="center", va="center", fontsize=7.6, color=CARD["subtitle"])
    ax_c.text(1.00, 8.50, "Shots", ha="center", va="center", fontsize=7.5, color=CARD["subtitle"])
    t_cols = [("nominal_shared", "N"), ("lag2_indep", "2i"), ("lag2_shared", "2s"), ("lag3_shared", "3s")]
    g_starts = [("plugin_rel10", 1.84, CARD["slate"]), ("marginal_rel10", 4.74, CARD["blue"]), ("paired_rel10", 7.58, CARD["teal"])]
    for _, gx0, _ in g_starts:
        for ti, (_, tlbl) in enumerate(t_cols):
            ax_c.text(gx0 + ti * 0.67, 8.50, tlbl, ha="center", va="center", fontsize=7.4, color=CARD["subtitle"])

    rows_c = [
        ("d5", "2048", "2k", 7.60),
        ("d5", "8192", "8k", 6.62),
        ("d5", "32768", "32k", 5.64),
        ("d7", "2048", "2k", 4.30),
        ("d7", "8192", "8k", 3.32),
    ]
    ax_c.plot([0.10, 9.90], [4.98, 4.98], color=CARD["grid"], lw=0.75)
    ax_c.text(0.25, 6.62, "5", ha="center", va="center", fontsize=8.2, fontweight="bold", color=CARD["title"])
    ax_c.text(0.25, 3.81, "7", ha="center", va="center", fontsize=8.2, fontweight="bold", color=CARD["title"])
    for dk, nk, nlbl, yr in rows_c:
        ax_c.text(1.00, yr, nlbl, ha="center", va="center", fontsize=7.7, color=CARD["title"])
        ep = pa_rmb[dk]["ladder"][nk]["adaptive_episodes"]
        for mk, gx0, gcol in g_starts:
            for ti, (tk, _) in enumerate(t_cols):
                v = 100.0 * ep[tk][mk]["certified_rate"]
                fc = gcol if v >= 90.0 else "#EEF3F7"
                tc = "white" if v >= 90.0 else CARD["subtitle"]
                txt = f"{v:g}" if abs(v - round(v)) < 0.05 else f"{v:.1f}"
                ax_c.add_patch(mpatches.Rectangle((gx0 + ti * 0.67 - 0.31, yr - 0.42), 0.62, 0.84, facecolor=fc, edgecolor="white", lw=0.6))
                ax_c.text(gx0 + ti * 0.67, yr, txt, ha="center", va="center", fontsize=7.1, color=tc)
    ax_c.text(5.0, 1.55, "N = nominal, 2i = lag 2 independent, 2s / 3s = shared.", ha="center", va="center", fontsize=7.3, color=CARD["subtitle"])
    ax_c.text(5.0, 0.72, "1k = 1,024 risk shots per law. Each cell uses 40 episodes.", ha="center", va="center", fontsize=7.3, color=CARD["subtitle"])

    # Panel d: Analytical risk bounds at d=11 across 2k..2,048k
    d11 = pa_rmb["d11_sample_complexity"]["sample_size_progression"]
    fig.text(0.522, 0.402, "\u25cf Paired upper bound", fontsize=7.7, color=CARD["blue"], fontweight="bold")
    fig.text(0.710, 0.402, "\u25a0 10% relative", fontsize=7.7, color=CARD["teal"], fontweight="bold")
    fig.text(0.840, 0.402, "\u25b2 10% + 0.2 pp", fontsize=7.7, color=CARD["amber"], fontweight="bold")
    fig.text(0.748, 0.365, "Single candidate law and zero adverse discordance", ha="center", fontsize=7.6, color=CARD["subtitle"])

    ax_d = fig.add_axes([0.596, 0.115, 0.365, 0.228], zorder=2)
    _style_card_axes(ax_d)
    ax_d.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.75)
    xs_d = np.arange(len(d11))
    y_ub = [r["paired_abs_ub_zero_disc_pp"] for r in d11]
    y_rel = [0.10 * r["oracle_lb_pct"] for r in d11]
    y_cmb = [0.20 + 0.10 * r["oracle_lb_pct"] for r in d11]
    ax_d.semilogy(xs_d, y_ub, "-o", color=CARD["blue"], lw=1.6, ms=4.2)
    ax_d.semilogy(xs_d, y_rel, "--s", color=CARD["teal"], lw=1.35, ms=3.8)
    ax_d.semilogy(xs_d, y_cmb, "--^", color=CARD["amber"], lw=1.35, ms=4.0)
    ax_d.set_xticks(xs_d)
    ax_d.set_xticklabels(["2k", "8k", "32k", "128k", "512k", "2,048k"], fontsize=7.6)
    ax_d.set_yticks([0.001, 0.01, 0.1, 0.5])
    ax_d.set_yticklabels(["0.001", "0.01", "0.1", "0.5"], fontsize=7.6)
    ax_d.set_ylim(0.00035, 0.85)
    ax_d.set_xlabel("Risk shots per law (1k = 1,024)", fontsize=8.0)
    ax_d.set_ylabel("Excess risk (pp)", fontsize=8.0)

    _save(fig, out_dir, "figS10_calibration_cost_and_risk_bounds")


def build_figS13(results_dir: Path, out_dir: Path, *,
                stem: str = "figS13_cross_hardware_characterization") -> None:
    """Supplementary Fig. S15 (figS13_cross_hardware_characterization.pdf):
    Cross-hardware correlations, capacity-matched HMM forecasting, pooled/held-out prediction,
    and 30-condition validation-based predictors (Panel e)."""
    xhw = json.loads((results_dir / "cross_hardware_validation.json").read_text())
    cond = json.loads((results_dir / "conditional_hardware_prediction.json").read_text())
    gs = json.loads((results_dir / "hardware_geometry_selection.json").read_text())

    fig = plt.figure(figsize=(9.2, 9.6), facecolor="white")
    _draw_card(fig, 0.012, 0.684, 0.480, 0.306, "a", "Detector correlations by circuit family", header_h=0.036)
    _draw_card(fig, 0.508, 0.684, 0.480, 0.306, "b", "Held-out detector forecasting", header_h=0.036)
    _draw_card(fig, 0.012, 0.354, 0.480, 0.316, "c", "Calibration and fixed lag-2 gain", header_h=0.036)
    _draw_card(fig, 0.508, 0.354, 0.480, 0.316, "d", "Pooled and held-out prediction", header_h=0.036)
    _draw_card(fig, 0.012, 0.012, 0.976, 0.328, "e", "Validation-based predictors and signed logical benefit", header_h=0.036)

    def _fam(c: dict) -> str:
        if c["manufacturer"] == "IBM":
            return "ibm"
        if c["manufacturer"] == "Rigetti":
            return "rig_no_reset" if c.get("intervention") == "without_resets" else "rig_reset"
        if c["architecture"] == "surface_dynamic":
            return "g_dyn"
        if c["architecture"] == "surface_stability":
            return "g_stab"
        return "g_mem"

    fam_style = {
        "ibm": ("IBM repetition", CARD["teal"], "-", "o"),
        "rig_no_reset": ("Rigetti no reset", CARD["amber"], "-", "^"),
        "rig_reset": ("Rigetti reset", CARD["blue"], "--", "v"),
        "g_mem": ("Google memory", "#465D73", ":", "s"),
        "g_dyn": ("Google dynamic", CARD["purple"], "-", "D"),
        "g_stab": ("Google stability", "#8D6A1F", "--", "P"),
    }

    # Panel a: Mean |r(k)| across physical lags 1..10 by circuit family
    ax_a = fig.add_axes([0.095, 0.785, 0.378, 0.148], zorder=2)
    _style_card_axes(ax_a)
    ax_a.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.75)
    lags = list(range(1, 11))
    for fk in ["ibm", "rig_no_reset", "rig_reset", "g_mem", "g_dyn", "g_stab"]:
        flbl, fcol, fls, fmk = fam_style[fk]
        grp = [c for c in xhw["conditions"] if _fam(c) == fk]
        xs_k, ys_k = [], []
        for k in lags:
            vals = [abs(c["temporal_stats"]["spectrum"][str(k)]) for c in grp if str(k) in c["temporal_stats"]["spectrum"]]
            if vals:
                xs_k.append(k)
                ys_k.append(float(np.mean(vals)))
        ax_a.semilogy(xs_k, ys_k, ls=fls, marker=fmk, color=fcol, lw=1.25, ms=3.5, label=flbl)
    ax_a.set_xticks(lags)
    ax_a.set_yticks([0.001, 0.01, 0.1])
    ax_a.set_yticklabels(["0.001", "0.01", "0.1"], fontsize=7.5)
    ax_a.set_ylim(0.0006, 0.24)
    ax_a.set_xlabel("Physical lag $k$ (rounds)", fontsize=7.8)
    ax_a.set_ylabel(r"Mean $|r(k)|$", fontsize=7.8)
    ax_a.legend(loc="upper center", bbox_to_anchor=(0.46, -0.32), ncol=3, frameon=False,
                fontsize=6.8, handlelength=1.5, columnspacing=0.7, handletextpad=0.3)

    # Panel b: Held-out detector forecasting heatmap table
    ax_b = fig.add_axes([0.518, 0.694, 0.462, 0.252], zorder=2)
    ax_b.set_xlim(0.0, 10.0)
    ax_b.set_ylim(0.0, 10.6)
    ax_b.axis("off")
    ax_b.text(5.0, 10.15, "Log-loss reduction vs. lag 1 (millinats per detector bit)",
              ha="center", va="center", fontsize=7.5, color=CARD["subtitle"])
    ax_b.text(3.25, 9.40, "Renewal", ha="center", va="center", fontsize=7.5, fontweight="bold", color=CARD["title"])
    ax_b.text(5.15, 9.40, "Phase", ha="center", va="center", fontsize=7.5, fontweight="bold", color=CARD["title"])
    ax_b.text(8.05, 9.40, "HMM states", ha="center", va="center", fontsize=7.5, fontweight="bold", color=CARD["title"])
    cols_b = [
        ("renewal_age", "Age", 3.25),
        ("phase2_lag1_markov", "Lag 1", 4.55),
        ("phase2_lag2_markov", "Lag 2", 5.75),
        ("hmm_k2", "2", 6.95),
        ("hmm_k4", "4", 8.10),
        ("hmm_k8", "8", 9.25),
    ]
    for _, clbl, xc in cols_b:
        ax_b.text(xc, 8.55, clbl, ha="center", va="center", fontsize=7.3, color=CARD["subtitle"])
    hmap = {x["condition_id"]: x for x in cond["capacity_matched_hmm_comparison"]}
    rows_b = [
        ("Kingston", "ibm_kingston_d7_r7", 7.65),
        ("Pittsburgh", "ibm_pittsburgh_d7_r7", 6.72),
        ("Fez", "ibm_fez_d7_r7", 5.79),
        ("No reset", "rigetti_without_resets_r20", 4.72),
        ("Reset", "rigetti_with_resets_r20", 3.79),
        ("Willow", "g24_willow_d5_Z_r50", 2.72),
        ("Walking", "g25_walk_d5_Z_r48", 1.79),
        ("iSWAP", "g25_iswp_d5_Z_r48", 0.86),
    ]
    for rlbl, cid, yr in rows_b:
        ax_b.text(2.48, yr, rlbl, ha="right", va="center", fontsize=7.3, color=CARD["title"])
        ms = hmap[cid]["models"]
        base_nll = ms["lag1_markov"]["nll"]
        gains = {mk: 1e3 * (base_nll - ms[mk]["nll"]) for mk, _, _ in cols_b}
        best_mk = max(gains, key=gains.get)
        for mk, _, xc in cols_b:
            v = gains[mk]
            if v >= 0.05:
                t = np.clip(v / 11.0, 0.08, 1.0)
                fc = mpl.colors.to_hex((1 - 0.90 * t, 1 - 0.58 * t, 1 - 0.66 * t))
                tc = "white" if t > 0.65 else CARD["title"]
            elif v <= -0.15:
                t = np.clip(abs(v) / 5.0, 0.12, 1.0)
                fc = mpl.colors.to_hex((1 - 0.22 * t, 1 - 0.68 * t, 1 - 0.85 * t))
                tc = "white" if t > 0.72 else CARD["title"]
            else:
                fc, tc = "#F1F5F8", CARD["title"]
            ax_b.add_patch(mpatches.Rectangle((xc - 0.56, yr - 0.40), 1.12, 0.80, facecolor=fc, edgecolor="white", lw=0.6))
            val_fmt = 0.0 if abs(v) < 0.005 else v
            ax_b.text(xc, yr, f"{val_fmt:.2f}".replace("-", "\u2212"), ha="center", va="center", fontsize=7.1,
                      fontweight="bold" if mk == best_mk else "normal", color=tc)

    # Panel c: Calibration indicators vs fixed lag-2 gain (46 conditions)
    ax_c1 = fig.add_axes([0.075, 0.428, 0.180, 0.180], zorder=2)
    ax_c2 = fig.add_axes([0.292, 0.428, 0.180, 0.180], zorder=2)
    y_l2_all = np.array([c["contrasts"]["order1_vs_order2"]["gain_pp"] for c in xhw["conditions"]])
    for ax_s, ind_k, xlbl, show_y in [
        (ax_c1, "lag2_autocorr", r"Lag-2 correlation $|r(2)|$", True),
        (ax_c2, "integrated_autocorr", "Integrated correlation", False),
    ]:
        _style_card_axes(ax_s)
        ax_s.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.75)
        ax_s.axhline(0.0, color=CARD["slate"], ls="--", lw=0.75)
        xs_all = np.array([c["predictive_indicators"][ind_k] for c in xhw["conditions"]])
        rho = float(spearmanr(xs_all, y_l2_all).statistic)
        for c, xv, yv in zip(xhw["conditions"], xs_all, y_l2_all):
            _, fcol, _, fmk = fam_style[_fam(c)]
            ax_s.scatter([xv], [yv], marker=fmk, color=fcol, edgecolor="white", lw=0.4, s=24, zorder=3)
        ax_s.text(0.06, 0.88, f"$\\rho = {rho:.2f}$", transform=ax_s.transAxes, fontsize=7.9, color=CARD["subtitle"])
        ax_s.set_xlabel(xlbl, fontsize=7.6)
        ax_s.set_ylim(-1.12, 1.85)
        if show_y:
            ax_s.set_ylabel("Logical gain (pp)", fontsize=7.8)
        else:
            ax_s.set_yticklabels([])

    # Panel d: Pooled, Vendor-demeaned, Hold out device, Hold out family bars
    ax_d = fig.add_axes([0.578, 0.422, 0.392, 0.155], zorder=2)
    _style_card_axes(ax_d)
    ax_d.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.75)
    ind_specs = [
        ("predictive_logloss_gain", "Held-out\nlog-loss"),
        ("lag2_autocorr", "Lag-2\ncorr."),
        ("integrated_autocorr", "Integrated\ncorr."),
        ("adaptive_acquisition_utility", "Adaptive\nutility"),
        ("estimated_logical_regret_pp", "Synthetic\nregret"),
    ]
    cp = cond["conditional_prediction"]
    vd = cp["vendor_demeaned_pooled"]
    lopo_l2 = cp["lopo_device_fixed_lag2"]["models"]
    lopo_be = cp["lopo_device_best_ext"]["models"]
    locfo_l2 = cp["locfo_family_fixed_lag2"]["models"]
    locfo_be = cp["locfo_family_best_ext"]["models"]
    bw = 0.18
    cols_d = ["#8CA3BA", CARD["amber"], CARD["blue"], CARD["teal"]]
    for ii, (ik, _) in enumerate(ind_specs):
        x_ind = np.array([c["predictive_indicators"][ik] for c in xhw["conditions"]])
        p_l2 = float(spearmanr(x_ind, y_l2_all).statistic)
        p_be = float(xhw["predictive_indicator_analysis"]["indicators"][ik]["spearman_rho_abs_pp"])
        vals_l2 = [p_l2, vd[ik]["spearman_rho_fixed_lag2"], lopo_l2[f"univariate_{ik}"]["oof_spearman_rho"], locfo_l2[f"univariate_{ik}"]["oof_spearman_rho"]]
        vals_be = [p_be, vd[ik]["spearman_rho_best_ext"], lopo_be[f"univariate_{ik}"]["oof_spearman_rho"], locfo_be[f"univariate_{ik}"]["oof_spearman_rho"]]
        for bi in range(4):
            xb = ii + (bi - 1.5) * bw
            ax_d.bar([xb], [vals_l2[bi]], width=bw * 0.92, color=cols_d[bi], zorder=2)
            ax_d.plot([xb - bw * 0.42, xb + bw * 0.42], [vals_be[bi], vals_be[bi]], "-", color=CARD["title"], lw=1.35, zorder=4)
    ax_d.set_xticks(np.arange(len(ind_specs)))
    ax_d.set_xticklabels([lbl for _, lbl in ind_specs], fontsize=7.0)
    ax_d.set_ylabel(r"Spearman $\rho$", fontsize=7.8)
    ax_d.set_ylim(0.0, 0.88)

    # Panel e: Separate 30-condition validation-based predictor comparison + decision-flip association table
    ax_e = fig.add_axes([0.220, 0.082, 0.420, 0.188], zorder=2)
    _style_card_axes(ax_e)
    ax_e.spines["left"].set_visible(False)
    ax_e.grid(axis="x", linestyle=":", color=CARD["grid"], lw=0.75)
    ax_e.axvline(0.0, color=CARD["slate"], lw=0.8)
    pa_g = gs["part_a_indicator_correlations"]["global_all_30c_gain_pp"]
    pa_i = gs["part_a_indicator_correlations"]["within_ibm_12c_gain_pp"]
    pa_go = gs["part_a_indicator_correlations"]["within_google_8c_gain_pp"]
    e_specs = [
        ("abs_r2", "Lag-2 correlation"),
        ("total_higher_lag_corr", "Higher-lag sum"),
        ("ll_gain_mnats", "Detector log loss"),
        ("unlab_decision_flip_pct", "Decision flips"),
        ("decision_weighted_corr", "Weighted proxy"),
        ("sim_logical_regret_pp", "Synthetic regret"),
    ]
    ye = np.arange(len(e_specs))[::-1]
    ax_e.scatter([pa_g[k]["spearman_rho"] for k, _ in e_specs], ye + 0.10, color=CARD["blue"], marker="o", s=30, label="All 30 conditions", zorder=3)
    ax_e.scatter([pa_i[k]["spearman_rho"] for k, _ in e_specs], ye - 0.10, color=CARD["amber"], marker="s", s=30, label="Within IBM (12)", zorder=3)
    ax_e.set_yticks(ye)
    ax_e.set_yticklabels([lbl for _, lbl in e_specs], fontsize=7.8)
    ax_e.tick_params(axis="y", length=0)
    ax_e.set_xlim(-0.22, 0.82)
    ax_e.set_xlabel(r"Spearman $\rho$ with held-out gain (pp)", fontsize=8.0)
    ax_e.legend(loc="lower center", bbox_to_anchor=(0.50, 1.02), ncol=2, frameon=False, fontsize=7.6)

    ax_et = fig.add_axes([0.665, 0.082, 0.305, 0.195], zorder=2)
    ax_et.set_xlim(0.0, 10.0)
    ax_et.set_ylim(0.0, 8.0)
    ax_et.axis("off")
    ax_et.text(5.0, 7.50, "Decision-flip association", ha="center", va="center", fontsize=8.2, fontweight="bold", color=CARD["title"])
    ax_et.text(5.0, 6.55, "with held-out logical gain", ha="center", va="center", fontsize=7.4, color=CARD["subtitle"])
    for xh, hlbl in [(0.4, "Group"), (4.5, "N"), (6.8, r"$\rho$"), (9.1, "$r$")]:
        ax_et.text(xh, 5.40, hlbl, ha="left" if xh < 1 else "center", va="center", fontsize=7.8, fontweight="bold", color=CARD["title"])
    ax_et.plot([0.2, 9.8], [4.90, 4.90], color=CARD["grid"], lw=0.8)
    flip_rows = [
        ("All", 30, pa_g["unlab_decision_flip_pct"], CARD["blue"], 4.05),
        ("IBM", 12, pa_i["unlab_decision_flip_pct"], CARD["amber"], 2.85),
        ("Google", 8, pa_go["unlab_decision_flip_pct"], CARD["purple"], 1.65),
    ]
    for glbl, n_g, st_g, col_g, yg in flip_rows:
        ax_et.text(0.4, yg, glbl, ha="left", va="center", fontsize=7.9, color=col_g)
        ax_et.text(4.5, yg, str(n_g), ha="center", va="center", fontsize=7.9, color=col_g)
        ax_et.text(6.8, yg, f"{st_g['spearman_rho']:+.3f}", ha="center", va="center", fontsize=7.9, color=col_g)
        ax_et.text(9.1, yg, f"{st_g['pearson_r']:+.3f}", ha="center", va="center", fontsize=7.9, color=col_g)

    _save(fig, out_dir, stem)


def build_figS12(results_dir: Path, out_dir: Path, *,
                stem: str = "figS12_hardware_transfer") -> None:
    """Supplementary Fig. S14: Detailed Google Willow correlation taxonomy, repetition/surface-code transfer, and 2x2 factorial."""
    hw = json.loads((results_dir / "hardware_joint_temporal.json").read_text())
    hw_ext = json.loads((results_dir / "extended_hardware_summary.json").read_text())
    hw_rep = json.loads((results_dir / "hardware_transfer_summary.json").read_text())
    val_boot = json.loads((results_dir / "validation_css_burst_bootstrap.json").read_text())

    pa = hw["part_a_willow_105q"]
    p3 = val_boot["part3_hardware_bootstrap_factorial"]

    fig = plt.figure(figsize=(10, 10.8), facecolor="white")
    _draw_card(fig, .004, .68, .992, .315, "a", "Temporal structure within and across experimental shots", .036)
    _draw_card(fig, .004, .36, .992, .315, "b", "Better detector prediction does not guarantee better recovery", .036)
    _draw_card(fig, .004, .005, .49, .35, "c", "Rate adaptation depends on prior", .036)
    _draw_card(fig, .502, .005, .494, .35, "d", "Static inference explains most gain", .036)
    ink, blue, green, red = (CARD[k] for k in ("title", "blue", "teal", "rust"))

    def panel(rect):
        ax = fig.add_axes(rect, zorder=2)
        _style_card_axes(ax)
        ax.grid(ls=":", color=CARD["grid"], lw=.7)
        ax.set_axisbelow(True)
        return ax

    def note(x, y, text, color=ink, size=9):
        fig.text(x, y, text, color=color, fontsize=size, weight="bold")

    note(.023, .925, "Within-shot correlations")
    note(.52, .925, "Sequential firing-rate variation")
    a = panel([.083, .763, .375, .14])
    lags = [2, 3, 4, 5, 10]
    memories = [v["correlations"]["within_shot_same_site"] for v in pa["memories"].values()]
    means = 1e3 * np.array([[m[str(k)]["mean_r"] for k in lags] for m in memories])
    maxima = 1e3 * np.array([[m[str(k)]["max_r"] for k in lags] for m in memories])
    a.plot(lags, means.T, color=CARD["border"], lw=.7)
    a.plot(lags, means.mean(axis=0), "o-", ms=4, color=blue, label=f"Mean of {len(means)} memories")
    a.plot(lags, maxima.max(axis=0), "s-", ms=4, color=CARD["amber"], label="Maximum across sites")
    a.set(xticks=lags, xlabel="Lag (rounds)", ylabel=r"Correlation ($\times 10^{-3}$)", ylim=(-1, 24))
    a.legend(frameon=False, fontsize=7)
    trace_ax = panel([.566, .763, .402, .14])
    ac = pa["memories"]["d7_at_q6_7_X_r70"]["correlations"]["cross_shot_ac1_full"]
    trace = np.array(ac["top_site_block_rates"]) * 100
    trace_ax.axvspan(0, 25, color="#edf3f7")
    trace_ax.axvline(25, ls="--", lw=1, color=blue)
    trace_ax.axhline(trace[:50].mean(), ls=":", lw=1, color=CARD["amber"])
    trace_ax.plot(.5*np.arange(len(trace))+.25, trace, color=ink)
    trace_ax.set(xlim=(0, 50), ylim=(4.6, 13.4), yticks=[5, 8, 11],
                 xlabel="File-order shot index (thousands)", ylabel="Firing rate (%)")
    trace_ax.text(2, 12.5, "Calibration", color=ink)
    trace_ax.text(28, 12.5, "Held-out", color=ink)
    trace_ax.text(38, 10, f"Site (0, 8)\n$ac_1$ = {ac['max']:.3f}", color=ink)
    note(.023, .696, "Weak beyond-adjacent correlations")
    note(.52, .696, "Large file-order variation in a selected detector")

    # Pair every forecast row with its own all-edge decoding estimate and 32-block interval.
    wsc = hw_ext["willow_surface_code"]
    rows = [("72Q rep.", hw_rep["static_logloss"] - hw_rep["lag1_logloss"],
             hw_rep["static_logloss"] - hw_rep["age_logloss"],
             hw_ext["repetition_d29"]["ablations_rightmost_d5_8192"]["all_edges_age_a1.00"])]
    for key, label in (("d5_at_q6_5_Z_r50", "Willow d=5, Z"), ("d5_at_q6_5_X_r50", "Willow d=5, X"),
                       ("d7_at_q6_7_Z_r70", "Willow d=7, Z"), ("d7_at_q6_7_X_r70", "Willow d=7, X")):
        ll = wsc[key]["forecast"]
        rows.append((label, ll["lag1_gain_nats"], ll["total_gain_nats"], wsc[key]["decoding_8192"]["all_edges_age"]))
    y = np.arange(len(rows))[::-1]
    note(.023, .604, "Detector forecasting gain")
    note(.52, .604, "Age-based logical decoding gain")
    b = panel([.175, .45, .28, .13])
    b.barh(y+.17, [1e3*r[1] for r in rows], .30, color=blue, label="Lag one")
    b.barh(y-.17, [1e3*r[2] for r in rows], .30, color=green, label="Elapsed age")
    b.set(yticks=y, yticklabels=[r[0] for r in rows], xlabel=r"Log-loss gain ($10^{-3}$ nats / detector)")
    b.legend(ncol=2, fontsize=7, bbox_to_anchor=(.5, 1.02), loc="lower center", frameon=False, borderaxespad=0)
    share = [100*r[1]/r[2] for r in rows]
    note(.023, .377, f"Lag one captures {min(share):.1f}–{max(share):.1f}% of the age gain", green)
    err = panel([.55, .45, .41, .13])
    err.axvline(0, color=ink, lw=.8, ls="--")
    err.set(ylim=b.get_ylim(), yticks=[], xlabel="Logical error reduction (pp)")
    note(.55, .584, "Same rows · 8,192 shots each", size=8)
    for yi, (_, _, _, row) in zip(y, rows):
        x = row["net_gain_pp"]
        lo, hi = row["ci95_pp"]
        err.errorbar(x, yi, xerr=[[x-lo], [hi-x]], fmt="o", ms=4, color=red if yi < 4 else CARD["slate"], capsize=2)
    wins = sum(r[3]["rescued"] for r in rows[1:])
    losses = sum(r[3]["spoiled"] for r in rows[1:])
    n = 4 * 8192
    delta = (wins-losses)/n
    margin = 1.96 * np.sqrt(((wins+losses)/n - delta**2) / n)
    note(.52, .377, f"Willow pooled: {100*delta:+.2f} pp [{100*(delta-margin):+.2f}, {100*(delta+margin):+.2f}]", red)

    b24, b26 = p3["boot_2024"]["all_12_300k"], p3["boot_2026"]["all_4_200k"]
    pooled = [("2024 · lag 2–3 edges", b24["lag23_corr_b500"], red),
              ("2024 · rate tracking", b24["tls_shrunk_corr_b500"], CARD["slate"]),
              ("2026 · SI1000 prior", b26["si1000_tls_shrunk_b500"], green),
              ("2026 · frequency-fit prior", b26["freq_cal_tls_shrunk_b500"], CARD["slate"])]
    f = p3["factorial_2x2"]["pooled_contrasts_b512"]
    factorial = [("Rate tracking (matching)", f["A_minus_B_tls_in_pm"], green),
                 ("Static belief propagation", f["A_minus_C_hyperedge_bp"], blue),
                 ("Rate tracking (BP)", f["C_minus_D_tls_in_bm"], green),
                 ("Combined improvement", f["A_minus_D_combined"], ink)]
    note(.023, .289, "2024: 300k · 2026: 200k held-out shots")
    note(.52, .289, "Matched 2 × 2 comparison · 32,768 shots")
    for left, series in ((.023, pooled), (.52, factorial)):
        ax = panel([left+.205, .09, .24, .17])
        ax.axvline(0, ls="--", color=ink, lw=.85)
        ax.set(yticks=[], ylim=(-.5, 3.5), xlabel="Logical error reduction (pp)")
        for i, (label, st, color) in enumerate(series):
            x = st["delta_pp"]
            lo, hi = st["boot_ci95_pp"]
            ax.errorbar(x, 3-i, xerr=[[x-lo], [hi-x]], fmt="o", color=color, ms=4, capsize=2)
            yy = .09 + .17*(3.5-i)/4
            fig.text(left, yy+.003, label, color=ink, fontsize=8)
            note(left, yy-.012, f"{x:+.3f} pp", color, 8.5)
    note(.023, .023, "Positive values favor the temporal model", size=8.5)
    note(.52, .023, "Additional rate tracking after BP: near zero", size=8.5)
    _save(fig, out_dir, stem)


def build_figS3(results_dir: Path, out_dir: Path, *,
                stem: str = "figS3_noisy_and_correlated_theory") -> None:
    """Supplementary Fig. S3 (figS3_noisy_and_correlated_theory.pdf):
    Proportional readout noise (Thm. S2), joint scaling (Cor. S3), spatial faults & terminal readout (Thms. S3-S4, Prop. S2), and CSS invariants."""
    nc = json.loads((results_dir / "noisy_and_correlated_theory.json").read_text())
    pa = nc["part_a_proportional_noisy_readout"]
    pb = nc["part_b_joint_scaling_and_disappearance"]
    pc = nc["part_c_spatially_correlated_and_combined"]
    pd_inv = nc["part_d_css_noisy_witness_invariants"]

    fig = plt.figure(figsize=(9.2, 9.6), facecolor="white")
    _draw_card(fig, 0.012, 0.678, 0.480, 0.310, "a", "Proportional readout noise", header_h=0.036)
    _draw_card(fig, 0.508, 0.678, 0.480, 0.310, "b", "Joint readout scaling", header_h=0.036)
    _draw_card(fig, 0.012, 0.258, 0.976, 0.406, "c", "Spatial faults and terminal-readout controls", header_h=0.036)
    _draw_card(fig, 0.012, 0.012, 0.976, 0.232, "d", "Canonical CSS witness invariants", header_h=0.036)

    # Panel a: Proportional readout noise across codes and horizons
    ax_a = fig.add_axes([0.088, 0.768, 0.386, 0.146], zorder=2)
    _style_card_axes(ax_a)
    ax_a.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.75)
    c_vals = [0.0, 0.25, 0.5, 1.0, 2.0, 5.0, 10.0]
    x_pos = np.arange(len(c_vals))
    for tag, lbl, col, ls, mk in [
        ("rep3_K2", "Rep. 3, $K=2$", CARD["blue"], "-", "o"),
        ("rep3_K3", "Rep. 3, $K=3$", CARD["purple"], "--", "^"),
        ("rep3_K4", "Rep. 3, $K=4$", "#1B4F72", ":", "v"),
        ("steane_K2", "Steane, $K=2$", CARD["teal"], "--", "s"),
        ("surf9_K2", "Surface 9, $K=2$", CARD["amber"], "-", "D"),
        ("rep5_K2", "Rep. 5, $K=2$", CARD["rust"], "-.", "P"),
    ]:
        by_c = pa[tag]["by_c"]
        ys = [by_c[f"{c:g}"][-1]["minimax_rel_excess_pct"] for c in c_vals]
        ax_a.plot(x_pos, ys, ls=ls, marker=mk, color=col, lw=1.35, ms=3.5, label=lbl)
    ax_a.set_xticks(x_pos)
    ax_a.set_xticklabels([f"{c:g}" for c in c_vals], fontsize=7.5)
    ax_a.set_xlabel("Readout ratio $c = q / p$", fontsize=7.8)
    ax_a.set_ylabel("Relative minimax excess (%)", fontsize=7.8)
    ax_a.set_ylim(0.0, 32.0)
    ax_a.legend(loc="upper center", bbox_to_anchor=(0.48, -0.30), ncol=2, frameon=False, fontsize=6.6, columnspacing=0.7)

    # Panel b: Joint readout scaling kappa = q^K / p
    ax_b = fig.add_axes([0.582, 0.768, 0.388, 0.146], zorder=2)
    _style_card_axes(ax_b)
    ax_b.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.75)
    ks = pb["kappa_sweeps"]
    for tag, lbl, col, ls, mk in [
        ("rep3_K2", "Rep. 3, $K=2$", CARD["blue"], "-", "o"),
        ("rep3_K3", "Rep. 3, $K=3$", CARD["purple"], "--", "^"),
        ("rep3_K4", "Rep. 3, $K=4$", "#1B4F72", ":", "v"),
        ("surf9_K2", "Surface 9, $K=2$", CARD["amber"], "-", "D"),
    ]:
        rows = ks[tag]["rows"]
        ax_b.plot([r["kappa"] for r in rows], [r["minimax_rel_excess_pct"] for r in rows],
                  ls=ls, marker=mk, color=col, lw=1.35, ms=3.0, label=lbl)
    ax_b.axvline(0.5, color=CARD["amber"], ls=":", lw=0.9)
    ax_b.axvline(1.0, color=CARD["blue"], ls=":", lw=0.9)
    ax_b.axvline(2.0, color=CARD["amber"], ls=":", lw=0.9)
    ax_b.set_xlabel(r"Joint scaling $\kappa = q^K / p$", fontsize=7.8)
    ax_b.set_ylabel("Relative minimax excess (%)", fontsize=7.8)
    ax_b.set_xlim(-0.04, 2.55)
    ax_b.set_ylim(-0.8, 31.0)
    ax_b.legend(loc="upper center", bbox_to_anchor=(0.48, -0.30), ncol=2, frameon=False, fontsize=6.8)

    # Panel c: Surface [[9,1,3]] spatial faults + Terminal errors (Theorem S3) + Rep 5 c2 sweep (Theorem S4)
    ax_c = fig.add_axes([0.235, 0.312, 0.375, 0.258], zorder=2)
    _style_card_axes(ax_c)
    ax_c.grid(axis="x", linestyle=":", color=CARD["grid"], lw=0.75)
    regs = pc["regimes"]
    c_rows = [
        ("No pair faults", "surf9_ideal", "surf9_noisy_q1p"),
        ("All pairs, $p^{2.5}$", "surf9_weak_p25", None),
        ("All pairs, $p^2$", "surf9_quad_all_c2_1", None),
        ("All pairs, $5p^2$", "surf9_quad_all_c2_5", "surf9_combined_q1p_quad5"),
        ("Perpendicular, $p$", "surf9_lin_perp_c2_1", "surf9_combined_q1p_linperp1"),
        ("Perpendicular, $5p$", "surf9_lin_perp_c2_5", "surf9_combined_q1p_linperp5"),
        ("Parallel, $0.25p$", "surf9_lin_par_c2_025", None),
        ("Parallel, $0.5p$", "surf9_lin_par_c2_050", "surf9_combined_q1p_linpar050"),
        ("Parallel, $0.75p$", "surf9_lin_par_c2_075", None),
        ("Parallel, $p$", "surf9_lin_par_c2_1", None),
    ]
    yc = np.arange(len(c_rows))[::-1]
    for yi, (_, k0, kq) in zip(yc, c_rows):
        v0 = next(r["minimax_rel_excess_pct"] for r in regs[k0]["rows"] if abs(r["p"] - 1e-4) < 1e-12)
        ax_c.scatter([v0], [yi], color=CARD["blue"], s=26, zorder=3)
        if kq and kq in regs:
            vq = next(r["minimax_rel_excess_pct"] for r in regs[kq]["rows"] if abs(r["p"] - 1e-4) < 1e-12)
            ax_c.plot([v0, vq], [yi, yi], "-", color="#8DA4B8", lw=0.8, zorder=1)
            ax_c.scatter([vq], [yi], marker="D", facecolor="white", edgecolor=CARD["amber"], lw=1.2, s=26, zorder=4)
    ax_c.set_yticks(yc)
    ax_c.set_yticklabels([r[0] for r in c_rows], fontsize=7.5)
    ax_c.set_xlabel("Relative minimax excess (%)", fontsize=7.8)
    ax_c.set_xlim(-0.5, 32.0)

    ax_ct = fig.add_axes([0.708, 0.470, 0.250, 0.105], zorder=2)
    _style_card_axes(ax_ct)
    ax_ct.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.75)
    td = pb["terminal_data_readout"]
    for key_t, lbl_t, col_t, mk_t in [("rep3_K2", "R3", CARD["blue"], "o"), ("surf9_K2", "S9", CARD["amber"], "s"), ("rep5_K2", "R5", CARD["rust"], "^")]:
        rows_t = td[key_t]["rows"]
        ax_ct.plot([r["c_data"] for r in rows_t], [r["minimax_rel_excess_pct"] for r in rows_t], f"-{mk_t}", color=col_t, lw=1.2, ms=3.0, label=lbl_t)
    ax_ct.set_title("Terminal errors, $q = p$", fontsize=7.8, fontweight="bold", color=CARD["title"], pad=4)
    ax_ct.set_xlabel("Terminal readout $q_D / p$", fontsize=7.4)
    ax_ct.set_ylabel("Excess (%)", fontsize=7.4)

    ax_cb = fig.add_axes([0.708, 0.310, 0.250, 0.095], zorder=2)
    _style_card_axes(ax_cb)
    ax_cb.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.75)
    r5_rows = pc["rep5_quad_c2_sweep"]["rows"]
    ax_cb.plot(np.arange(len(r5_rows)), [r["minimax_rel_excess_pct"] for r in r5_rows], "-^", color=CARD["rust"], lw=1.2, ms=3.2)
    ax_cb.set_xticks(np.arange(len(r5_rows)))
    ax_cb.set_xticklabels([f"{r['c2']:g}" for r in r5_rows], fontsize=6.8)
    ax_cb.set_title("Rep. 5, $K=2, p=0.002$", fontsize=7.6, color=CARD["title"], pad=4)
    ax_cb.set_xlabel(r"$c_2$ in $p_{\mathrm{pair}} = c_2 p^2$", fontsize=7.4)
    ax_cb.set_ylabel("Excess (%)", fontsize=7.4)

    # Panel d: Exact CSS noisy-witness invariants table (Theorem S2 & Corollary S3)
    ax_d = fig.add_axes([0.024, 0.022, 0.952, 0.178], zorder=2)
    ax_d.set_xlim(0.0, 10.0)
    ax_d.set_ylim(0.0, 10.0)
    ax_d.axis("off")
    cols_d = [(0.10, "Code", "left"), (3.5, "$d_X$", "center"), (4.5, "$v_*$", "center"), (5.5, r"$\mu_{\min}$", "center"),
              (6.7, r"$Q_{\mathrm{ro}}^{(2)}(0)$", "center"), (8.0, r"$\kappa_c^{(2)}$", "center"), (9.3, r"$\kappa_c^{(3)}$", "center")]
    for xc, clbl, ha in cols_d:
        ax_d.text(xc, 9.2, clbl, ha=ha, va="center", fontsize=7.8, fontweight="bold", color=CARD["title"])
    ax_d.plot([0.05, 9.95], [8.55, 8.55], color=CARD["grid"], lw=0.8)
    for i, item in enumerate(pd_inv):
        yr = 7.75 - i * 1.02
        is_toric = item["mu_min"] >= 2
        if is_toric:
            ax_d.add_patch(mpatches.Rectangle((0.02, yr - 0.45), 9.96, 0.90, facecolor="#E1F2EC", edgecolor="none", zorder=0))
        elif i % 2 == 1:
            ax_d.add_patch(mpatches.Rectangle((0.02, yr - 0.45), 9.96, 0.90, facecolor="#F4F7FA", edgecolor="none", zorder=0))
        k2, k3 = item["by_horizon"]["2"], item["by_horizon"]["3"]
        tcol = CARD["teal"] if is_toric else CARD["title"]
        fw = "bold" if is_toric else "normal"
        ax_d.text(0.10, yr, item["name"], ha="left", va="center", fontsize=7.5, fontweight=fw, color=tcol)
        ax_d.text(3.5, yr, str(item["d_x"]), ha="center", va="center", fontsize=7.5, color=tcol)
        ax_d.text(4.5, yr, f"{item['v_star']:.3f}", ha="center", va="center", fontsize=7.5, color=tcol)
        ax_d.text(5.5, yr, str(item["mu_min"]), ha="center", va="center", fontsize=7.6, fontweight="bold", color=CARD["teal"] if is_toric else CARD["blue"])
        ax_d.text(6.7, yr, str(k2["Q_ro_0"]), ha="center", va="center", fontsize=7.5, color=tcol)
        ax_d.text(8.0, yr, f"{k2['kappa_c']:.3f}", ha="center", va="center", fontsize=7.5, fontweight=fw, color=tcol)
        ax_d.text(9.3, yr, f"{k3['kappa_c']:.3f}", ha="center", va="center", fontsize=7.5, fontweight=fw, color=tcol)

    _save(fig, out_dir, stem)


def build_figS4(results_dir: Path, out_dir: Path, *,
                stem: str = "figS4_circuit_and_spatial_transition") -> None:
    """Supplementary Fig. S4 (figS4_circuit_and_spatial_transition.pdf):
    Six Stim circuit-level sweeps, Rep 3 & Surf 9 channel separation, global/restricted risk, and scaling exponents."""
    cl = json.loads((results_dir / "circuit_level_robustness.json").read_text())
    sm = json.loads((results_dir / "spatial_mechanism_transition.json").read_text())

    fig = plt.figure(figsize=(9.2, 9.8), facecolor="white")
    _draw_card(fig, 0.012, 0.632, 0.976, 0.356, "a", "Circuit-level low-rate sweeps", header_h=0.036)
    _draw_card(fig, 0.012, 0.348, 0.976, 0.270, "b", "Separating circuit noise channels", header_h=0.036)
    _draw_card(fig, 0.012, 0.012, 0.480, 0.322, "c", "Global and restricted-record risk", header_h=0.036)
    _draw_card(fig, 0.508, 0.012, 0.480, 0.322, "d", "Finite-range scaling exponents", header_h=0.036)

    # Panel a: 2x3 grid of circuit-level sweeps (Rep 3 K=2,3,4; Surf 9 K=2,3,4)
    c_cols = {0.1: CARD["blue"], 0.5: CARD["teal"], 1.0: CARD["amber"], 2.0: CARD["purple"]}
    grid_a = [
        ("Repetition 3, $K=2$", ("rep_d3_K2_std", "--"), ("rep_d3_K2_term", "-"), None, 0.088, 0.830),
        ("Repetition 3, $K=3$", ("rep_d3_K3_std", "--"), ("rep_d3_K3_term", "-"), None, 0.390, 0.830),
        ("Repetition 3, $K=4$", ("rep_d3_K4_std", "--"), ("rep_d3_K4_term", "-"), None, 0.692, 0.830),
        ("Surface 9, $K=2$", ("surf_d3_K2_std_z", "--"), ("surf_d3_K2_term_z", "-"), "surf_d3_K2_term_all", 0.088, 0.708),
        ("Surface 9, $K=3$", ("surf_d3_K3_std_z", "--"), ("surf_d3_K3_term_z", "-"), None, 0.390, 0.708),
        ("Surface 9, $K=4$", None, ("surf_d3_K4_term_z", "-"), None, 0.692, 0.708),
    ]
    for ttl, std_s, term_s, full_s, x0, y0 in grid_a:
        ax = fig.add_axes([x0, y0, 0.255, 0.092], zorder=2)
        _style_card_axes(ax)
        ax.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.7)
        for pair in (std_s, term_s):
            if pair is None:
                continue
            sk, ls = pair
            if sk not in cl["sweeps"]:
                continue
            by_c = {round(r["c_ratio"], 2): r["points"] for r in cl["sweeps"][sk]["by_c"]}
            for cv, col in c_cols.items():
                if cv in by_c:
                    ax.semilogx([x["p"] for x in by_c[cv]], [x["minimax_rel_excess_pct"] for x in by_c[cv]], ls=ls, color=col, lw=1.2)
        if full_s and full_s in cl["sweeps"]:
            by_c = {round(r["c_ratio"], 2): r["points"] for r in cl["sweeps"][full_s]["by_c"]}
            for cv, col in c_cols.items():
                if cv in by_c:
                    ax.semilogx([x["p"] for x in by_c[cv]], [x["minimax_rel_excess_pct"] for x in by_c[cv]], ls=":", marker="o", mfc="white", mec=col, ms=2.6, color=col, lw=0.9)
        ax.invert_xaxis()
        ax.set_ylim(-0.5, 21.5)
        ax.set_title(ttl, fontsize=7.6, fontweight="bold", color=CARD["title"], pad=3)
        if x0 < 0.15:
            ax.set_ylabel("Excess (%)", fontsize=7.4)
        else:
            ax.set_yticklabels([])

    # Panel b: Channel ablation on both Rep 3 and Surf 9
    c_ticks = [0.0, 0.1, 0.5, 1.0, 2.0, 5.0, 10.0]
    for x0, ab_key, ttl in [(0.088, "rep_d3_K2_std", "Repetition 3, standard"), (0.562, "surf_d3_K2_term_z", "Surface 9, terminal / Z record")]:
        ax = fig.add_axes([x0, 0.432, 0.395, 0.125], zorder=2)
        _style_card_axes(ax)
        ax.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.75)
        src = cl["component_ablation"][ab_key]["mechanisms"]
        for mk, lbl, col, ls, mkr in [
            ("meas_only", "Intermediate readout", CARD["blue"], "-", "o"),
            ("meas_plus_term_data", "Readout + terminal data", "#8CA3BA", "-", "s"),
            ("reset_only", "Reset only", CARD["teal"], "--", "^"),
            ("gates_only", "Gates only", CARD["purple"], "-", "D"),
            ("full_circuit", "Full circuit", CARD["rust"], "-", "P"),
        ]:
            by_c = {round(x["c_ratio"], 2): x["minimax_rel_excess_pct"] for x in src[mk]}
            ax.plot(c_ticks, [by_c[c] for c in c_ticks], ls=ls, marker=mkr, color=col, lw=1.25, ms=3.2, label=lbl)
        ax.set_xscale("symlog", linthresh=0.1)
        ax.set_xticks([0, 0.1, 1, 10])
        ax.set_xticklabels(["0", ".1", "1", "10"], fontsize=7.4)
        ax.set_title(ttl, fontsize=7.8, fontweight="bold", color=CARD["title"], pad=4)
        ax.set_xlabel(r"Background ratio $c = p_{\mathrm{base}} / p$", fontsize=7.6)
        if x0 < 0.2:
            ax.set_ylabel("Relative minimax excess (%)", fontsize=7.6)
        ax.set_ylim(-0.8, 30.8)
    handles_b, labels_b = fig.axes[-1].get_legend_handles_labels()
    fig.legend(handles_b, labels_b, loc="lower center", bbox_to_anchor=(0.50, 0.354), ncol=3, frameon=False, fontsize=7.0)

    # Panel c: Global and restricted-record risk across Rep 3, Surf 9, Perp control, and q=p
    ax_c = fig.add_axes([0.088, 0.098, 0.386, 0.175], zorder=2)
    _style_card_axes(ax_c)
    ax_c.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.75)
    ax_c.axvspan(0.25, 1.0, color="#F7EAE1", alpha=0.85, zorder=0)
    f_r3 = sm["families"]["rep3_single_pair"]["dense_lambda_sweep"]
    f_s9 = sm["families"]["surf9_parallel_pairs"]["dense_lambda_sweep"]
    f_s9q = sm["families"]["surf9_parallel_pairs_q1p"]["dense_lambda_sweep"]
    f_pp = sm["families"]["surf9_perp_pairs_control"]["dense_lambda_sweep"]
    ax_c.plot([r["lambda"] for r in f_r3], [r["global_rel_excess_pct"] for r in f_r3], "-", color=CARD["blue"], lw=1.35, label="Rep. 3")
    ax_c.plot([r["lambda"] for r in f_s9], [r["global_rel_excess_pct"] for r in f_s9], "-", color=CARD["amber"], lw=1.45, label="Surface 9")
    ax_c.plot([r["lambda"] for r in f_s9q], [r["global_rel_excess_pct"] for r in f_s9q], "o", mfc="white", mec=CARD["amber"], ms=3.0, label="$q = p$")
    ax_c.plot([r["lambda"] for r in f_pp], [r["global_rel_excess_pct"] for r in f_pp], "-.", color=CARD["teal"], lw=1.3, label="Perp. control")
    ax_c.set_xlabel(r"Linear-pair ratio $\lambda = p_{\mathrm{pair}} / p$", fontsize=7.8)
    ax_c.set_ylabel("Relative minimax excess (%)", fontsize=7.8)
    ax_c.set_xlim(-0.03, 1.53)
    ax_c.set_ylim(-0.9, 32.0)
    ax_c.legend(loc="upper center", bbox_to_anchor=(0.48, -0.25), ncol=2, frameon=False, fontsize=6.8)

    # Panel d: Finite-range scaling exponents across Rep 3, Surf 9, Perp control
    ax_d = fig.add_axes([0.584, 0.098, 0.386, 0.175], zorder=2)
    _style_card_axes(ax_d)
    ax_d.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.75)
    ax_d.axvspan(0.25, 1.0, color="#F7EAE1", alpha=0.85, zorder=0)
    for fk, col in [("rep3_single_pair", CARD["blue"]), ("surf9_parallel_pairs", CARD["amber"])]:
        sc = sm["families"][fk]["scaling_exponents"]
        ax_d.plot([r["lambda"] for r in sc], [r["exponent_bayes_a"] for r in sc], "--s", mfc="white", mec=col, color=col, lw=1.1, ms=3.2)
        ax_d.plot([r["lambda"] for r in sc], [r["exponent_global_abs_minimax"] for r in sc], "-o", color=col, lw=1.35, ms=3.4)
    sc_pp = sm["families"]["surf9_perp_pairs_control"]["scaling_exponents"]
    ax_d.plot([r["lambda"] for r in sc_pp], [r["exponent_global_abs_minimax"] for r in sc_pp], "-.^", color=CARD["teal"], lw=1.25, ms=3.2)
    ax_d.set_xlabel(r"Linear-pair ratio $\lambda$", fontsize=7.8)
    ax_d.set_ylabel("Fitted exponent in $p$", fontsize=7.8)
    ax_d.set_xlim(-0.03, 1.30)
    ax_d.set_ylim(0.75, 4.25)

    _save(fig, out_dir, stem)


def build_figS11(results_dir: Path, out_dir: Path, *,
                stem: str = "figS11_hardware_readout_and_geometry") -> None:
    """Supplementary Fig. S13 (figS11_hardware_readout_and_geometry.pdf):
    21-condition readout perturbation, IBM order/diagnostics, sparse controls, and 5-config IBM sweeps & paired contrasts."""
    rd = json.loads((results_dir / "hardware_readout_degradation.json").read_text())
    gs = json.loads((results_dir / "hardware_geometry_selection.json").read_text())

    fig = plt.figure(figsize=(9.2, 11.6), facecolor="white")
    _draw_card(fig, 0.012, 0.772, 0.976, 0.216, "a", "Readout perturbation across all 21 circuit / prior conditions", header_h=0.030)
    _draw_card(fig, 0.012, 0.562, 0.976, 0.198, "b", "IBM order dependence and detector diagnostics", header_h=0.030)
    _draw_card(fig, 0.012, 0.304, 0.976, 0.246, "c", "Sparse controls retain negative gains and actual selection counts", header_h=0.030)
    _draw_card(fig, 0.012, 0.012, 0.976, 0.280, "d", "IBM budget sweeps and paired comparisons on five configurations", header_h=0.030)

    q_vals = [r["q_add_pct"] for r in rd["summary"]["ibm_o3_curve"]]
    colors = [CARD[k] for k in ("teal", "purple", "amber", "blue", "rust", "slate")]
    ibm_tags = ["P7", "P9", "K7", "K9", "F7"]
    rounds = ["8", "12", "16", "20", "24"]
    google = ["24-d5", "24-d7", "SI1000", "Freq.", "Dyn. X", "Dyn. Z"]
    rigetti = rd["rigetti_conditions"]

    def draw_readout(ax, conditions, names, metric):
        _style_card_axes(ax)
        ax.grid(axis="y", linestyle=":", color=CARD["grid"], lw=.7)
        ax.axhline(0, color=CARD["slate"], ls=":", lw=.75)
        for i, (c, name) in enumerate(zip(conditions, names, strict=True)):
            rows = c["by_q_add"]
            assert [r["q_add_pct"] for r in rows] == q_vals
            if metric.startswith("order"):
                lo, hi = np.array([r[metric]["ci95_pp"] for r in rows]).T
                ax.fill_between(q_vals, lo, hi, color=colors[i], alpha=.10, lw=0)
                ys = [r[metric]["gain_pp"] for r in rows]
            else:
                ys = [r[metric] for r in rows]
            ax.plot(q_vals, ys, color=colors[i], label=name, marker="os^DvP"[i], lw=1, ms=2.4)
        ax.set_xscale("symlog", linthresh=.1)
        ax.set_xticks([0, .1, 1, 10], ["0", ".1", "1", "10"], fontsize=7)
        ax.set_xlabel(r"$q_{\mathrm{add}}$ (%)", fontsize=7.2, labelpad=1)

    # Use the archived paired intervals and the same reset-arm means as the paper.
    for i, (title, conditions, names, summary) in enumerate([
        ("IBM (lag 3)", rd["ibm_conditions"], ibm_tags, None),
        ("Rigetti, reset", [c for c in rigetti if c["condition_id"].startswith("rigetti_with_resets")],
         rounds, "rigetti_with_reset_curve"),
        ("Rigetti, no reset", [c for c in rigetti if c["condition_id"].startswith("rigetti_without_resets")],
         rounds, "rigetti_no_reset_curve"),
        ("Google reference", rd["google_conditions"], google, None),
    ]):
        ax = fig.add_axes([.075+i*.234, .853, .18, .077], zorder=2)
        draw_readout(ax, conditions, names, "order3_vs_order1" if i == 0 else "order2_vs_order1")
        if summary:
            ax.plot(q_vals, [r["mean_gain_pp"] for r in rd["summary"][summary]],
                    "--", color=CARD["title"], label="Mean", lw=1.3)
        ax.legend(ncol=2, loc="upper center", bbox_to_anchor=(.5, -.46), fontsize=6.2,
                  frameon=False, borderaxespad=0, handlelength=1.5, columnspacing=1.5)
        ax.set_title(title, fontsize=8, color=CARD["title"], pad=4)
        if i == 0:
            ax.set_ylabel("Gain (pp)", fontsize=7.4)
    fig.text(.5, .777, "Linear below 0.1% added noise. Shading shows paired 95% intervals.",
             ha="center", fontsize=7, color=CARD["subtitle"])

    for i, (title, metric, ylabel) in enumerate([
        ("Order 2 vs. lag 1", "order2_vs_order1", "Gain (pp)"),
        ("Order 3 vs. lag 1", "order3_vs_order1", ""),
        ("Lag-two correlation", "abs_r2", r"$|r(2)|$"),
        ("Lag-3 disagreement", "disagreement_o3_o1_pct", "Disagreement (%)"),
    ]):
        ax = fig.add_axes([.075+i*.234, .617, .18, .085], zorder=2)
        draw_readout(ax, rd["ibm_conditions"], ibm_tags, metric)
        ax.set_title(title, fontsize=7.6, color=CARD["title"], pad=4)
        ax.set_ylabel(ylabel, fontsize=7.2)
    fig.text(.5, .57, "P = Pittsburgh, K = Kingston, F = Fez. The suffix gives both distance and rounds.",
             ha="center", fontsize=7, color=CARD["subtitle"])

    # Panel c: Rigetti r12/16/20 & Google 2024 d5 / SI1000 / Freq sparse controls
    f_keys = ["10pct", "20pct", "30pct", "50pct", "75pct", "100pct"]
    rig_map = {c["condition_id"]: c for c in gs["rigetti_conditions"]}
    goo_map = {c["condition_id"]: c for c in gs["google_conditions"]}
    controls = [
        (rig_map["rigetti_without_resets_r12"], "Rigetti r12"),
        (rig_map["rigetti_without_resets_r16"], "Rigetti r16"),
        (rig_map["rigetti_without_resets_r20"], "Rigetti r20"),
        (goo_map["g24_d5_q6_5_Z_r50"], "Google 2024 d5"),
        (goo_map["g26_SI1000_rl_Z"], "Google SI1000"),
        (goo_map["g26_Freq_rl_Z"], "Google frequency"),
    ]
    for i, (control, title) in enumerate(controls):
        ax = fig.add_axes([.084 + i%3 * .308, .437 if i < 3 else .342, .248, .045], zorder=2)
        _style_card_axes(ax)
        ax.axhline(0, color=CARD["slate"], lw=.7)
        bs = control["budget_sweep"]
        xs = [bs[fk]["n_edges" if i < 3 else "n_site_groups"] for fk in f_keys]
        ax.plot(xs, [bs[fk]["unlab_loo_decision"]["gain_pp"] for fk in f_keys], "-o",
                color=CARD["blue"], lw=1.1, ms=2.5, label="LOO")
        ax.plot(xs, [bs[fk]["strongest_corr"]["gain_pp"] for fk in f_keys], "-^",
                color=CARD["amber"], lw=1.1, ms=2.5, label="Probability")
        ax.plot(xs, [bs[fk]["random_matched"]["gain_pp"] for fk in f_keys], ":D",
                color=CARD["slate"], lw=1, ms=2.2, label="Random")
        if i >= 3:
            gated = [bs[fk]["val_positive_gated"] for fk in f_keys]
            ax.plot([g["n_selected"] for g in gated], [g["gain_pp"] for g in gated],
                    "--s", color=CARD["title"], lw=1, ms=2.4, label="Positive gate")
        ax.axhline(control["heldout_gain_pp"], ls=":", color=CARD["blue"], lw=1, label="Full graph")
        ax.set_xticks([0, max(xs)])
        ax.set_title(title, fontsize=7.4, color=CARD["title"], pad=3)
        ax.set_xlabel("Added edges" if i < 3 else "Selected site groups", fontsize=7, labelpad=1)
        if i % 3 == 0:
            ax.set_ylabel("Gain (pp)", fontsize=7.2, labelpad=1)
    fig.legend(*ax.get_legend_handles_labels(), loc="center", bbox_to_anchor=(.5, .51),
               ncol=5, frameon=False, fontsize=7.4)
    maxima = [max(v["val_positive_gated"]["n_selected"] for v in c["budget_sweep"].values())
              for c, _ in controls[3:]]
    fig.text(.5, .309, "Positive-gate maxima from left to right: " + ", ".join(map(str, maxima)),
             ha="center", fontsize=7, color=CARD["subtitle"])

    # Panel d: 5 IBM budget sweeps + paired LOO-vs-prob contrasts (10% & 20%) + fitted probability mass
    ibm_swept = [
        ("ibm_pittsburgh_d7_r7", "P7"),
        ("ibm_pittsburgh_d9_r9", "P9"),
        ("ibm_kingston_d7_r7", "K7"),
        ("ibm_kingston_d9_r9", "K9"),
        ("ibm_fez_d7_r7", "F7"),
    ]
    ibm_gs_map = {c["condition_id"]: c for c in gs["ibm_conditions"]}
    xf = [10, 20, 30, 50, 75, 100]
    rankings = [
        ("unlab_loo_decision", "Leave-one-out", "blue", "-o"),
        ("unlab_add_decision", "Add-one-in", "purple", "--v"),
        ("val_labeled_decision", "Validation", "teal", "--s"),
        ("strongest_corr", "Probability", "amber", "-^"),
        ("random_matched", "Random", "slate", ":D"),
    ]
    for idx_i, (cid, tag) in enumerate(ibm_swept):
        ax = fig.add_axes([.077 + idx_i*.183, .18, .14, .056], zorder=2)
        _style_card_axes(ax)
        ax.grid(axis="y", linestyle=":", color=CARD["grid"], lw=.65)
        bs = ibm_gs_map[cid]["budget_sweep"]
        for key, label, color, style in rankings:
            ax.plot(xf, [bs[fk][key]["gain_pp"] for fk in f_keys], style,
                    color=CARD[color], label=label, lw=1, ms=2.4)
        ax.set_title(tag, fontsize=7.4, fontweight="bold", color=CARD["title"], pad=2)
        ax.set_xticks([10, 50, 100])
        ax.set_xlabel("Edges (%)", fontsize=7, labelpad=1)
        ax.set_ylim(bottom=0)
        if idx_i == 0:
            ax.set_ylabel("Gain (pp)", fontsize=7.2)
    fig.legend(*ax.get_legend_handles_labels(), loc="center", bbox_to_anchor=(.5, .256),
               ncol=5, frameon=False, fontsize=7.4)

    ax_dp = fig.add_axes([0.110, 0.048, 0.450, 0.075], zorder=2)
    _style_card_axes(ax_dp)
    ax_dp.grid(axis="x", linestyle=":", color=CARD["grid"], lw=0.7)
    ax_dp.axvline(0.0, color=CARD["title"], ls="--", lw=0.8)
    yp = np.arange(len(ibm_swept))[::-1]
    for yi, (cid, _) in zip(yp, ibm_swept):
        bs = ibm_gs_map[cid]["budget_sweep"]
        for off, fk, col, mk in [(+0.15, "10pct", CARD["blue"], "o"), (-0.15, "20pct", CARD["teal"], "s")]:
            st = bs[fk]["unlab_loo_vs_corr"]
            m, (lo, hi) = st["advantage_pp"], st["ci95_pp"]
            ax_dp.errorbar([m], [yi + off], xerr=[[max(0.0, m - lo)], [max(0.0, hi - m)]], fmt=mk, color=col, ms=3.2, lw=1.0, capsize=0,
                           label=fk.replace("pct", "%") if yi == 4 else None)
    ax_dp.legend(ncol=2, frameon=False, fontsize=7, loc="lower center", bbox_to_anchor=(.5, .97))
    ax_dp.set_yticks(yp)
    ax_dp.set_yticklabels([t for _, t in ibm_swept], fontsize=7.2)
    ax_dp.set_xlabel("LOO minus probability gain (pp; paired 95% CI)", fontsize=7.2)

    ax_dm = fig.add_axes([0.675, 0.048, 0.280, 0.075], zorder=2)
    _style_card_axes(ax_dm)
    ax_dm.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.7)
    for key, label, color, style in rankings:
        mass = [np.mean([ibm_gs_map[cid]["budget_sweep"][fk][key]["mean_sum_pe"]
                         for cid, _ in ibm_swept]) for fk in f_keys]
        ax_dm.plot(xf, mass, style, color=CARD[color], lw=1.2, ms=2.6)
    ax_dm.set_xticks([10, 50, 100])
    ax_dm.set_xlabel("Edges retained (%)", fontsize=7.2)
    ax_dm.set_ylabel(r"Mean $\sum p_e$", fontsize=7.2)

    _save(fig, out_dir, stem)


BUILDERS = {
    "S1": build_figS1,
    "S2": build_figS2,
    "S3": build_figS3,
    "S4": build_figS4,
    "S5": build_figS5,
    "S6": build_figS6,
    "S7": build_figS7,
    "S8": build_figS8,
    "S9": build_figS9,
    "S10": build_figS10,
    "S11": build_figS11,
    "S12": build_figS12,
    "S13": build_figS13,
}


def _revised_builders():
    """Keep printed numbers independent of historical TeX asset filenames."""
    if __package__:
        from . import plot_theorem3
    else:
        import plot_theorem3

    # Insert the three plots implemented in plot_theorem3 in caption order.
    new = {5: plot_theorem3.build_figS5_controls, 7: plot_theorem3.build_figS7_exact,
           16: plot_theorem3.build_figS16_companions}
    renamed = {
        "S3": partial(BUILDERS["S3"], stem="figS14_noisy_and_correlated_theory"),
        "S4": partial(BUILDERS["S4"], stem="figS15_circuit_and_spatial_transition"),
        "S5": partial(BUILDERS["S5"], stem="figS3_calibration_reliability"),
        "S6": partial(BUILDERS["S6"], stem="figS4_threshold_robustness"),
        "S7": partial(BUILDERS["S7"], stem="figS5_geometry_and_suppression"),
        "S8": partial(BUILDERS["S8"], stem="figS6_matched_memory_models"),
        "S11": partial(BUILDERS["S11"], stem="figS16_hardware_readout_and_geometry"),
        "S12": partial(BUILDERS["S12"], stem="fig5_hardware_transfer"),
        "S13": partial(BUILDERS["S13"], stem="figS11_cross_hardware_characterization"),
    }
    original = iter((BUILDERS | renamed).values())
    return {f"S{i}": new[i] if i in new else next(original) for i in range(1, 17)}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--results-dir", type=Path, default=DEFAULT_RESULTS_DIR)
    parser.add_argument("--out-dir", type=Path)
    parser.add_argument("--latex-names", action="store_true",
                        help="Use filenames from main.tex instead of caption numbers.")
    edition = parser.add_mutually_exclusive_group()
    edition.add_argument("--revised", action="store_true", help=argparse.SUPPRESS)
    edition.add_argument("--archive", action="store_true", help="Include the standalone IBM plot and use the earlier S7.")
    builders = _revised_builders()
    parser.add_argument("--figures", nargs="+", choices=builders)
    args = parser.parse_args()
    if args.archive:
        if __package__:
            from .plot_theorem3 import build_figS7_archive
        else:
            from plot_theorem3 import build_figS7_archive
        builders["S7"] = build_figS7_archive
    if args.figures is None:
        args.figures = [key for key in builders if args.archive or key != "S16"]
    out_dir = args.out_dir or (DEFAULT_OUT_DIR / "revised" if args.revised else DEFAULT_OUT_DIR)
    if out_dir.resolve().is_relative_to((ROOT / "figures").resolve()):
        parser.error("Choose a directory outside figures/")
    out_dir.mkdir(parents=True, exist_ok=True)
    paper = json.loads((ROOT / "manuscript/paper.json").read_text(encoding="utf-8"))
    by_number = {paper["labels"][key]["number"]: item for key, item in paper["figures"].items()}
    for fid in args.figures:
        # The standalone IBM panels are an optional export of Figure 3e–f.
        item = ({"latex_file": "figS_companion_chains.pdf", "file": "figS16_companion_chains.pdf"}
                if fid == "S16" else by_number[fid])
        filename = Path(item["latex_file"]).name
        target = out_dir / (filename if args.latex_names or args.revised else Path(item["file"]).name)
        with TemporaryDirectory() as tmp:
            builders[fid](args.results_dir, Path(tmp))
            if [f.name for f in Path(tmp).iterdir()] != [filename]:
                raise ValueError(f"Expected {filename} for {fid}")
            shutil.copyfile(Path(tmp) / filename, target)
        print(f"Generated supplementary Figure {fid} -> {target}")


if __name__ == "__main__":
    main()
