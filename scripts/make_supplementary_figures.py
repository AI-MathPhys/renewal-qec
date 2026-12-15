#!/usr/bin/env python3
"""Generate all fourteen supplementary manuscript figures directly from ``results/*.json``
and ``renewal_qec.exact``.

Figures produced:
  - ``figS1_recurrence_switching.pdf``
  - ``figS2_css_verification.pdf``
  - ``figS3_calibration_reliability.pdf``
  - ``figS4_threshold_robustness.pdf``
  - ``figS5_geometry_and_suppression.pdf``
  - ``figS6_matched_memory_models.pdf``
  - ``figS7_geometry_and_inference_schedule.pdf``
  - ``figS8_latent_memory_and_detector_correlations.pdf``
  - ``figS9_calibration_reliability_and_robustness.pdf``
  - ``figS10_calibration_cost_and_risk_bounds.pdf``
  - ``figS11_cross_hardware_characterization.pdf``
  - ``figS12_hardware_transfer.pdf``
  - ``figS13_experimental_robustness.pdf``
  - ``figS14_noisy_and_correlated_theory.pdf``
"""

from __future__ import annotations

import argparse
from collections import Counter
import json
from pathlib import Path

import matplotlib as mpl

mpl.use("Agg")
import matplotlib.patches as mpatches
import matplotlib.pyplot as plt
import numpy as np
from scipy.special import expit
from scipy.stats import spearmanr

import renewal_qec as rq

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_RESULTS_DIR = ROOT / "results"
DEFAULT_OUT_DIR = ROOT / "figures"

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
    gen = json.loads((results_dir / "general_theory_and_calibration.json").read_text())
    part_a = gen["part_a_refractory_dw"]

    fig, axes = plt.subplots(1, 3, figsize=(7.25, 2.55), gridspec_kw={"wspace": 0.36})

    # Panel a: Exact two-round switching boundary u_*(p; 3, 1)
    ax_a = axes[0]
    despine(ax_a)
    ps = np.linspace(0.01, 0.45, 120)
    us = np.array([rq.general_d_weight_w_threshold(float(p), 3, 1) for p in ps])
    ax_a.fill_between(ps, 0.0, us, color="#FADBD8", alpha=0.55, label="Flips to $X_L$")
    ax_a.fill_between(ps, us, ps, color="#D4E6F1", alpha=0.55, label="Stays $I$")
    ax_a.plot(ps, us, "-", color=PALETTE["navy"], lw=1.6, label=r"$u_*(p; 3, 1)$")
    ax_a.plot(ps, ps, ":", color="#555555", lw=1.0, label="i.i.d. ($u=p$)")
    ax_a.scatter([1 / 3, 1 / 3], [0.25, 1 / 3], color=[PALETTE["red"], PALETTE["teal"]], s=26, zorder=5)
    ax_a.set_xlabel("Stationary fault rate $p$")
    ax_a.set_ylabel("Immediate return $u = r_1$")
    ax_a.set_xlim(0.0, 0.46)
    ax_a.set_ylim(0.0, 0.46)
    ax_a.legend(frameon=False, loc="upper left", fontsize=6.1)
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
            (0.0001, r"$p=10^{-4}$", PALETTE["orange"], "^"),
        ]:
            vals = []
            for d in ds:
                w = "1" if mode == "w1" else str((d - 1) // 2)
                row = next(r for r in part_a[str(d)][w] if abs(r["p"] - pv) < 1e-9)
                vals.append(row["ratio_to_p"])
            ax.semilogy(ds, vals, f"-{mk}", color=col, lw=1.4, ms=3.8, label=lbl)
        ax.axhline(1.0, color="#666666", ls=":", lw=0.8)
        ax.set_xticks(ds)
        ax.set_xlabel("Odd distance $d$")
        ax.set_ylabel(r"$u_*(p; d, w) / p$")
        ax.legend(frameon=False, loc="lower left", fontsize=6.1)
        set_panel_title(ax, letter, title)

    _save(fig, out_dir, "figS1_recurrence_switching")


def build_figS2(results_dir: Path, out_dir: Path) -> None:
    """Supplementary Fig. S2: 199-sector single- and multi-logical CSS verification audit."""
    aud = json.loads((results_dir / "validation_css_burst_bootstrap.json").read_text())["part1_css_audit"]
    ml = json.loads((results_dir / "multilogical_css_qldpc.json").read_text())

    fig, axes = plt.subplots(1, 3, figsize=(7.25, 2.65), gridspec_kw={"wspace": 0.35})

    # Panel a: (n, k, d_X) sector coverage across all 199 sectors
    ax_a = axes[0]
    despine(ax_a)
    pts: list[tuple[int, int, int]] = []
    for c in aud["standard_codes"]:
        pts.append((c["n"], c["k"], c["d_x"]))
    for n, dx in zip(aud["random_n_samples"], aud["random_dx_samples"]):
        pts.append((int(n), 1, int(dx)))
    for c in ml["standard_codes"] + ml["random_codes"]:
        pts.append((int(c["n"]), int(c["k"]), int(c["d_x"])))
    counts = Counter(pts)
    d_cols = {3: PALETTE["blue"], 5: PALETTE["teal"], 7: PALETTE["orange"]}
    d_off = {3: -0.22, 5: 0.0, 7: 0.22}
    for dx in (3, 5, 7):
        sub = [(n, k, cnt) for (n, k, d), cnt in counts.items() if d == dx]
        if sub:
            ax_a.scatter(
                [n + d_off[dx] for n, _, _ in sub],
                [k for _, k, _ in sub],
                s=[14.0 + 7.5 * cnt for _, _, cnt in sub],
                color=d_cols[dx],
                alpha=0.78,
                edgecolors="white",
                lw=0.5,
                label=f"$d_X={dx}$ ({sum(cnt for _, _, cnt in sub)})",
            )
    ax_a.set_xscale("log")
    ax_a.set_yscale("log")
    ax_a.set_xlabel("Physical qubits $n$")
    ax_a.set_ylabel("Logical qubits $k$")
    ax_a.legend(frameon=False, loc="upper left", fontsize=6.2)
    set_panel_title(ax_a, "a", f"199 CSS sectors ({len(pts)} total)")

    # Panel b: Distribution of limiting v_* across all 199 sectors
    ax_b = axes[1]
    despine(ax_b)
    v_single = [round(c["v_star"], 4) for c in aud["standard_codes"]] + [round(v, 4) for v in aud["random_v_star_samples"]]
    v_multi = [round(c["v_star"], 4) for c in ml["standard_codes"] + ml["random_codes"]]
    cats = sorted(set(v_single) | set(v_multi))
    lbl_map = {0.2: "1/5", 0.25: "1/4", 0.3333: "1/3", 0.4: "2/5", 0.5: "1/2", 0.6667: "2/3"}
    xb = np.arange(len(cats))
    cs = [v_single.count(v) for v in cats]
    cm = [v_multi.count(v) for v in cats]
    ax_b.bar(xb, cs, width=0.62, color=PALETTE["blue"], label=f"Single ($k{{=}}1$, {len(v_single)})")
    ax_b.bar(xb, cm, width=0.62, bottom=cs, color=PALETTE["teal"], label=f"Multi ($k{{\\geq}}2$, {len(v_multi)})")
    ax_b.set_xticks(xb)
    ax_b.set_xticklabels([lbl_map.get(v, f"{v:.2f}") for v in cats], fontsize=7.0)
    ax_b.set_xlabel(r"Limiting threshold $v_*$")
    ax_b.set_ylabel("Sector count")
    ax_b.legend(frameon=False, loc="upper right", fontsize=6.0)
    set_panel_title(ax_b, "b", "Limiting $v_*$ distribution")

    # Panel c: Max |dv| exact full-trajectory deviation
    ax_c = axes[2]
    despine(ax_c)
    s_ml = ml["summary"]
    xc = np.arange(3)
    y_sing = [aud["max_abs_err_K2_p1e4"], aud["max_abs_err_K3_p1e4"], aud["max_abs_err_K2_p1e3"]]
    y_mult = [s_ml["overall_exact_max_abs_diff_p1e4"], max(s_ml["standard_max_abs_diff_K3_p1e4"], s_ml["random_max_abs_diff_K3_p1e4"]), s_ml["random_max_abs_diff_K2_p1e3"]]
    w = 0.34
    ax_c.bar(xc - w / 2, y_sing, width=w, color=PALETTE["blue"], label="Single-logical")
    ax_c.bar(xc + w / 2, y_mult, width=w, color=PALETTE["teal"], label="Multi-logical")
    ax_c.set_yscale("log")
    ax_c.set_xticks(xc)
    ax_c.set_xticklabels(["$K{=}2$\n$p{=}10^{-4}$", "$K{=}3$\n$p{=}10^{-4}$", "$K{=}2$\n$p{=}10^{-3}$"], fontsize=6.9)
    ax_c.set_ylabel(r"Max $|\Delta v|$ vs. $v_*$")
    ax_c.legend(frameon=False, loc="upper left", fontsize=6.1)
    set_panel_title(ax_c, "c", "Exact interior-sum check")

    _save(fig, out_dir, "figS2_css_verification")


def build_figS3(results_dir: Path, out_dir: Path) -> None:
    """Supplementary Fig. S3: 600-trial 64-bin MLE boundary error, r1=0 fraction, Wald coverage, and interior CRLB."""
    p4 = json.loads((results_dir / "validation_css_burst_bootstrap.json").read_text())["part4_mle_boundary_audit"]
    emp = p4["empirical_600trials"]
    sens = p4["interior_r1_crlb_sensitivity"]

    fig, axes = plt.subplots(2, 2, figsize=(7.10, 4.95), gridspec_kw={"wspace": 0.32, "hspace": 0.40})

    # Panel a: Constrained vs unconstrained sign-decision error with CP 95% CIs
    ax_a = axes[0, 0]
    despine(ax_a)
    for lname, lbl, c_con, c_unc in [
        ("law_a", "Law A", PALETTE["navy"], PALETTE["sky"]),
        ("law_b", "Law B", PALETTE["red"], PALETTE["orange"]),
    ]:
        rows = emp[lname]
        ns = np.array([r["N"] for r in rows], dtype=float)
        yc = np.array([100 * r["err_con"] for r in rows])
        yu = np.array([100 * r["err_unc"] for r in rows])
        ec_lo = yc - np.array([100 * r["err_con_cp95"][0] for r in rows])
        ec_hi = np.array([100 * r["err_con_cp95"][1] for r in rows]) - yc
        ax_a.errorbar(ns, yc, yerr=[ec_lo, ec_hi], fmt="-o", color=c_con, lw=1.4, ms=3.5, capsize=1.8, label=f"{lbl} con.")
        ax_a.plot(ns, yu, "--s", color=c_unc, lw=1.2, ms=3.0, alpha=0.85, label=f"{lbl} unc.")
    ax_a.set_xscale("log")
    ax_a.axhline(5.0, color="#444444", ls=":", lw=0.85)
    ax_a.set_xlabel("Calibration shots $N$")
    ax_a.set_ylabel("Sign-decision error (%)")
    ax_a.legend(frameon=False, loc="upper right", fontsize=6.2)
    set_panel_title(ax_a, "a", "600-trial 64-bin MLE error")

    # Panel b: Boundary r1 = 0 hit fraction
    ax_b = axes[0, 1]
    despine(ax_b)
    for lname, lbl, col, mk in [("law_a", "Law A", PALETTE["navy"], "o"), ("law_b", "Law B", PALETTE["red"], "s")]:
        rows = emp[lname]
        ax_b.semilogx([r["N"] for r in rows], [100 * r["frac_r1_at_boundary"] for r in rows], f"-{mk}", color=col, lw=1.4, ms=3.8, label=lbl)
    ax_b.axhline(50.0, color="#555555", ls=":", lw=0.9)
    ax_b.set_xlabel("Calibration shots $N$")
    ax_b.set_ylabel(r"Fraction at $\hat r_1 = 0$ (%)")
    ax_b.set_ylim(35, 65)
    ax_b.legend(frameon=False, loc="upper right", fontsize=6.6)
    set_panel_title(ax_b, "b", "Boundary pile-up fraction")

    # Panel c: Empirical 95% Wald coverage
    ax_c = axes[1, 0]
    despine(ax_c)
    for lname, lbl, c_con, c_unc in [
        ("law_a", "Law A", PALETTE["navy"], PALETTE["sky"]),
        ("law_b", "Law B", PALETTE["red"], PALETTE["orange"]),
    ]:
        rows = emp[lname]
        ns = [r["N"] for r in rows]
        ax_c.semilogx(ns, [100 * r["wald95_cov_con"] for r in rows], "-o", color=c_con, lw=1.4, ms=3.5, label=f"{lbl} con.")
        ax_c.semilogx(ns, [100 * r["wald95_cov_unc"] for r in rows], "--s", color=c_unc, lw=1.2, ms=3.0, label=f"{lbl} unc.")
    ax_c.axhline(95.0, color="#444444", ls=":", lw=0.9)
    ax_c.set_xlabel("Calibration shots $N$")
    ax_c.set_ylabel("Empirical 95% Wald coverage (%)")
    ax_c.set_ylim(82, 100)
    ax_c.legend(frameon=False, loc="lower right", fontsize=6.2, ncol=2)
    set_panel_title(ax_c, "c", "Empirical Wald coverage")

    # Panel d: Local Fisher-information 5% sign-error shot scale at r1 in {0, 0.005, 0.020}
    ax_d = axes[1, 1]
    despine(ax_d)
    r1_keys = ["r1_0.000", "r1_0.005", "r1_0.020"]
    xd = np.arange(len(r1_keys))
    w = 0.34
    va = [sens["law_a"][k]["n_5pct_crlb"] for k in r1_keys]
    vb = [sens["law_b"][k]["n_5pct_crlb"] for k in r1_keys]
    ax_d.bar(xd - w / 2, va, width=w, color=PALETTE["navy"], label="Law A")
    ax_d.bar(xd + w / 2, vb, width=w, color=PALETTE["red"], label="Law B")
    for xi, a_v, b_v in zip(xd, va, vb):
        ax_d.text(xi - w / 2, a_v + 12, str(a_v), ha="center", va="bottom", fontsize=6.6, color=PALETTE["navy"])
        ax_d.text(xi + w / 2, b_v + 12, str(b_v), ha="center", va="bottom", fontsize=6.6, color=PALETTE["red"])
    ax_d.set_xticks(xd)
    ax_d.set_xticklabels(["$r_1=0$", "$r_1=0.005$", "$r_1=0.020$"], fontsize=7.5)
    ax_d.set_ylabel("Local Fisher $N_{5\\%}$ (shots)")
    ax_d.set_ylim(0, max(max(va), max(vb)) * 1.18)
    ax_d.legend(frameon=False, loc="upper center", fontsize=6.6)
    set_panel_title(ax_d, "d", "Interior $r_1$ CRLB sensitivity")

    _save(fig, out_dir, "figS3_calibration_reliability")


def build_figS4(results_dir: Path, out_dir: Path) -> None:
    """Supplementary Fig. S4: Scaling collapses and sensitivity across code distances and fitting models."""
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
        rv = fss_d["regimes"][reg]["fss"]["ratio"]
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
        f_lq = rv["fss"]["ratio"]["d5_15"]
        f_pq_pt = rv["fss"]["full_renewal"]["d5_15"]["poly_quad"]["p_c"] / rv["fss"]["markov_1"]["d5_15"]["poly_quad"]["p_c"]
        f_ir_pt = rv["fss"]["full_renewal"]["d5_15"]["logistic_quad_irrel"]["p_c"] / rv["fss"]["markov_1"]["d5_15"]["logistic_quad_irrel"]["p_c"]
        l_un = rv["lambda_ratios"]["d5_15"]
        ax_d.errorbar([f_lq["pt"]], [3.0 + off], xerr=[[f_lq["pt"] - f_lq["ci95"][0]], [f_lq["ci95"][1] - f_lq["pt"]]],
                      fmt=mk, color=col, ms=4.3, lw=1.2, capsize=2.0)
        ax_d.scatter([f_pq_pt], [2.0 + off], marker=mk, facecolors="none", edgecolors=col, s=24, lw=1.15)
        ax_d.errorbar([l_un["unweighted_pt"]], [1.0 + off],
                      xerr=[[l_un["unweighted_pt"] - l_un["unweighted_ci95"][0]], [l_un["unweighted_ci95"][1] - l_un["unweighted_pt"]]],
                      fmt=mk, color=col, ms=4.3, lw=1.2, capsize=2.0)
        ax_d.scatter([f_ir_pt], [0.0 + off], marker=mk, facecolors="none", edgecolors=col, s=24, lw=1.15)
    ax_d.set_yticks(yd)
    ax_d.set_yticklabels(methods, fontsize=7.6)
    ax_d.set_xlabel("Full / Markov-1 crossover ratio", fontsize=8.1)
    ax_d.set_xlim(0.92, 2.55)
    ax_d.set_ylim(-0.45, 3.55)
    fig.text(0.750, 0.048, "Open symbols: point estimates only", ha="center", fontsize=7.4, color=CARD["subtitle"])
    fig.text(0.750, 0.028, "All fits: distances 5\u201315", ha="center", fontsize=7.4, color=CARD["subtitle"])

    _save(fig, out_dir, "figS4_threshold_robustness")


def build_figS5(results_dir: Path, out_dir: Path) -> None:
    """Supplementary Fig. S5: All 4 layout/basis combinations (a-d) and 36-cell Lambda heatmaps (e, f)."""
    sp = json.loads((results_dir / "scaling_phase_diagram.json").read_text())["sweep_d_all_4_layouts_p040"]
    ph = json.loads((results_dir / "threshold_fss_validation.json").read_text())["phase_diagram_bootstrap"]

    fig = plt.figure(figsize=(7.25, 5.15))
    gs = fig.add_gridspec(2, 4, hspace=0.45, wspace=0.35, height_ratios=[1.0, 1.15])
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
        ax.text(0.05, 0.94, f"$\\Lambda_{{M1}}={lm1:.2f}$\n$\\Lambda_{{\\mathrm{{full}}}}={lfu:.2f}$",
                transform=ax.transAxes, va="top", fontsize=6.0, color=PALETTE["navy"])
        ax.set_xticks(ds)
        ax.set_xlabel("$d$")
        if idx == 0:
            ax.set_ylabel("Logical error (%)")
        set_panel_title(ax, letter, title, size=8.2)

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
                ax.text(pi, vi, f"{val:.2f}{star}", ha="center", va="center", fontsize=6.4, color="#111111")
        ax.imshow(mat, origin="lower", aspect="auto", cmap="RdBu", vmin=-0.65, vmax=0.65)
        ax.set_xticks(np.arange(len(p_grid)))
        ax.set_xticklabels([f"{100*p:.1f}" for p in p_grid], fontsize=7.0)
        ax.set_yticks(np.arange(len(v_grid)))
        ax.set_yticklabels([f"{v:.2f}" for v in v_grid], fontsize=7.0)
        ax.set_xlabel("Stationary fault rate $p$ (%)")
        ax.set_ylabel("Lag-2 return prob. $v$")
        set_panel_title(ax, letter, title)

    _save(fig, out_dir, "figS5_geometry_and_suppression")


def build_figS6(results_dir: Path, out_dir: Path) -> None:
    """Supplementary Fig. S6: Expanded 19-condition matched replay (48,640 circuits, Bonferroni-3 CIs)."""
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
    ax_a.set_xlabel("Code distance $d$ (nominal Coupled X)")
    ax_a.set_ylabel("Logical error rate (%)")
    ax_a.legend(frameon=False, loc="upper right", ncol=2, fontsize=7.0)
    set_panel_title(ax_a, "a", "Matched two-pass inference: memory on vs. off")

    labels = [
        f"d{exp[k]['distance']} {'Sh.' if exp[k]['layout']=='shared' else 'In.'} {exp[k]['basis']} ({exp[k]['profile'][:3]})"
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

    _save(fig, out_dir, "figS6_matched_memory_models")


def build_figS7(results_dir: Path, out_dir: Path) -> None:
    """Supplementary Fig. S7: Geometry & inference-schedule disaggregation across 276,480 archived circuits."""
    sc = json.loads((results_dir / "scaling_summary.json").read_text())
    exp = json.loads((results_dir / "expanded_replay_summary.json").read_text())["conditions"]
    cells = sc["cells"]

    fig, axes = plt.subplots(2, 2, figsize=(7.20, 5.10), gridspec_kw={"wspace": 0.34, "hspace": 0.42})

    # Panel a: Illustrative d=5 horizontal coupled pair geometry
    ax_a = axes[0, 0]
    ax_a.set_xlim(-0.6, 4.6)
    ax_a.set_ylim(-0.6, 4.6)
    ax_a.axis("off")
    for r in range(5):
        for c in range(5):
            ax_a.add_patch(mpatches.Circle((c, r), 0.16, facecolor="#EBF5FB", edgecolor=PALETTE["navy"], lw=1.0))
        for c in (0, 2):
            ax_a.add_patch(mpatches.FancyBboxPatch((c - 0.25, r - 0.25), 1.50, 0.50, boxstyle="round,pad=0.04",
                                                   facecolor="#FADBD8", edgecolor=PALETTE["red"], alpha=0.45, lw=1.0))
    ax_a.annotate("", xy=(4.3, 4.42), xytext=(-0.3, 4.42), arrowprops={"arrowstyle": "<->", "color": PALETTE["blue"], "lw": 1.4})
    ax_a.text(2.0, 4.52, "X-logical (parallel: 3 pairs)", ha="center", va="bottom", fontsize=6.5, color=PALETTE["blue"], fontweight="bold")
    ax_a.annotate("", xy=(4.42, 4.3), xytext=(4.42, -0.3), arrowprops={"arrowstyle": "<->", "color": PALETTE["teal"], "lw": 1.4})
    ax_a.text(4.52, 2.0, "Z-logical (perp.: 5 pairs)", ha="left", va="center", rotation=90, fontsize=6.3, color=PALETTE["teal"], fontweight="bold")
    set_panel_title(ax_a, "a", "Coupled pair geometry ($d{=}5$)")

    # Panel b: 36-cell archived HMM - Renewal contrasts
    ax_b = axes[0, 1]
    despine(ax_b)
    cell_keys = sorted(cells.keys())
    diffs = [100.0 * (cells[k]["hmm_errors"] - cells[k]["renewal_errors"]) / cells[k]["n"] for k in cell_keys]
    cols = [PALETTE["orange"] if "_shared_x_" in k else PALETTE["blue"] for k in cell_keys]
    ax_b.bar(np.arange(len(cell_keys)), diffs, color=cols, width=0.78)
    ax_b.axhline(0.0, color="#333333", lw=0.8)
    ax_b.set_xlabel("36 archived cells (276,480 circuits)")
    ax_b.set_ylabel("Archived HMM $-$ Renewal (pp)")
    set_panel_title(ax_b, "b", "All 36 cells (Coupled X in orange)")

    # Panel c: Mean contrasts across 3 noise profiles by distance & layout
    ax_c = axes[1, 0]
    despine(ax_c)
    ds = [7, 11, 15]
    for grp, lbl, col, mk in [
        ("independent_z", "Indep. Z", PALETTE["sky"], "o"),
        ("independent_x", "Indep. X", PALETTE["blue"], "s"),
        ("shared_z", "Coupled Z", PALETTE["teal"], "^"),
        ("shared_x", "Coupled X", PALETTE["orange"], "D"),
    ]:
        ys = []
        for d in ds:
            vals = [
                100.0 * (cells[f"d{d:02d}_{grp}_{pr}"]["hmm_errors"] - cells[f"d{d:02d}_{grp}_{pr}"]["renewal_errors"])
                / cells[f"d{d:02d}_{grp}_{pr}"]["n"]
                for pr in ("matched", "regime", "row_burst")
            ]
            ys.append(float(np.mean(vals)))
        ax_c.plot(ds, ys, f"-{mk}", color=col, lw=1.5, ms=4.5, label=lbl)
    ax_c.axhline(0.0, color="#444444", ls=":", lw=0.85)
    ax_c.set_xticks(ds)
    ax_c.set_xlabel("Code distance $d$")
    ax_c.set_ylabel("Mean HMM $-$ Renewal (pp)")
    ax_c.legend(frameon=False, loc="upper left", fontsize=6.4)
    set_panel_title(ax_c, "c", "Profile-mean contrast by layout")

    # Panel d: Schedule gap (Archived 4-pass HMM - 2-pass HMM) vs Matched (HMM - Renewal)
    ax_d = axes[1, 1]
    despine(ax_d)
    xd = np.arange(len(ds))
    w = 0.34
    arch_gap = [exp[f"d{d:02d}_shared_x_matched"]["contrasts"]["archived_hmm_minus_hmm"]["ci_bonf3"] for d in ds]
    match_gap = [exp[f"d{d:02d}_shared_x_matched"]["contrasts"]["hmm_minus_renewal"]["ci_bonf3"] for d in ds]
    ax_d.bar(xd - w / 2, [c["mean_pp"] for c in arch_gap], width=w, color=PALETTE["orange"],
             yerr=[[c["mean_pp"] - c["lo_pp"] for c in arch_gap], [c["hi_pp"] - c["mean_pp"] for c in arch_gap]],
             capsize=2.0, label="4-pass $-$ 2-pass HMM")
    ax_d.bar(xd + w / 2, [c["mean_pp"] for c in match_gap], width=w, color=PALETTE["navy"],
             yerr=[[c["mean_pp"] - c["lo_pp"] for c in match_gap], [c["hi_pp"] - c["mean_pp"] for c in match_gap]],
             capsize=2.0, label="Matched HMM $-$ Ren.")
    ax_d.axhline(0.0, color="#444444", ls=":", lw=0.85)
    ax_d.set_xticks(xd)
    ax_d.set_xticklabels([f"$d={d}$" for d in ds])
    ax_d.set_ylabel("Paired contrast (pp, Bonf.-3)")
    ax_d.legend(frameon=False, loc="upper left", fontsize=6.4)
    set_panel_title(ax_d, "d", "Schedule artifact vs. matched models")

    _save(fig, out_dir, "figS7_geometry_and_inference_schedule")


def build_figS8(results_dir: Path, out_dir: Path) -> None:
    """Supplementary Fig. S8: Latent burst HMM, fault-to-detector L2 mapping, and d=5..11 burst decoding."""
    ex_b = json.loads((results_dir / "exact_bayes_d3_validation.json").read_text())["part_b_detector_vs_fault_l2"]
    p2 = json.loads((results_dir / "validation_css_burst_bootstrap.json").read_text())["part2_hw_informed_burst"]["regimes"]
    r_keys = ["willow_mean_L2_004", "willow_max_L2_021", "elevated_L2_060", "strong_L2_120", "severe_L2_200"]

    fig, axes = plt.subplots(2, 2, figsize=(7.15, 5.05), gridspec_kw={"wspace": 0.34, "hspace": 0.42})

    # Panel a: 2-state Markov-modulated burst model schematic
    ax_a = axes[0, 0]
    ax_a.set_xlim(0, 10)
    ax_a.set_ylim(0, 5)
    ax_a.axis("off")
    ax_a.add_patch(mpatches.Circle((2.6, 2.7), 1.05, facecolor="#EBF5FB", edgecolor=PALETTE["navy"], lw=1.4))
    ax_a.text(2.6, 2.7, "Quiet $S=0$\n$p_0 \\approx 0.03$", ha="center", va="center", fontsize=7.2, color=PALETTE["navy"], fontweight="bold")
    ax_a.add_patch(mpatches.Circle((7.4, 2.7), 1.05, facecolor="#FADBD8", edgecolor=PALETTE["red"], lw=1.4))
    ax_a.text(7.4, 2.7, "Burst $S=1$\n$p_1 = 0.35$", ha="center", va="center", fontsize=7.2, color=PALETTE["red"], fontweight="bold")
    ax_a.annotate("", xy=(6.25, 3.15), xytext=(3.75, 3.15), arrowprops={"arrowstyle": "->", "color": "#333333", "lw": 1.2})
    ax_a.text(5.0, 3.45, "$a_{01}$", ha="center", fontsize=7.4)
    ax_a.annotate("", xy=(3.75, 2.25), xytext=(6.25, 2.25), arrowprops={"arrowstyle": "->", "color": "#333333", "lw": 1.2})
    ax_a.text(5.0, 1.85, "$a_{10}$", ha="center", fontsize=7.4)
    ax_a.text(5.0, 0.55, r"Fixed $\bar p = 0.045$, decay $\lambda = 1 - a_{01} - a_{10} = 0.72$", ha="center", fontsize=6.9, style="italic")
    set_panel_title(ax_a, "a", "Phenomenological 2-state burst model")

    # Panel b: Latent fault L2 vs observed detector L2 (d=5, T=11)
    ax_b = axes[0, 1]
    despine(ax_b)
    regs_b = ex_b["regimes"]
    fl2 = np.array([regs_b[k]["fault_L2"] for k in r_keys])
    dl2 = np.array([regs_b[k]["det_L2_mean"] for k in r_keys])
    dl2_lo = dl2 - np.array([regs_b[k]["det_L2_min"] for k in r_keys])
    dl2_hi = np.array([regs_b[k]["det_L2_max"] for k in r_keys]) - dl2
    ax_b.plot([0, 0.21], [0, 0.21], ":", color="#666666", lw=0.9, label="Equality")
    ax_b.errorbar(fl2, dl2, yerr=[dl2_lo, dl2_hi], fmt="-o", color=PALETTE["navy"], lw=1.4, ms=4.2, capsize=2.2, label="Simulated (site range)")
    ax_b.axhspan(0.002, 0.006, color=PALETTE["teal"], alpha=0.22, label="Willow mean range")
    ax_b.axhline(0.021, color=PALETTE["orange"], ls="--", lw=1.0, label="Willow max (0.021)")
    ax_b.set_xlabel("Latent fault lag-2 autocorr. $L_2$")
    ax_b.set_ylabel("Observed detector $L_2$")
    ax_b.legend(frameon=False, loc="upper left", fontsize=6.0)
    set_panel_title(ax_b, "b", "Fault-to-detector $L_2$ attenuation")

    # Panel c: d=11 logical error across priors
    ax_c = axes[1, 0]
    despine(ax_c)
    xc = np.arange(len(r_keys))
    ax_c.axvspan(-0.4, 1.35, color="#EAEDED", alpha=0.75, zorder=0)
    for ak, lbl, col, ls, mk in [
        ("independent_pct", "Independent", "#7F8C8D", ":", "x"),
        ("markov_1_pct", "Markov-1", PALETTE["red"], "-", "s"),
        ("markov_2_pct", "Markov-2", PALETTE["orange"], "--", "D"),
        ("full_hmm_pct", "Full 2-st. HMM", PALETTE["blue"], "-", "o"),
    ]:
        ys = [p2[k]["by_d"]["11"][ak] for k in r_keys]
        ax_c.plot(xc, ys, ls=ls, marker=mk, color=col, lw=1.45, ms=4.0, label=lbl)
    ax_c.set_xticks(xc)
    ax_c.set_xticklabels([f"{p2[k]['hmm_params']['r_lag2']:.3f}" for k in r_keys], fontsize=6.9)
    ax_c.set_xlabel("Latent fault $L_2$")
    ax_c.set_ylabel("Logical error (%) at $d=11$")
    ax_c.legend(frameon=False, loc="lower left", fontsize=6.2)
    set_panel_title(ax_c, "c", "Burst sweep logical error ($d{=}11$)")

    # Panel d: Full HMM gain over Markov-1 across d=5..11
    ax_d = axes[1, 1]
    despine(ax_d)
    ds = [5, 7, 9, 11]
    for rk, lbl, col, mk in [
        ("willow_max_L2_021", "$L_2=0.021$ (Willow max)", PALETTE["slate"], "^"),
        ("elevated_L2_060", "$L_2=0.060$ (elevated)", PALETTE["teal"], "o"),
        ("strong_L2_120", "$L_2=0.120$ (strong)", PALETTE["blue"], "s"),
        ("severe_L2_200", "$L_2=0.200$ (severe)", PALETTE["navy"], "D"),
    ]:
        ys = [p2[rk]["by_d"][str(d)]["m1_minus_full_pp"] for d in ds]
        ax_d.plot(ds, ys, f"-{mk}", color=col, lw=1.45, ms=4.2, label=lbl)
    ax_d.axhline(0.0, color="#444444", ls=":", lw=0.85)
    ax_d.set_xticks(ds)
    ax_d.set_xlabel("Code distance $d$")
    ax_d.set_ylabel(r"Full HMM gain vs. M1 (pp)")
    ax_d.legend(frameon=False, loc="upper left", fontsize=6.1)
    set_panel_title(ax_d, "d", "Distance scaling of multi-round burst gain")

    _save(fig, out_dir, "figS8_latent_memory_and_detector_correlations")


def build_figS9(results_dir: Path, out_dir: Path) -> None:
    """Supplementary Fig. S9: Calibration reliability, sensitivity, misspecification rescue (V0-V3), and V3 recovery."""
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
    """Supplementary Fig. S10: Known/joint nuisance calibration, KL lower bounds, and risk-matrix certification."""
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


def build_figS11(results_dir: Path, out_dir: Path) -> None:
    """Supplementary Fig. S11: Cross-hardware correlations, capacity-matched HMM forecasting, and prediction transfer."""
    xhw = json.loads((results_dir / "cross_hardware_validation.json").read_text())
    cond = json.loads((results_dir / "conditional_hardware_prediction.json").read_text())

    fig = plt.figure(figsize=(9.2, 6.0), facecolor="white")
    _draw_card(fig, 0.012, 0.514, 0.480, 0.470, "a", "Detector correlations by circuit family", header_h=0.050)
    _draw_card(fig, 0.508, 0.514, 0.480, 0.470, "b", "Held-out detector forecasting", header_h=0.050)
    _draw_card(fig, 0.012, 0.014, 0.480, 0.482, "c", "Calibration and fixed lag-2 gain", header_h=0.050)
    _draw_card(fig, 0.508, 0.014, 0.480, 0.482, "d", "Pooled and held-out prediction", header_h=0.050)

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
    ax_a = fig.add_axes([0.095, 0.665, 0.378, 0.228], zorder=2)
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
        ax_a.semilogy(xs_k, ys_k, ls=fls, marker=fmk, color=fcol, lw=1.25, ms=3.8, label=flbl)
    ax_a.set_xticks(lags)
    ax_a.set_yticks([0.001, 0.01, 0.1])
    ax_a.set_yticklabels(["0.001", "0.01", "0.1"], fontsize=7.6)
    ax_a.set_ylim(0.0006, 0.24)
    ax_a.set_xlabel("Physical lag $k$ (rounds)", fontsize=8.0)
    ax_a.set_ylabel(r"Mean $|r(k)|$", fontsize=8.0)
    ax_a.legend(loc="upper center", bbox_to_anchor=(0.46, -0.28), ncol=3, frameon=False,
                fontsize=7.0, handlelength=1.6, columnspacing=0.8, handletextpad=0.35)

    # Panel b: Held-out detector forecasting heatmap table (millinats per detector bit vs lag-1)
    ax_b = fig.add_axes([0.518, 0.526, 0.462, 0.398], zorder=2)
    ax_b.set_xlim(0.0, 10.0)
    ax_b.set_ylim(0.0, 10.6)
    ax_b.axis("off")
    ax_b.text(5.0, 10.15, "Log-loss reduction vs. lag 1 (millinats per detector bit)",
              ha="center", va="center", fontsize=7.7, color=CARD["subtitle"])
    ax_b.text(3.25, 9.40, "Renewal", ha="center", va="center", fontsize=7.7, fontweight="bold", color=CARD["title"])
    ax_b.text(5.15, 9.40, "Phase", ha="center", va="center", fontsize=7.7, fontweight="bold", color=CARD["title"])
    ax_b.text(8.05, 9.40, "HMM states", ha="center", va="center", fontsize=7.7, fontweight="bold", color=CARD["title"])
    ax_b.plot([2.65, 3.85], [9.02, 9.02], color=CARD["border"], lw=0.8)
    ax_b.plot([4.05, 6.25], [9.02, 9.02], color=CARD["border"], lw=0.8)
    ax_b.plot([6.45, 9.75], [9.02, 9.02], color=CARD["border"], lw=0.8)

    cols_b = [
        ("renewal_age", "Age", 3.25),
        ("phase2_lag1_markov", "Lag 1", 4.55),
        ("phase2_lag2_markov", "Lag 2", 5.75),
        ("hmm_k2", "2", 6.95),
        ("hmm_k4", "4", 8.10),
        ("hmm_k8", "8", 9.25),
    ]
    for _, clbl, xc in cols_b:
        ax_b.text(xc, 8.55, clbl, ha="center", va="center", fontsize=7.5, color=CARD["subtitle"])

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
    for grp_lbl, y1, y2 in [("IBM", 5.55, 7.90), ("Rigetti", 3.55, 4.95), ("Google", 0.62, 2.95)]:
        ax_b.plot([0.52, 0.52], [y1, y2], color=CARD["border"], lw=0.8)
        ax_b.text(0.22, 0.5 * (y1 + y2), grp_lbl, ha="center", va="center", rotation=90, fontsize=7.2, color=CARD["subtitle"])
    for rlbl, cid, yr in rows_b:
        ax_b.text(2.48, yr, rlbl, ha="right", va="center", fontsize=7.6, color=CARD["title"])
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
            ax_b.text(xc, yr, f"{val_fmt:.2f}".replace("-", "\u2212"), ha="center", va="center", fontsize=7.5,
                      fontweight="bold" if mk == best_mk else "normal", color=tc)

    # Panel c: Calibration indicators vs fixed lag-2 gain (46 conditions)
    ax_c1 = fig.add_axes([0.075, 0.132, 0.180, 0.268], zorder=2)
    ax_c2 = fig.add_axes([0.292, 0.132, 0.180, 0.268], zorder=2)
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
            ax_s.scatter([xv], [yv], marker=fmk, color=fcol, edgecolor="white", lw=0.4, s=26, zorder=3)
        ax_s.text(0.06, 0.90, f"$\\rho = {rho:.2f}$", transform=ax_s.transAxes, fontsize=8.1, color=CARD["subtitle"])
        ax_s.set_xlabel(xlbl, fontsize=7.9)
        ax_s.set_ylim(-1.12, 1.85)
        if show_y:
            ax_s.set_ylabel("Logical gain (pp)", fontsize=8.0)
            ax_s.set_xticks([0.0, 0.05, 0.1])
            ax_s.set_xticklabels(["0", "0.05", "0.1"])
        else:
            ax_s.set_yticklabels([])
            ax_s.set_xticks([0.0, 0.2, 0.4, 0.6])
            ax_s.set_xticklabels(["0", "0.2", "0.4", "0.6"])
    fig.text(0.252, 0.042, "46 conditions, symbols as in a", ha="center", fontsize=7.5, color=CARD["subtitle"])

    # Panel d: Pooled, Vendor-demeaned, Hold out device, Hold out family bars (fixed lag 2 + retrospective best dashes)
    ax_d = fig.add_axes([0.578, 0.105, 0.392, 0.232], zorder=2)
    _style_card_axes(ax_d)
    ax_d.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.75)
    ind_specs = [
        ("predictive_logloss_gain", "Held-out\nlog-loss gain"),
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
        vals_l2 = [
            p_l2,
            vd[ik]["spearman_rho_fixed_lag2"],
            lopo_l2[f"univariate_{ik}"]["oof_spearman_rho"],
            locfo_l2[f"univariate_{ik}"]["oof_spearman_rho"],
        ]
        vals_be = [
            p_be,
            vd[ik]["spearman_rho_best_ext"],
            lopo_be[f"univariate_{ik}"]["oof_spearman_rho"],
            locfo_be[f"univariate_{ik}"]["oof_spearman_rho"],
        ]
        for bi in range(4):
            xb = ii + (bi - 1.5) * bw
            ax_d.bar([xb], [vals_l2[bi]], width=bw * 0.92, color=cols_d[bi], zorder=2)
            ax_d.plot([xb - bw * 0.42, xb + bw * 0.42], [vals_be[bi], vals_be[bi]], "-", color=CARD["title"], lw=1.45, zorder=4)
    ax_d.set_xticks(np.arange(len(ind_specs)))
    ax_d.set_xticklabels([lbl for _, lbl in ind_specs], fontsize=7.3)
    ax_d.set_ylabel(r"Spearman $\rho$", fontsize=8.0)
    ax_d.set_ylim(0.0, 0.88)
    ax_d.set_yticks([0.0, 0.2, 0.4, 0.6, 0.8])
    fig.text(0.522, 0.402, "\u25a0 Pooled", fontsize=7.5, color="#8CA3BA", fontweight="bold")
    fig.text(0.522, 0.368, "\u25a0 Vendor-demeaned", fontsize=7.5, color=CARD["amber"], fontweight="bold")
    fig.text(0.680, 0.402, "\u25a0 Hold out device", fontsize=7.5, color=CARD["blue"], fontweight="bold")
    fig.text(0.680, 0.368, "\u25a0 Hold out family", fontsize=7.5, color=CARD["teal"], fontweight="bold")
    fig.text(0.832, 0.402, "Bars for fixed lag 2", fontsize=7.4, color=CARD["title"])
    fig.text(0.832, 0.368, "\u2014 Retrospective best", fontsize=7.4, color=CARD["title"])

    _save(fig, out_dir, "figS11_cross_hardware_characterization")


def build_figS12(results_dir: Path, out_dir: Path) -> None:
    """Supplementary Fig. S12: Detailed Google Willow correlation taxonomy, repetition/surface-code transfer, and 2x2 factorial."""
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

    # Panel b: Detector log-loss gain (lag-1 vs full elapsed age)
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

    # Panel c: Pooled 2024 & 2026 Willow block-bootstrap contrasts
    ax_c = fig.add_subplot(gs[1, 0])
    despine(ax_c)
    b24, b26 = p3["boot_2024"], p3["boot_2026"]
    entries_c = [
        ("2024 all 12: lag 2\u20133", b24["all_12_300k"]["lag23_corr_b500"], PALETTE["red"], "^"),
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

    _save(fig, out_dir, "figS12_hardware_transfer")


def build_figS13(results_dir: Path, out_dir: Path) -> None:
    """Supplementary Fig. S13: Experimental Willow robustness, repetition-code ablations, and block sensitivity."""
    ext_hw = json.loads((results_dir / "extended_hardware_summary.json").read_text())
    p3 = json.loads((results_dir / "validation_css_burst_bootstrap.json").read_text())["part3_hardware_bootstrap_factorial"]

    fig = plt.figure(figsize=(7.25, 6.90))
    gs = fig.add_gridspec(3, 2, wspace=0.38, hspace=0.48)

    # Panel a: Residual detector log-loss gain beyond lag-1 in 4 Willow 2024 memories
    ax_a = fig.add_subplot(gs[0, 0])
    despine(ax_a)
    wsc = ext_hw["willow_surface_code"]
    wkeys = [("d5_at_q6_5_Z_r50", "d5 Z"), ("d5_at_q6_5_X_r50", "d5 X"), ("d7_at_q6_7_Z_r70", "d7 Z"), ("d7_at_q6_7_X_r70", "d7 X")]
    xa = np.arange(len(wkeys))
    vals_a = [1e6 * wsc[k]["forecast"]["residual_lag2plus_nats"] for k, _ in wkeys]
    lo_a = [vals_a[i] - 1e6 * wsc[k]["forecast"]["residual_lag2plus_ci95"][0] for i, (k, _) in enumerate(wkeys)]
    hi_a = [1e6 * wsc[k]["forecast"]["residual_lag2plus_ci95"][1] - vals_a[i] for i, (k, _) in enumerate(wkeys)]
    ax_a.axhline(0.0, color="#444444", ls="--", lw=0.85)
    ax_a.errorbar(xa, vals_a, yerr=[lo_a, hi_a], fmt="o", color=PALETTE["navy"], ms=4.5, capsize=2.2)
    ax_a.set_xticks(xa)
    ax_a.set_xticklabels([lbl for _, lbl in wkeys])
    ax_a.set_ylabel(r"Residual lag-$\geq 2$ gain ($\times 10^{-6}$ nats)")
    set_panel_title(ax_a, "a", "Willow residual log-loss beyond lag-1")

    # Panel b: Repetition-code 7-arm edge-reweighting ablation (rescued vs spoiled)
    ax_b = fig.add_subplot(gs[0, 1])
    despine(ax_b)
    abl = ext_hw["repetition_d29"]["ablations_rightmost_d5_8192"]
    arms_b = [k for k in abl if k != "static"]
    yb = np.arange(len(arms_b))[::-1]
    ax_b.barh(yb + 0.17, [abl[k]["rescued"] for k in arms_b], height=0.32, color=PALETTE["teal"], label="Rescued")
    ax_b.barh(yb - 0.17, [abl[k]["spoiled"] for k in arms_b], height=0.32, color=PALETTE["red"], label="Spoiled")
    ax_b.set_yticks(yb)
    ax_b.set_yticklabels([k.replace("_", " ") for k in arms_b], fontsize=5.9)
    ax_b.set_xlabel("Discordant shots (out of 8,192)")
    ax_b.legend(frameon=False, loc="lower right", fontsize=6.0)
    set_panel_title(ax_b, "b", "Rep. code ($d{=}29$, 5-qubit) ablations")

    # Panel c: All 25 sliding 5-qubit windows
    ax_c = fig.add_subplot(gs[1, 0])
    despine(ax_c)
    wins = ext_hw["repetition_d29"]["sliding_25_d5_windows_2048"]["windows"]
    xs_w = [w["start_check"] for w in wins]
    ys_w = [w["all_age_gain_pp"] for w in wins]
    lo_w = [w["all_age_gain_pp"] - w["all_age_ci95_pp"][0] for w in wins]
    hi_w = [w["all_age_ci95_pp"][1] - w["all_age_gain_pp"] for w in wins]
    ax_c.axhline(0.0, color="#444444", ls="--", lw=0.85)
    ax_c.errorbar(xs_w, ys_w, yerr=[lo_w, hi_w], fmt="o", color=PALETTE["blue"], ms=3.0, elinewidth=0.9, capsize=1.3)
    ax_c.set_xlabel("Window start check index (0–24)")
    ax_c.set_ylabel("Age reweighting gain (pp)")
    set_panel_title(ax_c, "c", "25 sliding 5-qubit windows (2,048 shots)")

    # Panel d: Unfiltered vs residual lag>=2 age updates on 4 Willow memories
    ax_d = fig.add_subplot(gs[1, 1])
    despine(ax_d)
    ax_d.axhline(0.0, color="#444444", ls="--", lw=0.85)
    for off, arm_k, lbl, col, mk in [
        (-0.15, "all_edges_age", "All-edge age", PALETTE["red"], "o"),
        (+0.15, "lag2plus_all_edges", "Residual lag-$\\geq 2$", PALETTE["blue"], "s"),
    ]:
        ys = [wsc[k]["decoding_8192"][arm_k]["net_gain_pp"] for k, _ in wkeys]
        lo = [ys[i] - wsc[k]["decoding_8192"][arm_k]["ci95_pp"][0] for i, (k, _) in enumerate(wkeys)]
        hi = [wsc[k]["decoding_8192"][arm_k]["ci95_pp"][1] - ys[i] for i, (k, _) in enumerate(wkeys)]
        ax_d.errorbar(xa + off, ys, yerr=[lo, hi], fmt=mk, color=col, ms=4.2, capsize=2.0, label=lbl)
    ax_d.set_xticks(xa)
    ax_d.set_xticklabels([lbl for _, lbl in wkeys])
    ax_d.set_ylabel("Gain vs. static MWPM (pp)")
    ax_d.legend(frameon=False, loc="lower left", fontsize=6.2)
    set_panel_title(ax_d, "d", "Unfiltered vs. residual age updates")

    # Panel e: Sensitivity of shrunk sequential rate tracking to subgroup and bootstrap block length (b=500 vs b=1000)
    ax_e = fig.add_subplot(gs[2, :])
    despine(ax_e)
    b24, b26 = p3["boot_2024"], p3["boot_2026"]
    rows_e = [
        ("2024 all 12 (300k)", b24["all_12_300k"]["tls_shrunk_corr_b500"], b24["all_12_300k"]["tls_shrunk_corr_b1000"]),
        ("2024 Z-basis (150k)", b24["Z_basis_150k"]["tls_shrunk_corr_b500"], b24["Z_basis_150k"]["tls_shrunk_corr_b1000"]),
        ("2024 d=7 (100k)", b24["d7_4_100k"]["tls_shrunk_corr_b500"], b24["d7_4_100k"]["tls_shrunk_corr_b1000"]),
        ("2026 SI1000 all 4 (200k)", b26["all_4_200k"]["si1000_tls_shrunk_b500"], b26["all_4_200k"]["si1000_tls_shrunk_b1000"]),
        ("2026 SI1000 Trad. (100k)", b26["trad_2_100k"]["si1000_tls_shrunk_b500"], b26["trad_2_100k"]["si1000_tls_shrunk_b1000"]),
        ("2026 SI1000 RL (100k)", b26["rl_2_100k"]["si1000_tls_shrunk_b500"], b26["rl_2_100k"]["si1000_tls_shrunk_b1000"]),
        ("2026 Freq.-cal. all 4", b26["all_4_200k"]["freq_cal_tls_shrunk_b500"], b26["all_4_200k"]["freq_cal_tls_shrunk_b1000"]),
    ]
    ye = np.arange(len(rows_e))[::-1]
    ax_e.axvline(0.0, color="#444444", ls="--", lw=0.85)
    for yi, (_, s500, s1000) in zip(ye, rows_e):
        for off, st, col, mk, lbl in [
            (+0.15, s500, PALETTE["blue"], "o", "$b=500$"),
            (-0.15, s1000, PALETTE["orange"], "s", "$b=1000$"),
        ]:
            m = st["delta_pp"]
            lo, hi = st["boot_ci95_pp"]
            ax_e.errorbar([m], [yi + off], xerr=[[m - lo], [hi - m]], fmt=mk, color=col, ms=3.8, capsize=1.8,
                          label=lbl if yi == ye[0] else None)
    ax_e.set_yticks(ye)
    ax_e.set_yticklabels([r[0] for r in rows_e], fontsize=6.6)
    ax_e.set_xlabel("Shrunk sequential rate tracking gain vs. static corr. MWPM (pp)")
    ax_e.legend(frameon=False, loc="lower right", fontsize=6.6)
    set_panel_title(ax_e, "e", "Subgroup & bootstrap block-length sensitivity ($b{=}500$ vs. $1000$)")

    _save(fig, out_dir, "figS13_experimental_robustness")


def build_figS14(results_dir: Path, out_dir: Path) -> None:
    """Supplementary Fig. S14: Exact noisy-syndrome scaling, joint transition, spatial correlations, and CSS invariants."""
    nc = json.loads((results_dir / "noisy_and_correlated_theory.json").read_text())
    pa = nc["part_a_proportional_noisy_readout"]
    pb = nc["part_b_joint_scaling_and_disappearance"]
    pc = nc["part_c_spatially_correlated_and_combined"]
    pd_inv = nc["part_d_css_noisy_witness_invariants"]

    fig = plt.figure(figsize=(9.2, 6.2), facecolor="white")
    _draw_card(fig, 0.012, 0.514, 0.480, 0.470, "a", "Proportional readout noise ($q = cp$)", header_h=0.050)
    _draw_card(fig, 0.508, 0.514, 0.480, 0.470, "b", "Joint noise-scaling dichotomy ($\\kappa = q^K / p$)", header_h=0.050)
    _draw_card(fig, 0.012, 0.014, 0.480, 0.482, "c", "Spatially correlated and combined noise", header_h=0.050)
    _draw_card(fig, 0.508, 0.014, 0.480, 0.482, "d", "CSS noisy-readout witness invariants", header_h=0.050)

    # Panel a: Relative minimax excess risk vs ratio c = q/p at low p across codes
    ax_a = fig.add_axes([0.088, 0.680, 0.386, 0.224], zorder=2)
    _style_card_axes(ax_a)
    ax_a.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.75)
    c_vals = [0.0, 0.25, 0.5, 1.0, 2.0, 5.0, 10.0]
    x_pos = np.arange(len(c_vals))
    series_a = [
        ("rep3_K2", "Rep. [[3,1,3]], $K{=}2$", CARD["blue"], "-", "o"),
        ("steane_K2", "Steane [[7,1,3]], $K{=}2$", CARD["teal"], "--", "s"),
        ("surf9_K2", "Surf. [[9,1,3]], $K{=}2$", CARD["amber"], "-", "D"),
        ("rep3_K3", "Rep. [[3,1,3]], $K{=}3$", CARD["purple"], ":", "^"),
        ("rep5_K2", "Rep. [[5,1,5]], $K{=}2$", CARD["rust"], "-.", "v"),
    ]
    for tag, lbl, col, ls, mk in series_a:
        by_c = pa[tag]["by_c"]
        ys = [by_c[f"{c:g}"][-1]["minimax_rel_excess_pct"] for c in c_vals]
        ax_a.plot(x_pos, ys, ls=ls, marker=mk, color=col, lw=1.45, ms=4.0, label=lbl)
    ax_a.axhline(100.0 * 10.0 / 71.0, color=CARD["blue"], ls=":", lw=0.85, alpha=0.55)
    ax_a.text(5.85, 100.0 * 10.0 / 71.0 - 1.1, "10/71", fontsize=6.8, color=CARD["blue"], ha="right", va="top")
    ax_a.set_xticks(x_pos)
    ax_a.set_xticklabels([f"{c:g}" for c in c_vals], fontsize=7.6)
    ax_a.set_xlabel("Readout-to-data noise ratio $c = q / p$", fontsize=8.0)
    ax_a.set_ylabel("Rel. minimax excess (%)", fontsize=8.0)
    ax_a.set_ylim(0.0, 32.0)
    ax_a.legend(loc="upper center", bbox_to_anchor=(0.48, -0.27), ncol=2, frameon=False,
                fontsize=6.7, handlelength=1.5, columnspacing=0.8, labelspacing=0.32)

    # Panel b: Joint scaling kappa = q^K / p phase transition
    ax_b = fig.add_axes([0.582, 0.680, 0.388, 0.224], zorder=2)
    _style_card_axes(ax_b)
    ax_b.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.75)
    ks = pb["kappa_sweeps"]
    for tag, lbl, col, ls, mk in [
        ("rep3_K2", "Rep. [[3,1,3]] $K{=}2$", CARD["blue"], "-", "o"),
        ("rep3_K3", "Rep. [[3,1,3]] $K{=}3$", CARD["teal"], "--", "s"),
        ("rep3_K4", "Rep. [[3,1,3]] $K{=}4$", CARD["purple"], ":", "^"),
        ("surf9_K2", "Surf. [[9,1,3]] $K{=}2$", CARD["amber"], "-", "D"),
    ]:
        rows = ks[tag]["rows"]
        xs = [r["kappa"] for r in rows]
        ys = [r["minimax_rel_excess_pct"] for r in rows]
        ax_b.plot(xs, ys, ls=ls, marker=mk, color=col, lw=1.4, ms=3.2, label=lbl)
    ax_b.axvline(1.0, color=CARD["blue"], ls="--", lw=0.95, alpha=0.8)
    ax_b.axvline(2.0, color=CARD["amber"], ls="--", lw=0.95, alpha=0.8)
    ax_b.text(1.04, 28.5, r"$\kappa_c=1$" + "\n(Rep. 3)", fontsize=6.7, color=CARD["blue"], va="top")
    ax_b.text(2.04, 20.0, r"$\kappa_c=2$" + "\n(Surf. 9\nwitness)", fontsize=6.5, color=CARD["amber"], va="top")
    ax_b.text(0.95, 29.0, "Subcritical: global lower bound\nSupercritical: witness collapse",
              fontsize=5.9, color=CARD["subtitle"], ha="right", va="top",
              bbox=dict(boxstyle="round,pad=0.22", facecolor="white", edgecolor=CARD["grid"], alpha=0.92, lw=0.6))
    ax_b.set_xlabel(r"Scaling parameter $\kappa = q^K / p$", fontsize=8.0)
    ax_b.set_ylabel("Rel. minimax excess (%)", fontsize=8.0)
    ax_b.set_xlim(-0.04, 2.55)
    ax_b.set_ylim(-0.8, 31.0)
    ax_b.legend(loc="upper center", bbox_to_anchor=(0.48, -0.27), ncol=2, frameon=False,
                fontsize=7.0, handlelength=1.6, columnspacing=0.9)

    # Panel c: Spatially correlated and combined noise on Rotated Surface [[9,1,3]] (K=2)
    ax_c = fig.add_axes([0.088, 0.178, 0.386, 0.233], zorder=2)
    _style_card_axes(ax_c)
    ax_c.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.75)
    regs = pc["regimes"]
    c_specs = [
        ("surf9_lin_par_c2_050", "Par. pairs ($p_2{=}0.5p$, $\\Theta(p)$)", CARD["amber"], "-", "v"),
        ("surf9_ideal", "Ideal ($q{=}0, p_2{=}0$)", CARD["slate"], ":", "o"),
        ("surf9_noisy_q1p", "Noisy readout ($q{=}p$)", CARD["blue"], "--", "s"),
        ("surf9_lin_perp_c2_1", "Perp. pairs ($p_2{=}p, d_{\\mathrm{eff}}{=}3$)", CARD["teal"], "-", "^"),
        ("surf9_combined_q1p_linperp1", "Combined ($q{=}p$ + perp. $p_2{=}p$)", "#0B4F6C", "-", "D"),
        ("surf9_combined_q1p_quad5", "Combined ($q{=}p$ + all $p_2{=}5p^2$)", CARD["purple"], "-.", "P"),
        ("surf9_lin_par_c2_1", "Par. pairs ($p_2{=}p$, collapse)", CARD["rust"], "-", "x"),
    ]
    for rk, lbl, col, ls, mk in c_specs:
        rows = regs[rk]["rows"]
        ps = [r["p"] for r in rows]
        ys = [r["minimax_rel_excess_pct"] for r in rows]
        ax_c.semilogx(ps, ys, ls=ls, marker=mk, color=col, lw=1.35, ms=3.5, label=lbl)
    ax_c.invert_xaxis()
    ax_c.set_xlabel("Physical fault rate $p$ ([[9,1,3]], $K{=}2$, $v_B{=}0.75$)", fontsize=7.6)
    ax_c.set_ylabel("Rel. minimax excess (%)", fontsize=8.0)
    ax_c.set_ylim(-1.0, 31.8)
    ax_c.legend(loc="upper center", bbox_to_anchor=(0.48, -0.25), ncol=2, frameon=False,
                fontsize=6.0, handlelength=1.3, columnspacing=0.95, labelspacing=0.25)

    # Panel d: Exact CSS noisy-witness invariants table (Theorem S6 & Corollary S3)
    ax_d = fig.add_axes([0.518, 0.026, 0.460, 0.398], zorder=2)
    ax_d.set_xlim(0.0, 10.0)
    ax_d.set_ylim(0.0, 10.2)
    ax_d.axis("off")
    ax_d.text(5.0, 9.65, "Canonical CSS witness invariants ($K = 2$ and $K = 3$)",
              ha="center", va="center", fontsize=7.8, color=CARD["subtitle"])
    cols_d = [
        (0.05, "Code", "left"),
        (3.85, "$d_X$", "center"),
        (4.70, "$v_*$", "center"),
        (5.65, r"$\mu_{\min}$", "center"),
        (6.75, r"$Q_{\mathrm{ro}}^{(2)}$", "center"),
        (7.90, r"$\kappa_c^{(2)}$", "center"),
        (9.20, r"$\kappa_c^{(3)}$", "center"),
    ]
    for xc, clbl, ha in cols_d:
        ax_d.text(xc, 8.85, clbl, ha=ha, va="center", fontsize=7.5, fontweight="bold", color=CARD["title"])
    ax_d.plot([0.05, 9.90], [8.40, 8.40], color=CARD["grid"], lw=0.8)

    short_names = {
        "Repetition [[3,1,3]]": "Rep. [[3,1,3]]",
        "Repetition [[5,1,5]]": "Rep. [[5,1,5]]",
        "Steane [[7,1,3]]": "Steane [[7,1,3]]",
        "Shor [[9,1,3]] (X-fault sector)": "Shor [[9,1,3]] (X)",
        "Shor [[9,1,3]] (Z-fault sector, deg.)": "Shor [[9,1,3]] (Z)",
        "Rotated surface [[9,1,3]]": "Surf. [[9,1,3]]",
        "Toric [[18,2,3]]": "Toric [[18,2,3]]",
    }
    for i, item in enumerate(pd_inv):
        yr = 7.72 - i * 0.90
        is_toric = item["mu_min"] >= 2
        if i % 2 == 1:
            ax_d.add_patch(mpatches.Rectangle((0.02, yr - 0.39), 9.90, 0.78, facecolor="#F4F7FA", edgecolor="none", zorder=0))
        if is_toric:
            ax_d.add_patch(mpatches.Rectangle((0.02, yr - 0.39), 9.90, 0.78, facecolor="#E1F2EC", edgecolor="none", zorder=0))
        k2 = item["by_horizon"]["2"]
        k3 = item["by_horizon"]["3"]
        nm = short_names.get(item["name"], item["name"])
        tcol = CARD["teal"] if is_toric else CARD["title"]
        fw = "bold" if is_toric else "normal"
        ax_d.text(0.05, yr, nm, ha="left", va="center", fontsize=7.5, fontweight=fw, color=tcol)
        ax_d.text(3.85, yr, str(item["d_x"]), ha="center", va="center", fontsize=7.5, color=tcol)
        ax_d.text(4.70, yr, f"{item['v_star']:.3f}", ha="center", va="center", fontsize=7.5, color=tcol)
        ax_d.text(5.65, yr, str(item["mu_min"]), ha="center", va="center", fontsize=7.7, fontweight="bold", color=CARD["teal"] if is_toric else CARD["blue"])
        ax_d.text(6.75, yr, str(k2["Q_ro_0"]), ha="center", va="center", fontsize=7.5, color=tcol)
        ax_d.text(7.90, yr, f"{k2['kappa_c']:.3f}", ha="center", va="center", fontsize=7.5, fontweight=fw, color=tcol)
        ax_d.text(9.20, yr, f"{k3['kappa_c']:.3f}", ha="center", va="center", fontsize=7.5, fontweight=fw, color=tcol)

    ax_d.plot([0.05, 9.90], [1.75, 1.75], color=CARD["grid"], lw=0.75)
    ax_d.text(5.0, 1.18, r"Global lower bound if $q^{K\mu_{\min}}/p < \kappa_c$; witness collapses if $> \kappa_c$.",
              ha="center", va="center", fontsize=7.1, color=CARD["title"])
    ax_d.text(5.0, 0.48, r"Toric $\mu_{\min}=2$ ($q^{2K}/p < \kappa_c$). Fixed $q>0$ (Cor. S3(iii)) $\Rightarrow$ global $0$ risk.",
              ha="center", va="center", fontsize=7.0, color=CARD["subtitle"])

    _save(fig, out_dir, "figS14_noisy_and_correlated_theory")


def build_figS15(results_dir: Path, out_dir: Path) -> None:
    """Supplementary Fig. S15: Exact Stim circuit-level robustness (Exp. 21) and spatial-correlation mechanism transition (Exp. 22)."""
    cl = json.loads((results_dir / "circuit_level_robustness.json").read_text())
    sm = json.loads((results_dir / "spatial_mechanism_transition.json").read_text())

    fig = plt.figure(figsize=(9.2, 6.25), facecolor="white")
    _draw_card(fig, 0.012, 0.514, 0.480, 0.474, "a", "Circuit-level Stim robustness ($p_{\\mathrm{base}} = cp$)", header_h=0.050)
    _draw_card(fig, 0.508, 0.514, 0.480, 0.474, "b", "Circuit-component ablation ($p = 10^{-5}, K = 2$)", header_h=0.050)
    _draw_card(fig, 0.012, 0.012, 0.480, 0.488, "c", "Spatial-correlation mechanism transition ($[[9,1,3]]$)", header_h=0.050)
    _draw_card(fig, 0.508, 0.012, 0.480, 0.488, "d", "Asymptotic scaling-exponent transition", header_h=0.050)

    # Panel a: Full Stim circuit-level low-p plateaus on Surf [[9,1,3]] (full Z+X, K=2) & Rep [[3,1,3]] (std K=2)
    ax_a = fig.add_axes([0.086, 0.678, 0.388, 0.224], zorder=2)
    _style_card_axes(ax_a)
    ax_a.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.75)
    sw_surf = cl["sweeps"]["surf_d3_K2_term_all"]["by_c"]
    sw_rep = cl["sweeps"]["rep_d3_K2_std"]["by_c"]
    c_map_surf = {round(r["c_ratio"], 2): r["points"] for r in sw_surf}
    c_map_rep = {round(r["c_ratio"], 2): r["points"] for r in sw_rep}
    panel_a_curves = [
        (c_map_surf[0.0], "Surf. $c{=}0$ (ideal)", CARD["slate"], ":", "o"),
        (c_map_surf[0.1], "Surf. $c{=}0.1$ (Z+X)", CARD["blue"], "-", "o"),
        (c_map_surf[0.5], "Surf. $c{=}0.5$ (Z+X)", CARD["teal"], "-", "s"),
        (c_map_surf[1.0], "Surf. $c{=}1.0$ (Z+X)", CARD["amber"], "-", "D"),
        (c_map_surf[2.0], "Surf. $c{=}2.0$ (Z+X)", CARD["rust"], "-", "^"),
        (c_map_rep[0.5], "Rep. $c{=}0.5$ (std.)", CARD["purple"], "--", "v"),
        (c_map_rep[1.0], "Rep. $c{=}1.0$ (std.)", "#1B4F72", "--", "P"),
    ]
    for pts, lbl, col, ls, mk in panel_a_curves:
        ps = [x["p"] for x in pts]
        ys = [x["minimax_rel_excess_pct"] for x in pts]
        ax_a.semilogx(ps, ys, ls=ls, marker=mk, color=col, lw=1.35, ms=3.3, label=lbl)
    ax_a.invert_xaxis()
    ax_a.set_xlabel("Renewal fault rate $p$ ($v_B{=}0.75, K{=}2$)", fontsize=7.8)
    ax_a.set_ylabel("Rel. minimax excess (%)", fontsize=8.0)
    ax_a.set_ylim(-0.6, 23.5)
    ax_a.legend(loc="upper center", bbox_to_anchor=(0.48, -0.26), ncol=2, frameon=False,
                fontsize=6.3, handlelength=1.45, columnspacing=0.8, labelspacing=0.26)

    # Panel b: Component ablation vs background ratio c at p=1e-5
    ax_b = fig.add_axes([0.582, 0.678, 0.388, 0.224], zorder=2)
    _style_card_axes(ax_b)
    ax_b.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.75)
    ab_rep = cl["component_ablation"]["rep_d3_K2_std"]["mechanisms"]
    ab_surf = cl["component_ablation"]["surf_d3_K2_term_z"]["mechanisms"]
    c_ticks = [0.0, 0.1, 0.5, 1.0, 2.0, 5.0, 10.0]
    x_pos = np.arange(len(c_ticks))
    for src, key, lbl, col, ls, mk in [
        (ab_rep, "meas_only", "Rep. meas. only (10/71)", CARD["blue"], ":", "o"),
        (ab_rep, "meas_plus_term_data", "Rep. meas. + term. M", CARD["teal"], "--", "s"),
        (ab_rep, "gates_only", "Rep. gates only (CX)", CARD["amber"], "-.", "^"),
        (ab_rep, "full_circuit", "Rep. full circuit", CARD["rust"], "-", "D"),
        (ab_surf, "gates_only", "Surf. gates only (CX/H)", CARD["purple"], "--", "v"),
        (ab_surf, "full_circuit", "Surf. full circuit", "#1B4F72", "-", "P"),
    ]:
        by_c = {round(x["c_ratio"], 2): x["minimax_rel_excess_pct"] for x in src[key]}
        ys = [by_c[c] for c in c_ticks]
        ax_b.plot(x_pos, ys, ls=ls, marker=mk, color=col, lw=1.35, ms=3.5, label=lbl)
    ax_b.set_xticks(x_pos)
    ax_b.set_xticklabels([f"{c:g}" for c in c_ticks], fontsize=7.6)
    ax_b.set_xlabel("Background-to-renewal ratio $c = p_{\\mathrm{base}} / p$", fontsize=7.8)
    ax_b.set_ylabel("Rel. minimax excess (%)", fontsize=8.0)
    ax_b.set_ylim(-0.8, 30.8)
    ax_b.legend(loc="upper center", bbox_to_anchor=(0.48, -0.26), ncol=2, frameon=False,
                fontsize=6.3, handlelength=1.45, columnspacing=0.8, labelspacing=0.26)

    # Panel c: Spatial-correlation mechanism transition across lambda = p_pair / p on Surf [[9,1,3]]
    ax_c = fig.add_axes([0.086, 0.180, 0.388, 0.232], zorder=2)
    _style_card_axes(ax_c)
    ax_c.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.75)
    f_par = sm["families"]["surf9_parallel_pairs"]["dense_lambda_sweep"]
    f_perp = sm["families"]["surf9_perp_pairs_control"]["dense_lambda_sweep"]
    lams = [r["lambda"] for r in f_par]
    ax_c.axvspan(0.25, 1.0, color="#FEF5E7", alpha=0.85, zorder=0)
    ax_c.axvline(0.25, color=CARD["amber"], ls="--", lw=0.9, alpha=0.85)
    ax_c.axvline(1.00, color=CARD["amber"], ls="--", lw=0.9, alpha=0.85)
    ax_c.plot(lams, [r["global_rel_excess_pct"] for r in f_par], "-", color=CARD["blue"], lw=1.6, ms=3.0, marker="o", label="Global ($d_{\\mathrm{eff}}{=}2$ par.)")
    ax_c.plot(lams, [r["new_records_standalone_rel_pct"] for r in f_par], "--", color=CARD["amber"], lw=1.45, label="New $\\Theta(p)$ records only")
    ax_c.plot(lams, [r["orig_witness_standalone_rel_pct"] for r in f_par], ":", color=CARD["rust"], lw=1.45, marker="x", ms=3.5, label="Orig. $O(p^2)$ witness only")
    ax_c.plot([r["lambda"] for r in f_perp], [r["global_rel_excess_pct"] for r in f_perp], "-.", color=CARD["teal"], lw=1.35, label="Control ($d_{\\mathrm{eff}}{=}3$ perp.)")
    ax_c.text(0.625, 33.1, r"$\Theta(p)$ window $(1-v_B, 1)$", ha="center", va="top", fontsize=6.6, color="#935116", fontweight="bold")
    ax_c.set_xlabel(r"Linear pair-fault ratio $\lambda = p_{\mathrm{pair}} / p$ ($p{=}10^{-4}$)", fontsize=7.6)
    ax_c.set_ylabel("Rel. minimax excess (%)", fontsize=8.0)
    ax_c.set_xlim(-0.03, 1.53)
    ax_c.set_ylim(-0.9, 34.4)
    ax_c.legend(loc="upper center", bbox_to_anchor=(0.48, -0.25), ncol=2, frameon=False,
                fontsize=6.4, handlelength=1.45, columnspacing=0.8, labelspacing=0.28)

    # Panel d: Scaling exponents alpha_Bayes and alpha_minimax vs lambda
    ax_d = fig.add_axes([0.582, 0.180, 0.388, 0.232], zorder=2)
    _style_card_axes(ax_d)
    ax_d.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.75)
    sc_par = sm["families"]["surf9_parallel_pairs"]["scaling_exponents"]
    sc_perp = sm["families"]["surf9_perp_pairs_control"]["scaling_exponents"]
    xs_e = np.arange(len(sc_par))
    ax_d.axvspan(2.5, 6.5, color="#FEF5E7", alpha=0.85, zorder=0)
    ax_d.plot(xs_e, [r["exponent_bayes_a"] for r in sc_par], "-s", color=CARD["slate"], lw=1.45, ms=4.2, label=r"$\alpha(R_A^*)$, $d_{\mathrm{eff}}{=}2$")
    ax_d.plot(xs_e, [r["exponent_global_abs_minimax"] for r in sc_par], "-o", color=CARD["blue"], lw=1.6, ms=4.5, label=r"$\alpha(\Delta_{\mathrm{abs}})$, $d_{\mathrm{eff}}{=}2$")
    ax_d.plot(xs_e, [r["exponent_orig_witness_abs"] if r["exponent_orig_witness_abs"] is not None else np.nan for r in sc_par],
              ":^", color=CARD["rust"], lw=1.35, ms=4.0, label=r"$\alpha(\Delta_{\mathrm{orig}})$, $d_{\mathrm{eff}}{=}2$")
    ax_d.plot(xs_e, [r["exponent_global_abs_minimax"] for r in sc_perp], "--D", color=CARD["teal"], lw=1.35, ms=3.5, label=r"$\alpha(\Delta_{\mathrm{abs}})$, $d_{\mathrm{eff}}{=}3$ ctrl.")
    ax_d.set_xticks(xs_e)
    ax_d.set_xticklabels([f"{r['lambda']:g}" for r in sc_par], fontsize=7.2)
    ax_d.set_yticks([1.0, 1.5, 2.0])
    ax_d.set_ylim(0.78, 2.24)
    ax_d.set_xlabel(r"Linear pair-fault ratio $\lambda = p_{\mathrm{pair}} / p$", fontsize=7.8)
    ax_d.set_ylabel("Power-law exponent in $p$", fontsize=8.0)
    ax_d.text(4.5, 1.52, r"$\Delta_{\mathrm{abs}} \sim \Theta(p)$" + "\n(global revives)", ha="center", va="center", fontsize=6.6, color="#935116", fontweight="bold")
    ax_d.legend(loc="upper center", bbox_to_anchor=(0.48, -0.25), ncol=2, frameon=False,
                fontsize=6.4, handlelength=1.45, columnspacing=0.8, labelspacing=0.28)

    _save(fig, out_dir, "figS15_circuit_and_spatial_transition")


def build_figS16(results_dir: Path, out_dir: Path) -> None:
    """Supplementary Fig. S16: Controlled hardware readout degradation (Exp. 23) and geometry-aware edge selection (Exp. 24)."""
    rd = json.loads((results_dir / "hardware_readout_degradation.json").read_text())
    gs = json.loads((results_dir / "hardware_geometry_selection.json").read_text())

    fig = plt.figure(figsize=(9.2, 6.35), facecolor="white")
    _draw_card(fig, 0.012, 0.514, 0.480, 0.474, "a", "Readout degradation: reset double dissociation", header_h=0.050)
    _draw_card(fig, 0.508, 0.514, 0.480, 0.474, "b", "IBM Heron decay under readout noise", header_h=0.050)
    _draw_card(fig, 0.012, 0.012, 0.480, 0.488, "c", "Geometry-aware vs. statistical indicators", header_h=0.050)
    _draw_card(fig, 0.508, 0.012, 0.480, 0.488, "d", "Budget-matched edge selection (IBM Heron)", header_h=0.050)

    q_vals = [r["q_add_pct"] for r in rd["summary"]["ibm_o3_curve"]]
    xq = np.arange(len(q_vals))
    q_labels = [f"{v:g}%" for v in q_vals]

    # Panel a: Vendor-level double dissociation across Rigetti (no-reset vs reset), IBM Heron, Google Willow
    ax_a = fig.add_axes([0.086, 0.678, 0.388, 0.224], zorder=2)
    _style_card_axes(ax_a)
    ax_a.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.75)
    ax_a.axhline(0.0, color="#666666", ls="--", lw=0.8)
    s_rd = rd["summary"]
    y_rno = [r["mean_gain_pp"] for r in s_rd["rigetti_no_reset_curve"]]
    y_ryes = [r["mean_gain_pp"] for r in s_rd["rigetti_with_reset_curve"]]
    y_ibm3 = [r["mean_gain_pp"] for r in s_rd["ibm_o3_curve"]]
    y_goog = [r["mean_gain_pp"] for r in s_rd["google_curve"]]
    ax_a.fill_between(xq, y_ryes, y_rno, color="#FDEDEC", alpha=0.72, zorder=0)
    ax_a.plot(xq, y_rno, "-o", color=CARD["rust"], lw=1.6, ms=3.8, label="Rigetti no-reset (native $\\Delta t{=}2$)")
    ax_a.plot(xq, y_ibm3, "-s", color=CARD["blue"], lw=1.45, ms=3.5, label="IBM Heron order-3 (reset)")
    ax_a.plot(xq, y_ryes, "--D", color=CARD["teal"], lw=1.35, ms=3.3, label="Rigetti w/ reset (native $\\Delta t{=}1$)")
    ax_a.plot(xq, y_goog, ":^", color=CARD["slate"], lw=1.3, ms=3.4, label="Google Willow (reset)")
    ax_a.annotate(
        r"$\Delta_{\mathrm{reset}}$: $+1.02 \to +4.17$ pp",
        xy=(5.4, 2.35), xytext=(2.4, 2.95),
        fontsize=6.3, color=CARD["rust"], fontweight="bold",
        arrowprops={"arrowstyle": "->", "color": CARD["rust"], "lw": 0.9},
    )
    ax_a.set_xticks(xq)
    ax_a.set_xticklabels(q_labels, fontsize=7.3)
    ax_a.set_xlabel(r"Injected intermediate readout error $q_{\mathrm{add}}$", fontsize=7.8)
    ax_a.set_ylabel("Mean logical gain (pp)", fontsize=7.9)
    ax_a.set_ylim(-0.45, 4.60)
    ax_a.legend(loc="upper center", bbox_to_anchor=(0.48, -0.26), ncol=2, frameon=False,
                fontsize=6.1, handlelength=1.45, columnspacing=0.65, labelspacing=0.26)

    # Panel b: Per-device IBM Heron decay under intermediate readout degradation (order-3 vs order-1)
    ax_b = fig.add_axes([0.582, 0.678, 0.388, 0.224], zorder=2)
    _style_card_axes(ax_b)
    ax_b.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.75)
    ax_b.axhline(0.0, color="#666666", ls="--", lw=0.8)
    ibm_map = {c["condition_id"]: c for c in rd["ibm_conditions"]}
    ibm_specs = [
        ("ibm_kingston_d9_r9", "Kingston $d{=}9, r{=}9$", CARD["blue"], "-", "o"),
        ("ibm_pittsburgh_d7_r7", "Pittsburgh $d{=}7, r{=}7$", CARD["teal"], "-", "s"),
        ("ibm_kingston_d7_r7", "Kingston $d{=}7, r{=}7$", CARD["amber"], "--", "D"),
        ("ibm_pittsburgh_d9_r9", "Pittsburgh $d{=}9, r{=}9$", CARD["purple"], "-.", "^"),
        ("ibm_fez_d7_r7", "Fez $d{=}7, r{=}7$", CARD["rust"], ":", "v"),
    ]
    for cid, lbl, col, ls, mk in ibm_specs:
        ys = [r["order3_vs_order1"]["gain_pp"] for r in ibm_map[cid]["by_q_add"]]
        ax_b.plot(xq, ys, ls=ls, marker=mk, color=col, lw=1.4, ms=3.5, label=lbl)
    ax_b.set_xticks(xq)
    ax_b.set_xticklabels(q_labels, fontsize=7.3)
    ax_b.set_xlabel(r"Injected intermediate readout error $q_{\mathrm{add}}$", fontsize=7.8)
    ax_b.set_ylabel("Order-3 vs. lag-1 gain (pp)", fontsize=7.9)
    ax_b.set_ylim(-0.18, 1.05)
    ax_b.legend(loc="upper center", bbox_to_anchor=(0.48, -0.26), ncol=2, frameon=False,
                fontsize=6.2, handlelength=1.45, columnspacing=0.75, labelspacing=0.25)

    # Panel c: Part A — Global (30c) vs Within-IBM (12c) indicator Spearman rho
    ax_c = fig.add_axes([0.168, 0.168, 0.306, 0.244], zorder=2)
    _style_card_axes(ax_c)
    ax_c.grid(axis="x", linestyle=":", color=CARD["grid"], lw=0.75)
    ax_c.axvline(0.0, color="#555555", ls="--", lw=0.8)
    pa_g = gs["part_a_indicator_correlations"]["global_all_30c_gain_pp"]
    pa_i = gs["part_a_indicator_correlations"]["within_ibm_12c_gain_pp"]
    ind_specs = [
        ("unlab_decision_flip_pct", "Unlab. decision flip"),
        ("decision_weighted_corr", "Decision-wtd. corr."),
        ("sim_logical_regret_pp", "Circuit log. regret"),
        ("ll_gain_mnats", "Detector log-loss"),
        ("total_higher_lag_corr", r"Total lag-$\geq 2$ corr."),
        ("abs_r2", r"Lag-2 corr. $|r(2)|$"),
    ]
    yc = np.arange(len(ind_specs))[::-1]
    vg = [pa_g[k]["spearman_rho"] for k, _ in ind_specs]
    vi = [pa_i[k]["spearman_rho"] for k, _ in ind_specs]
    ax_c.barh(yc + 0.17, vg, height=0.31, color=CARD["blue"], alpha=0.92, label="Global (30 conds.)")
    ax_c.barh(yc - 0.17, vi, height=0.31, color=CARD["amber"], alpha=0.92, label="Within-IBM (12 conds.)")
    ax_c.text(vi[0] + 0.03, yc[0] - 0.17, r"$+0.46$ ($r{=}+0.65^*$)", va="center", ha="left", fontsize=5.9, color="#935116", fontweight="bold")
    ax_c.text(vi[-1] - 0.03, yc[-1] - 0.17, r"$-0.11$", va="center", ha="right", fontsize=5.9, color="#935116")
    ax_c.set_yticks(yc)
    ax_c.set_yticklabels([lbl for _, lbl in ind_specs], fontsize=6.6)
    ax_c.set_xlabel(r"Spearman $\rho$ with held-out gain (pp)", fontsize=7.6)
    ax_c.set_xlim(-0.38, 1.05)
    ax_c.legend(loc="upper center", bbox_to_anchor=(0.45, -0.23), ncol=2, frameon=False,
                fontsize=6.4, handlelength=1.2, columnspacing=0.8)

    # Panel d: Part B — Budget-matched temporal edge selection on IBM Heron (5 swept configs)
    ax_d = fig.add_axes([0.582, 0.178, 0.388, 0.234], zorder=2)
    _style_card_axes(ax_d)
    ax_d.grid(axis="y", linestyle=":", color=CARD["grid"], lw=0.75)
    b_ibm = gs["part_b_aggregate_budget_curves"]["ibm_5_swept_configs"]
    f_keys = ["10pct", "20pct", "30pct", "50pct", "75pct", "100pct"]
    xf = [10, 20, 30, 50, 75, 100]
    for mk, lbl, col, ls, mkr in [
        ("unlab_loo_decision", "Unlabeled decision-LOO", CARD["blue"], "-", "o"),
        ("val_labeled_decision", "Val.-labeled decision", CARD["teal"], "--", "s"),
        ("strongest_corr", "Strongest corr. (stat.)", CARD["amber"], "-.", "^"),
        ("random_matched", "Random matched ctrl.", CARD["slate"], ":", "D"),
    ]:
        ys = [b_ibm[fk][mk]["mean_gain_pp"] for fk in f_keys]
        ax_d.plot(xf, ys, ls=ls, marker=mkr, color=col, lw=1.5, ms=3.8, label=lbl)
    full_mean = b_ibm["100pct"]["unlab_loo_decision"]["mean_gain_pp"]
    ax_d.axhline(full_mean, color="#555555", ls=":", lw=0.85, alpha=0.7)
    adv10 = b_ibm["10pct"]["mean_unlab_loo_adv_over_corr_pp"]
    adv20 = b_ibm["20pct"]["mean_unlab_loo_adv_over_corr_pp"]
    ax_d.annotate(
        f"10\u201320% budget:\n+{adv10:.3f} to +{adv20:.3f} pp vs. corr.\n(5/5 IBM configs)",
        xy=(20, b_ibm["20pct"]["unlab_loo_decision"]["mean_gain_pp"] - 0.015),
        xytext=(50, 0.06),
        fontsize=6.1, color=CARD["blue"], fontweight="bold",
        bbox={"boxstyle": "round,pad=0.24", "facecolor": "#EBF5FB", "edgecolor": CARD["blue"], "lw": 0.6},
        arrowprops={"arrowstyle": "->", "color": CARD["blue"], "lw": 0.9, "connectionstyle": "arc3,rad=-0.15"},
    )
    ax_d.set_xticks(xf)
    ax_d.set_xticklabels([f"{v}%" for v in xf], fontsize=7.4)
    ax_d.set_xlabel("Added temporal-edge budget (% of candidates)", fontsize=7.7)
    ax_d.set_ylabel("Mean held-out gain (pp)", fontsize=7.9)
    ax_d.set_ylim(0.0, full_mean * 1.15)
    ax_d.legend(loc="upper center", bbox_to_anchor=(0.48, -0.25), ncol=2, frameon=False,
                fontsize=6.3, handlelength=1.45, columnspacing=0.75, labelspacing=0.26)

    _save(fig, out_dir, "figS16_hardware_readout_and_geometry")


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
    "S14": build_figS14,
    "S15": build_figS15,
    "S16": build_figS16,
}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--results-dir", type=Path, default=DEFAULT_RESULTS_DIR)
    parser.add_argument("--out-dir", type=Path, default=DEFAULT_OUT_DIR)
    ordered = [f"S{i}" for i in range(1, 17)]
    parser.add_argument("--figures", nargs="*", choices=ordered, default=ordered)
    args = parser.parse_args()

    for fid in args.figures:
        BUILDERS[fid](args.results_dir, args.out_dir)
        print(f"Generated supplementary Figure {fid} -> {args.out_dir}")


if __name__ == "__main__":
    main()
