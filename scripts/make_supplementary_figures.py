#!/usr/bin/env python3
"""Generate all nine supplementary manuscript figures directly from ``results/*.json``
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
  - ``figS9_experimental_robustness.pdf``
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
    """Supplementary Fig. S4: FSS collapses & crossover ratio sensitivity across cutoffs and models."""
    fss_d = json.loads((results_dir / "threshold_fss_validation.json").read_text())
    fig, axes = plt.subplots(2, 2, figsize=(7.20, 5.20), gridspec_kw={"wspace": 0.32, "hspace": 0.41})

    d_cols = {5: PALETTE["sky"], 7: PALETTE["blue"], 9: PALETTE["teal"],
              11: PALETTE["orange"], 13: PALETTE["red"], 15: PALETTE["navy"]}
    d_mks = {5: "o", 7: "s", 9: "^", 11: "D", 13: "v", 15: "P"}

    for ax, reg_key, letter, title in [
        (axes[0, 0], "indep_z", "a", "FSS collapse: Indep. Z ($d=5$–$15$)"),
        (axes[0, 1], "shared_x", "b", "FSS collapse: Coupled X ($d=5$–$15$)"),
    ]:
        despine(ax)
        rv = fss_d["regimes"][reg_key]
        for arm, ls_fit, c_fit, lbl in [("full_renewal", "-", PALETTE["navy"], "Full"), ("markov_1", "--", PALETTE["red"], "M1")]:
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
                ax.scatter(xs, ys, s=15 if arm == "full_renewal" else 12, marker=d_mks[d],
                           color=d_cols[d] if arm == "full_renewal" else "none", edgecolors=d_cols[d], lw=0.85)
            xg = np.linspace(min(xs_all), max(xs_all), 120)
            ax.plot(xg, 100.0 * expit(a0 + a1 * xg + a2 * xg * xg), ls=ls_fit, color=c_fit, lw=1.35,
                    label=f"{lbl} ($\\chi^2$/dof={fit['chi2_per_dof']:.2f})")
        ax.axvline(0.0, color="#666666", ls=":", lw=0.8)
        ax.set_xlabel(r"Scaling variable $(p - p_c)\,d^{1/\nu}$")
        ax.set_ylabel("Logical error rate (%)")
        ax.set_ylim(0.0, 48.0)
        ax.legend(frameon=False, loc="upper left", fontsize=6.4)
        set_panel_title(ax, letter, title)

    # Panel c: Crossover ratio vs minimum-distance cutoff d_min in {5, 7, 9}
    ax_c = axes[1, 0]
    despine(ax_c)
    tags = ["d5_15", "d7_15", "d9_15"]
    xc = np.arange(len(tags))
    for off, reg, lbl, col, mk in [(-0.12, "indep_z", "Indep. Z", PALETTE["teal"], "o"), (+0.12, "shared_x", "Coupled X", PALETTE["navy"], "s")]:
        rv = fss_d["regimes"][reg]["fss"]["ratio"]
        pts = [rv[t]["pt"] for t in tags]
        lo = [rv[t]["pt"] - rv[t]["ci95"][0] for t in tags]
        hi = [rv[t]["ci95"][1] - rv[t]["pt"] for t in tags]
        ax_c.errorbar(xc + off, pts, yerr=[lo, hi], fmt=mk, color=col, ms=5.0, lw=1.35, capsize=2.5, label=lbl)
    ax_c.axhline(1.0, color="#666666", ls=":", lw=0.85)
    ax_c.set_xticks(xc)
    ax_c.set_xticklabels(["$d=5$–$15$", "$d=7$–$15$", "$d=9$–$15$"])
    ax_c.set_ylabel(r"Crossover ratio $p_c^{\mathrm{full}} / p_c^{\mathrm{M1}}$")
    ax_c.set_ylim(1.2, 2.35)
    ax_c.legend(frameon=False, loc="lower left", fontsize=6.8)
    set_panel_title(ax_c, "c", "Sensitivity to minimum distance")

    # Panel d: Ratio estimates across fitting procedures at d=5..15
    ax_d = axes[1, 1]
    despine(ax_d)
    methods = ["Log.-quad", "Poly.-quad", r"$\Lambda{=}1$ (unw.)", "Log.+irrel."]
    xd = np.arange(len(methods))
    for off, reg, lbl, col, mk in [(-0.14, "indep_z", "Indep. Z", PALETTE["teal"], "o"), (+0.14, "shared_x", "Coupled X", PALETTE["navy"], "s")]:
        rv = fss_d["regimes"][reg]
        f_lq = rv["fss"]["ratio"]["d5_15"]
        f_pq_pt = rv["fss"]["full_renewal"]["d5_15"]["poly_quad"]["p_c"] / rv["fss"]["markov_1"]["d5_15"]["poly_quad"]["p_c"]
        f_ir_pt = rv["fss"]["full_renewal"]["d5_15"]["logistic_quad_irrel"]["p_c"] / rv["fss"]["markov_1"]["d5_15"]["logistic_quad_irrel"]["p_c"]
        l_un = rv["lambda_ratios"]["d5_15"]
        ax_d.errorbar([0 + off], [f_lq["pt"]], yerr=[[f_lq["pt"] - f_lq["ci95"][0]], [f_lq["ci95"][1] - f_lq["pt"]]],
                      fmt=mk, color=col, ms=5.0, capsize=2.5, label=lbl)
        ax_d.scatter([1 + off], [f_pq_pt], marker=mk, facecolors="none", edgecolors=col, s=28, lw=1.2)
        ax_d.errorbar([2 + off], [l_un["unweighted_pt"]],
                      yerr=[[l_un["unweighted_pt"] - l_un["unweighted_ci95"][0]], [l_un["unweighted_ci95"][1] - l_un["unweighted_pt"]]],
                      fmt=mk, color=col, ms=5.0, capsize=2.5)
        ax_d.scatter([3 + off], [f_ir_pt], marker=mk, facecolors="none", edgecolors=col, s=28, lw=1.2)
    ax_d.axhline(1.0, color="#666666", ls=":", lw=0.85)
    ax_d.set_xticks(xd)
    ax_d.set_xticklabels(methods, fontsize=6.9)
    ax_d.set_ylabel("Full / M1 crossover ratio")
    ax_d.set_ylim(1.1, 2.55)
    ax_d.legend(frameon=False, loc="lower left", fontsize=6.8)
    set_panel_title(ax_d, "d", "Sensitivity across fitting models")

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
    """Supplementary Fig. S9: Experimental hardware robustness, repetition-code ablations, and block sensitivity."""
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

    _save(fig, out_dir, "figS9_experimental_robustness")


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
}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--results-dir", type=Path, default=DEFAULT_RESULTS_DIR)
    parser.add_argument("--out-dir", type=Path, default=DEFAULT_OUT_DIR)
    parser.add_argument("--figures", nargs="*", choices=sorted(BUILDERS), default=sorted(BUILDERS))
    args = parser.parse_args()

    for fid in args.figures:
        BUILDERS[fid](args.results_dir, args.out_dir)
        print(f"Generated supplementary Figure {fid} -> {args.out_dir}")


if __name__ == "__main__":
    main()
