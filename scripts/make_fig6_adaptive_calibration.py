#!/usr/bin/env python3
"""Generate publication-quality supplementary figures for decision-oriented adaptive
calibration and independent cross-hardware validation directly from ``results/*.json``.

Figures produced:
  - ``figS10_adaptive_calibration.pdf``:
      a. Repetition-code calibration efficiency across memory lags (Exp. 10)
      b. Decoupling logical excess risk from parameter entropy on delayed lag-5 memory (Exp. 10)
      c. Scalable surface-code adaptive calibration: exact d=3 & FastExchange d=5..11 (Exp. 11)
      d. Retrospective Google Willow (2024 & 2026) & 72Q hardware validation (Exp. 12)
  - ``figS11_adaptive_robustness.pdf``:
      a. Anytime-valid optional-stopping coverage across 9,000 replicates (Check 8)
      b. Calibration cost sensitivity to tolerance, overhead c_0, and batch size (Checks 5-7)
      c. Robustness vs. model-misspecification boundary (Checks 1-4)
      d. Maximum-horizon abstention & witness non-identifiability (Check 9)
  - ``figS12_cross_hardware_validation.pdf``:
      a. Detector temporal correlation spectra & renewal vs. 2-state HMM log-loss (46 conditions)
      b. Controlled Rigetti reset intervention & per-chain IBM Heron decoding gains
      c. Cross-hardware 5-indicator predictive ranking & zero-shot transfer (2.51M held-out shots)
      d. Predictive log-loss gain vs. held-out logical decoding gain across all 46 conditions
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path

import matplotlib as mpl

mpl.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_RESULTS_DIR = ROOT / "results"
DEFAULT_OUT_DIR = ROOT / "figures"

mpl.rcParams.update({
    "font.family": "sans-serif",
    "font.sans-serif": ["DejaVu Sans", "Arial", "Helvetica"],
    "mathtext.fontset": "dejavusans",
    "font.size": 8.0,
    "axes.titlesize": 8.6,
    "axes.titleweight": "bold",
    "axes.labelsize": 8.2,
    "xtick.labelsize": 7.4,
    "ytick.labelsize": 7.4,
    "legend.fontsize": 6.9,
    "axes.linewidth": 0.8,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "savefig.bbox": "tight",
    "savefig.pad_inches": 0.06,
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


def set_panel_title(ax: plt.Axes, letter: str, title: str, pad: float = 6.0, size: float = 8.4) -> None:
    ax.set_title(f"{letter}   {title}", loc="left", pad=pad, fontsize=size, fontweight="bold", color="#111111")


def _save(fig: plt.Figure, out_dir: Path, stem: str) -> None:
    out_dir.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_dir / f"{stem}.pdf")
    plt.close(fig)


def build_figS10(results_dir: Path, out_dir: Path) -> None:
    """Supplementary Fig. S10: Decision-oriented adaptive calibration across codes & Willow."""
    rep = json.loads((results_dir / "adaptive_repetition.json").read_text())
    surf = json.loads((results_dir / "adaptive_surface_code.json").read_text())
    hw = json.loads((results_dir / "adaptive_hardware.json").read_text())

    fig, axes = plt.subplots(2, 2, figsize=(7.65, 5.85), gridspec_kw={"wspace": 0.42, "hspace": 0.46})

    # --- Panel a: Repetition-code calibration cost across memory lags ---
    ax = axes[0, 0]
    despine(ax)
    laws = [
        ("memoryless", "Mem."),
        ("lag1_v50", "Lag-1"),
        ("lag2_v75", "Lag-2"),
        ("lag3_v75", "Lag-3"),
        ("lag4_v75", "Lag-4"),
        ("lag5_v75", "Lag-5"),
    ]
    pol_specs = [
        ("decision_oriented", "Decision-oriented", PALETTE["teal"]),
        ("info_gain", "Info-gain (dec. stop)", PALETTE["blue"]),
        ("progressive", "Progressive", PALETTE["amber"]),
        ("info_gain_param_stop", "Info-gain (stat. stop)", PALETTE["slate"]),
        ("fixed_full_param_stop", "Fixed-full (stat. stop)", PALETTE["purple"]),
    ]
    x = np.arange(len(laws))
    w = 0.155
    for idx, (pkey, plabel, col) in enumerate(pol_specs):
        vals = [rep["primary_multilag_p003"][lk]["policies"][pkey]["median_cost"] for lk, _ in laws]
        offs = x + (idx - 2.0) * w
        ax.bar(offs, vals, width=w * 0.92, color=col, edgecolor="white", linewidth=0.4, label=plabel, zorder=3)
    ax.set_yscale("log")
    ax.set_ylim(100, 15000)
    ax.set_xticks(x)
    ax.set_xticklabels([lbl for _, lbl in laws])
    ax.set_ylabel("Median calibration cost (rounds)")
    ax.grid(axis="y", color="#E5E8E8", lw=0.6, zorder=0)

    for i_law, lk in [(2, "lag2_v75"), (3, "lag3_v75"), (5, "lag5_v75")]:
        do_c = rep["primary_multilag_p003"][lk]["policies"]["decision_oriented"]["median_cost"]
        igp_c = rep["primary_multilag_p003"][lk]["policies"]["info_gain_param_stop"]["median_cost"]
        ratio = igp_c / max(do_c, 1.0)
        ax.text(
            i_law,
            igp_c * 1.18,
            f"{ratio:.1f}×",
            ha="center",
            va="bottom",
            fontsize=6.5,
            fontweight="bold",
            color=PALETTE["teal"],
        )
    ax.text(
        0.02,
        0.97,
        "Fixed-short ($T{=}2$): 0–0.7% cert. on lags 2–5",
        transform=ax.transAxes,
        ha="left",
        va="top",
        fontsize=6.1,
        color=PALETTE["red"],
    )
    ax.legend(frameon=False, loc="upper left", bbox_to_anchor=(0.0, 0.88), fontsize=5.8, ncol=2, columnspacing=0.7)
    set_panel_title(ax, "a", "Repetition-code cost ($T{=}6$)")

    # --- Panel b: Excess logical risk & entropy vs calibration cost on lag5_v75 ---
    ax = axes[0, 1]
    despine(ax)
    lag5 = rep["primary_multilag_p003"]["lag5_v75"]["policies"]
    grid = np.array(lag5["decision_oriented"]["curve"]["cost_grid"])
    mask = grid <= 4096.0
    gx = grid[mask]
    curve_specs = [
        ("decision_oriented", "Decision-oriented", PALETTE["teal"], "-", "o"),
        ("info_gain", "Info-gain (dec. stop)", PALETTE["blue"], "--", "s"),
        ("progressive", "Progressive", PALETTE["amber"], "-.", "^"),
        ("fixed_short", "Fixed-short ($T{=}2$)", PALETTE["red"], ":", "x"),
    ]
    for pkey, plabel, col, ls, mk in curve_specs:
        y = np.array(lag5[pkey]["curve"]["mean_rel_excess_pct"])[mask]
        ax.plot(gx, y, ls=ls, marker=mk, ms=3.4, lw=1.4, color=col, label=plabel, zorder=4)
    ax.axhline(10.0, color="#666666", ls=":", lw=0.8)
    ax.text(4050, 10.6, r"$\varepsilon{=}10\%$", ha="right", va="bottom", fontsize=6.3, color="#555555")
    ax.set_xlabel("Cumulative calibration cost (rounds)")
    ax.set_ylabel("Mean relative excess risk (%)")
    ax.set_xlim(-80, 4200)
    ax.set_ylim(-1.2, 43.0)
    ax.grid(axis="y", color="#E5E8E8", lw=0.6)

    ax2 = ax.twinx()
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_color(PALETTE["purple"])
    ax2.tick_params(axis="y", colors=PALETTE["purple"], labelsize=7.0)
    h_do = np.array(lag5["decision_oriented"]["curve"]["mean_entropy"])[mask]
    h_igp = np.array(lag5["info_gain_param_stop"]["curve"]["mean_entropy"])[mask]
    ax2.plot(gx, h_do, lw=1.15, ls="-", color=PALETTE["purple"], alpha=0.85, label=r"$H(\pi)$ DO")
    ax2.plot(gx, h_igp, lw=1.15, ls=":", color=PALETTE["purple"], alpha=0.75, label=r"$H(\pi)$ stat.")
    ax2.set_ylabel("Posterior entropy $H(\\pi)$ (nats)", color=PALETTE["purple"], fontsize=7.5)
    ax2.set_ylim(-0.08, 4.15)

    h1, l1 = ax.get_legend_handles_labels()
    h2, l2 = ax2.get_legend_handles_labels()
    ax.legend(h1 + h2, l1 + l2, frameon=False, loc="upper right", ncol=2, fontsize=5.4, columnspacing=0.6, handlelength=1.4)
    set_panel_title(ax, "b", "Decision sufficiency vs. entropy (Lag-5)")

    # --- Panel c: Surface codes (Stage A exact d=3 + Stage B FastExchange d=5..11) ---
    ax = axes[1, 0]
    despine(ax)
    stage_b = surf.get("stage_b_scalable", {})
    stage_a = surf.get("stage_a_exact_d3", {})

    # Show decision-equivalence savings across d=3(exact)..d=11(FE) on nominal, plus d=11 lag-2
    entries = []
    if "p30_q02" in stage_a:
        t3 = stage_a["p30_q02"]["targets"]["nominal_coupled"]["policies"]
        entries.append(("d=3\n(nom.)", t3))
        t3_l2 = stage_a["p30_q02"]["targets"]["lag2_v75_indep"]["policies"]
        entries.append(("d=3\n(lag-2)", t3_l2))
    for d_str in ("5", "7", "9", "11"):
        if d_str in stage_b:
            entries.append((f"d={d_str}\n(nom.)", stage_b[d_str]["targets"]["nominal_shared"]["policies"]))
    if "11" in stage_b:
        entries.append(("d=11\n(lag-2)", stage_b["11"]["targets"]["lag2_indep"]["policies"]))

    ds_labels = [e[0] for e in entries]
    do_costs = [e[1]["decision_oriented"]["median_cost"] for e in entries]
    ff_costs = [e[1]["fixed_full"]["median_cost"] for e in entries]
    igp_costs = [e[1]["info_gain_param_stop"]["median_cost"] for e in entries]
    fs_costs = [e[1]["fixed_short"]["median_cost"] for e in entries]

    xc = np.arange(len(ds_labels))
    wc = 0.20
    ax.bar(xc - 1.5 * wc, do_costs, width=wc * 0.9, color=PALETTE["teal"], edgecolor="white", lw=0.4, label="Decision-oriented", zorder=3)
    ax.bar(xc - 0.5 * wc, ff_costs, width=wc * 0.9, color=PALETTE["sky"], edgecolor="white", lw=0.4, label="Fixed-full (dec.)", zorder=3)
    ax.bar(xc + 0.5 * wc, igp_costs, width=wc * 0.9, color=PALETTE["slate"], edgecolor="white", lw=0.4, label="Info-gain (stat.)", zorder=3)
    ax.bar(xc + 1.5 * wc, fs_costs, width=wc * 0.9, color=PALETTE["red"], alpha=0.82, edgecolor="white", lw=0.4, label="Fixed-short ($T{=}2$)", zorder=3)
    ax.set_yscale("log")
    ax.set_xticks(xc)
    ax.set_xticklabels(ds_labels, fontsize=6.5)
    ax.set_ylabel("Median calibration cost (rounds)")
    ax.grid(axis="y", color="#E5E8E8", lw=0.6, zorder=0)
    for i, lbl in enumerate(ds_labels):
        if "lag-2" in lbl:
            # Show speedup vs Fixed-short & vs Fixed-full
            sp_fs = fs_costs[i] / max(do_costs[i], 1.0)
            ax.text(xc[i], fs_costs[i] * 1.18, f"{sp_fs:.0f}×", ha="center", va="bottom", fontsize=6.1, fontweight="bold", color=PALETTE["red"])
        else:
            sp_ig = igp_costs[i] / max(do_costs[i], 1.0)
            top_v = max(igp_costs[i], fs_costs[i], do_costs[i])
            ax.text(xc[i], top_v * 1.18, f"{sp_ig:.1f}×", ha="center", va="bottom", fontsize=6.1, fontweight="bold", color=PALETTE["teal"])
    ax.set_ylim(50, 3.2e5)
    ax.legend(frameon=False, loc="upper left", fontsize=5.6, ncol=2, columnspacing=0.6)
    set_panel_title(ax, "c", "Surface codes ($d{=}3$ exact & $d{=}5$–$11$)")

    # --- Panel d: Retrospective Google Willow (2024 & 2026) calibration-data efficiency ---
    ax = axes[1, 1]
    despine(ax)
    w24 = hw.get("willow2024", {})
    w26 = hw.get("willow2026", {})

    groups = []
    sav_vals = []
    delta_pp = []
    cols = []

    if w24 and "memories" in w24:
        mems = w24["memories"]
        d5_m = [m for m in mems if "d5_" in m["label"]]
        d7_m = [m for m in mems if "d7_" in m["label"]]
        for glbl, sub, col in [
            ("2024\nd=5 (8m)", d5_m, PALETTE["blue"]),
            ("2024\nd=7 (4m)", d7_m, PALETTE["navy"]),
        ]:
            if sub:
                tot_c = sum(m["n_cal_total"] for m in sub)
                ad_c = sum(m["stopped_budget_shots"] for m in sub)
                groups.append(glbl)
                sav_vals.append(tot_c / max(ad_c, 1))
                delta_pp.append(float(np.mean([m["adaptive_minus_static_gain_pp"] for m in sub])))
                cols.append(col)
        b_st = w24["pooled_adaptive_vs_static"]
        groups.append("2024\nPooled")
        sav_vals.append(w24["pooled_data_saving_ratio"])
        delta_pp.append(float(b_st["delta_pp"]))
        cols.append(PALETTE["teal"])

    for plbl, glbl, col in [
        ("SI1000", "2026 RL\nSI1000*", PALETTE["orange"]),
        ("Freq", "2026 RL\nFreq.*", PALETTE["purple"]),
    ]:
        if plbl in w26:
            obj = w26[plbl]
            groups.append(glbl)
            sav_vals.append(obj["pooled_data_saving_ratio"])
            delta_pp.append(float(obj["pooled_adaptive_vs_static"]["delta_pp"]))
            cols.append(col)

    xd = np.arange(len(groups))
    bars = ax.bar(xd, sav_vals, width=0.52, color=cols, alpha=0.88, edgecolor="white", lw=0.5, zorder=3)
    ax.axhline(1.0, color="#666666", ls=":", lw=0.8)
    ax.set_xticks(xd)
    ax.set_xticklabels(groups, fontsize=6.8)
    ax.set_ylabel("Retrospective data savings (×)")
    ax.set_ylim(0, max(sav_vals) * 1.38 if sav_vals else 16)
    ax.grid(axis="y", color="#E5E8E8", lw=0.6, zorder=0)
    for bar, sv, dpp in zip(bars, sav_vals, delta_pp):
        txt_col = PALETTE["red"] if dpp < -0.10 else "#222222"
        dpp_disp = 0.0 if abs(dpp) < 0.005 else dpp
        dpp_str = f"{dpp_disp:+.02f}" if dpp_disp != 0.0 else "0.00"
        ax.text(
            bar.get_x() + bar.get_width() / 2.0,
            sv + max(sav_vals) * 0.03,
            f"{sv:.1f}×\n({dpp_str} pp)",
            ha="center",
            va="bottom",
            fontsize=6.1,
            color=txt_col,
            fontweight="bold" if dpp < -0.10 else "normal",
        )
    ax.text(
        0.02, 0.96, "*2026: synthetic Spitz misspec. (-0.13 to -0.66 pp)",
        transform=ax.transAxes, ha="left", va="top", fontsize=5.7, color=PALETTE["red"],
    )
    set_panel_title(ax, "d", "Retrospective Willow savings & $\\Delta$err")

    _save(fig, out_dir, "figS10_adaptive_calibration")


def build_figS11(results_dir: Path, out_dir: Path) -> None:
    """Supplementary Fig. S11: Robustness, optional-stopping coverage, and misspecification boundary."""
    rob = json.loads((results_dir / "adaptive_robustness.json").read_text())

    fig, axes = plt.subplots(2, 2, figsize=(7.6, 5.85), gridspec_kw={"wspace": 0.48, "hspace": 0.48})

    # --- Panel a: Optional-stopping empirical coverage (9,000 replicates) ---
    ax = axes[0, 0]
    despine(ax)
    c8 = rob["check8_optional_stopping_coverage"]
    nom_levels = [("alpha_10", 90.0), ("alpha_05", 95.0), ("alpha_01", 99.0)]
    pols = [
        ("decision_oriented", "Decision-oriented", PALETTE["teal"], "o", -0.6),
        ("info_gain", "Info-gain", PALETTE["blue"], "s", 0.0),
        ("fixed_full", "Fixed-full", PALETTE["purple"], "^", 0.6),
    ]
    xs_diag = np.linspace(88.5, 100.2, 50)
    ax.plot(xs_diag, xs_diag, ":", color="#666666", lw=1.0, label="Nominal $1{-}\\alpha$")
    ax.fill_between(xs_diag, xs_diag, 100.4, color="#E8F8F5", alpha=0.45)
    for pkey, plbl, col, mk, dx in pols:
        x_pts, y_pts, elo, ehi = [], [], [], []
        for akey, nom in nom_levels:
            m = c8[f"{akey}__{pkey}"]
            cov = 100.0 * m["coverage_rate"]
            lo, hi = 100.0 * m["coverage_ci95"][0], 100.0 * m["coverage_ci95"][1]
            x_pts.append(nom + dx)
            y_pts.append(cov)
            elo.append(max(cov - lo, 0.0))
            ehi.append(max(hi - cov, 0.0))
        ax.errorbar(
            x_pts, y_pts, yerr=[elo, ehi], fmt=f"-{mk}", color=col, lw=1.3, ms=4.3,
            capsize=2.5, elinewidth=1.0, label=plbl, zorder=4
        )
    ax.set_xlim(88.5, 100.5)
    ax.set_ylim(88.5, 100.5)
    ax.set_xticks([90, 95, 99])
    ax.set_xticklabels(["90%", "95%", "99%"])
    ax.set_xlabel("Nominal confidence $1{-}\\alpha$")
    ax.set_ylabel("Empirical coverage (%)")
    ax.text(
        89.1, 96.3, "9,000 adaptive runs\nCert. error $\\leq 0.2\\%$",
        fontsize=6.5, color=PALETTE["navy"],
        bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#CCCCCC", lw=0.5, alpha=0.9),
    )
    ax.legend(frameon=False, loc="lower right", fontsize=6.4)
    ax.grid(True, color="#E5E8E8", lw=0.5)
    set_panel_title(ax, "a", "Optional-stopping coverage (Check 8)")

    # --- Panel b: Cost sensitivity to tolerance, c0 overhead, & batch size ---
    ax = axes[0, 1]
    despine(ax)
    c7 = rob["check7_tolerance_tradeoff"]
    c5 = rob["check5_cost_overhead"]
    c6 = rob["check6_batch_size"]

    labels_b = [
        "$\\varepsilon{=}5\\%$", "$10\\%$", "$20\\%$",
        "$c_0{=}0$", "$c_0{=}1$", "$c_0{=}5$",
        "$N_a{=}16$", "$32$", "$64$", "$128$",
    ]
    x_pos = np.array([0.0, 0.85, 1.7, 2.85, 3.7, 4.55, 5.7, 6.55, 7.4, 8.25])
    vals_lag3 = [
        c7["tol_5pct"]["lag3_v75"]["decision_oriented"]["median_cost"],
        c7["tol_10pct"]["lag3_v75"]["decision_oriented"]["median_cost"],
        c7["tol_20pct"]["lag3_v75"]["decision_oriented"]["median_cost"],
        c5["c0_0"]["lag3_v75"]["decision_oriented"]["median_cost"],
        c5["c0_1"]["lag3_v75"]["decision_oriented"]["median_cost"],
        c5["c0_5"]["lag3_v75"]["decision_oriented"]["median_cost"],
        c6["batch_16"]["decision_oriented"]["median_cost"],
        c6["batch_32"]["decision_oriented"]["median_cost"],
        c6["batch_64"]["decision_oriented"]["median_cost"],
        c6["batch_128"]["decision_oriented"]["median_cost"],
    ]
    vals_ig = [
        c7["tol_5pct"]["lag3_v75"]["info_gain"]["median_cost"],
        c7["tol_10pct"]["lag3_v75"]["info_gain"]["median_cost"],
        c7["tol_20pct"]["lag3_v75"]["info_gain"]["median_cost"],
        c5["c0_0"]["lag3_v75"]["info_gain"]["median_cost"],
        c5["c0_1"]["lag3_v75"]["info_gain"]["median_cost"],
        c5["c0_5"]["lag3_v75"]["info_gain"]["median_cost"],
        c6["batch_16"]["info_gain"]["median_cost"],
        c6["batch_32"]["info_gain"]["median_cost"],
        c6["batch_64"]["info_gain"]["median_cost"],
        c6["batch_128"]["info_gain"]["median_cost"],
    ]
    wb = 0.34
    ax.bar(x_pos - wb / 2, vals_lag3, width=wb * 0.92, color=PALETTE["teal"], edgecolor="white", lw=0.4, label="Decision-oriented", zorder=3)
    ax.bar(x_pos + wb / 2, vals_ig, width=wb * 0.92, color=PALETTE["sky"], edgecolor="white", lw=0.4, label="Info-gain", zorder=3)
    ax.axvline(2.27, color="#CCCCCC", ls="--", lw=0.7)
    ax.axvline(5.12, color="#CCCCCC", ls="--", lw=0.7)
    ax.set_xticks(x_pos)
    ax.set_xticklabels(labels_b, fontsize=6.4, rotation=30, ha="right")
    ax.set_ylabel("Median cost (Lag-3, rounds)")
    ymax_b = max(max(vals_lag3), max(vals_ig))
    ax.set_ylim(0, ymax_b * 1.32)
    ax.grid(axis="y", color="#E5E8E8", lw=0.6, zorder=0)
    ax.text(0.85, ymax_b * 1.18, "Tolerance", ha="center", fontsize=6.4, fontweight="bold", color="#444444")
    ax.text(3.7, ymax_b * 1.18, "Overhead $c_0$", ha="center", fontsize=6.4, fontweight="bold", color="#444444")
    ax.text(7.0, ymax_b * 1.18, "Batch $N_a$", ha="center", fontsize=6.4, fontweight="bold", color="#444444")
    ax.legend(frameon=False, loc="upper left", bbox_to_anchor=(0.0, 0.87), fontsize=6.2)
    set_panel_title(ax, "b", "Cost sensitivity ($\\varepsilon$, $c_0$, $N_a$)")

    # --- Panel c: Robustness vs. out-of-family misspecification boundary (Checks 1-4) ---
    ax = axes[1, 0]
    despine(ax)
    c1 = rob["check1_model_misspecification"]
    c2 = rob["check2_offgrid_parameters"]
    c3 = rob["check3_unknown_readout"]
    c4 = rob["check4_prior_sensitivity"]

    rows_c = [
        ("Off-grid renewal (3 laws)", float(np.mean([v["decision_oriented"]["mean_rel_excess_pct"] for v in c2.values()])),
         100.0 * float(np.mean([v["decision_oriented"]["cert_valid_rate"] for v in c2.values()])), PALETTE["teal"]),
        ("Readout-aware ($q{=}2$–$10\\%$)", float(np.mean([c3[k]["readout_aware_decision_oriented"]["mean_rel_excess_pct"] for k in c3])),
         100.0 * float(np.mean([c3[k]["readout_aware_decision_oriented"]["cert_valid_rate"] for k in c3])), PALETTE["blue"]),
        ("85%-wrong prior", float(np.mean([c4[k]["adversarial_85pct_wrong"]["mean_rel_excess_pct"] for k in c4])),
         100.0 * float(np.mean([c4[k]["adversarial_85pct_wrong"]["cert_valid_rate"] for k in c4])), PALETTE["sky"]),
        ("Non-renewal HMM (misspec.)", c1["nonrenewal_regime_hmm"]["kt_adequacy_001"]["decision_oriented"]["mean_rel_excess_pct"],
         100.0 * (c1["nonrenewal_regime_hmm"]["kt_adequacy_001"]["decision_oriented"]["cert_valid_rate"] or 0.0), PALETTE["orange"]),
        ("Persistent burst (misspec.)", c1["persistent_burst_hmm"]["kt_adequacy_001"]["decision_oriented"]["mean_rel_excess_pct"],
         100.0 * (c1["persistent_burst_hmm"]["kt_adequacy_001"]["decision_oriented"]["cert_valid_rate"] or 0.0), PALETTE["amber"]),
        ("Renewal mixture (misspec.)", c1["mixture_mem_lag3"]["kt_adequacy_001"]["decision_oriented"]["mean_rel_excess_pct"],
         100.0 * (c1["mixture_mem_lag3"]["kt_adequacy_001"]["decision_oriented"]["cert_valid_rate"] or 0.0), PALETTE["red"]),
        ("Ideal lib. on noisy readout", float(np.mean([c3[k]["misspecified_ideal_lib_guarded"]["mean_rel_excess_pct"] for k in c3])),
         0.0, "#7B241C"),
    ]
    yc = np.arange(len(rows_c))[::-1]
    ex_vals = [max(r[1], 0.03) for r in rows_c]
    cols_c = [r[3] for r in rows_c]
    ax.barh(yc, ex_vals, height=0.60, color=cols_c, alpha=0.9, edgecolor="white", lw=0.4, zorder=3)
    ax.set_xscale("log")
    ax.set_xlim(0.02, 5e4)
    ax.set_xticks([1e-1, 1e0, 1e1, 1e2, 1e3])
    ax.axvline(10.0, color="#666666", ls=":", lw=0.9)
    ax.set_yticks(yc)
    ax.set_yticklabels([r[0] for r in rows_c], fontsize=6.6)
    ax.set_xlabel("Mean relative excess logical risk (%)")
    ax.grid(axis="x", color="#E5E8E8", lw=0.6, zorder=0)
    for y_i, (_, ex, cval, _) in zip(yc, rows_c):
        ax.text(max(ex, 0.03) * 1.22, y_i, f"{ex:.2f}% ({cval:.0f}% ok)", va="center", ha="left", fontsize=5.9, color="#222222")
    set_panel_title(ax, "c", "Robustness vs. misspecification (Checks 1–4)")

    # --- Panel d: Maximum-horizon abstention & witness non-identifiability (Check 9) ---
    ax = axes[1, 1]
    despine(ax)
    c9 = rob["check9_max_horizon_abstention"]
    c7_ref = rob["check7_tolerance_tradeoff"]["tol_10pct"]["lag3_v75"]["decision_oriented"]

    scenarios = [
        ("Witness ($T_{\\max}{=}2$)", c9["witness_T2_only"]),
        ("Lag-3 ($T_{\\max}{=}2$)", c9["lag3_capped_Tmax2"]),
        ("Lag-3 ($T_{\\max}{=}3$)", c9["lag3_capped_Tmax3"]),
        ("Lag-3 ($T_{\\max}{=}6$)", c7_ref),
    ]
    yd = np.arange(len(scenarios))[::-1]
    for y_i, (lbl, m) in zip(yd, scenarios):
        sr = m["stop_reasons"]
        n_rep = float(m["replicates"])
        f_cert_ok = 100.0 * sr.get("certified", 0) / n_rep if (m.get("cert_valid_rate") or 0.0) > 0.5 else 0.0
        f_cert_bad = 100.0 * sr.get("certified", 0) / n_rep if (m.get("cert_valid_rate") or 0.0) <= 0.5 else 0.0
        f_noinfo = 100.0 * sr.get("no_informative_action", 0) / n_rep
        f_budget = 100.0 * sr.get("budget_exhausted", 0) / n_rep
        left = 0.0
        for val, col in [
            (f_cert_ok, PALETTE["teal"]),
            (f_noinfo, PALETTE["blue"]),
            (f_budget, PALETTE["slate"]),
            (f_cert_bad, PALETTE["red"]),
        ]:
            if val > 0:
                ax.barh(y_i, val, left=left, height=0.55, color=col, edgecolor="white", lw=0.4, zorder=3)
                if val >= 15:
                    ax.text(left + val / 2, y_i, f"{val:.1f}%", va="center", ha="center", fontsize=6.6, color="white", fontweight="bold")
                left += val
    handles = [
        mpl.patches.Patch(color=PALETTE["teal"], label="Validly certified"),
        mpl.patches.Patch(color=PALETTE["blue"], label="Abstained: uninformative"),
        mpl.patches.Patch(color=PALETTE["slate"], label="Abstained: budget cap"),
        mpl.patches.Patch(color=PALETTE["red"], label="False cert. (0.5%)"),
    ]
    ax.set_yticks(yd)
    ax.set_yticklabels([s[0] for s in scenarios], fontsize=6.9)
    ax.set_xlim(0, 102)
    ax.set_xlabel("Share of 200 replicates (%)")
    ax.legend(handles=handles, frameon=False, loc="upper center", bbox_to_anchor=(0.48, -0.25), ncol=2, fontsize=6.1, columnspacing=1.0)
    set_panel_title(ax, "d", "Horizon-capped abstention (Check 9)")

    _save(fig, out_dir, "figS11_adaptive_robustness")


def build_figS12(results_dir: Path, out_dir: Path) -> None:
    """Supplementary Fig. S12: Independent cross-hardware validation across IBM, Rigetti, and Google."""
    xhw = json.loads((results_dir / "cross_hardware_validation.json").read_text())
    conds = xhw["conditions"]
    by_id = {c["condition_id"]: c for c in conds}

    fig = plt.figure(figsize=(7.65, 5.95))
    outer = fig.add_gridspec(2, 2, wspace=0.38, hspace=0.44)

    # --- Panel a: Temporal correlation spectra across 3 hardware vendors ---
    ax = fig.add_subplot(outer[0, 0])
    despine(ax)
    spec_reps = [
        ("ibm_pittsburgh_d11_r11", "IBM Pitt. ($d{=}11$)", PALETTE["teal"], "o", "-"),
        ("ibm_kingston_d9_r9", "IBM King. ($d{=}9$)", PALETTE["blue"], "s", "-"),
        ("rigetti_without_resets_r24", "Rigetti (no reset)", PALETTE["orange"], "^", "-"),
        ("rigetti_with_resets_r24", "Rigetti (w/ reset)", PALETTE["amber"], "v", "--"),
        ("g25_walk_d3_X_r48", "Google walk ($d{=}3$)", PALETTE["purple"], "D", "-."),
        ("g24_willow_d7_Z_r70", "Google Willow ($d{=}7$)", PALETTE["slate"], "P", ":"),
    ]
    for cid, lbl, col, mk, ls in spec_reps:
        if cid not in by_id:
            continue
        sp = by_id[cid]["temporal_stats"]["spectrum"]
        ks = sorted(int(k) for k in sp.keys() if 1 <= int(k) <= 8)
        ys = [max(abs(sp[str(k)]), 1e-4) for k in ks]
        ax.plot(ks, ys, ls=ls, marker=mk, ms=3.5, lw=1.35, color=col, label=lbl)
    ax.set_yscale("log")
    ax.set_xticks(range(1, 9))
    ax.set_xlim(0.7, 8.3)
    ax.set_ylim(2e-4, 3.2)
    ax.set_xlabel("Temporal lag $\\Delta t$ (rounds)")
    ax.set_ylabel("Mean detector $|r(\\Delta t)|$")
    ax.grid(True, which="major", color="#E5E8E8", lw=0.6)
    ax.text(
        0.97, 0.05, "Renewal < 2-state HMM\nlog-loss: 45/46 cond.",
        transform=ax.transAxes, ha="right", va="bottom", fontsize=6.1,
        bbox=dict(boxstyle="round,pad=0.25", fc="#F4F6F7", ec="#CCCCCC", lw=0.5),
    )
    ax.legend(frameon=False, loc="upper center", ncol=2, fontsize=5.7, columnspacing=0.8, handlelength=1.5)
    set_panel_title(ax, "a", "Vendor correlation spectra")

    # --- Panel b: Split cleanly into Rigetti reset intervention (left) + IBM per-chain gains (right) ---
    sub_b = outer[0, 1].subgridspec(1, 2, wspace=0.40, width_ratios=[1.25, 1.0])
    ax_rig = fig.add_subplot(sub_b[0, 0])
    despine(ax_rig)
    r_no = sorted([c for c in conds if c["manufacturer"] == "Rigetti" and c["intervention"] == "without_resets"], key=lambda x: x["rounds"])
    r_yes = sorted([c for c in conds if c["manufacturer"] == "Rigetti" and c["intervention"] == "with_resets"], key=lambda x: x["rounds"])
    for sub, lbl, col, mk, ls in [
        (r_no, "No reset", PALETTE["orange"], "o", "-"),
        (r_yes, "With reset", PALETTE["blue"], "s", "--"),
    ]:
        xs = [c["rounds"] for c in sub]
        ys = [c["contrasts"]["order1_vs_order2"]["gain_pp"] for c in sub]
        elo = [ys[i] - sub[i]["contrasts"]["order1_vs_order2"]["ci95_lo_pp"] for i in range(len(sub))]
        ehi = [sub[i]["contrasts"]["order1_vs_order2"]["ci95_hi_pp"] - ys[i] for i in range(len(sub))]
        ax_rig.errorbar(xs, ys, yerr=[elo, ehi], fmt=f"{ls}{mk}", color=col, lw=1.35, ms=3.8, capsize=2.2, label=lbl, zorder=4)
    ax_rig.axhline(0.0, color="#666666", ls=":", lw=0.8)
    ax_rig.set_xlabel("Ankaa-2 rounds $r$", fontsize=7.6)
    ax_rig.set_ylabel("Lag-2 gain (pp)", fontsize=7.6)
    ax_rig.set_xlim(6, 28)
    ax_rig.set_ylim(-0.45, 2.25)
    ax_rig.set_xticks([8, 12, 16, 20, 24])
    ax_rig.grid(axis="y", color="#E5E8E8", lw=0.6)
    ax_rig.legend(frameon=False, loc="upper left", fontsize=6.0)
    set_panel_title(ax_rig, "b", "Reset intervention & IBM gains")

    ax_ibm = fig.add_subplot(sub_b[0, 1])
    despine(ax_ibm)
    ibm_devs = [("ibm_kingston", "King.", PALETTE["teal"]), ("ibm_pittsburgh", "Pitt.", PALETTE["navy"]), ("ibm_fez", "Fez", PALETTE["sky"])]
    ds_ibm = [5, 7, 9, 11]
    xi = np.arange(len(ds_ibm))
    wi = 0.26
    for idx, (dev, dlbl, col) in enumerate(ibm_devs):
        rels = []
        for d in ds_ibm:
            c = by_id[f"{dev}_d{d}_r{d}"]
            rels.append(100.0 * c["contrasts"]["order1_vs_best_ext"]["gain_pp"] / c["memory_order_sweep_pct"]["order_1"])
        ax_ibm.bar(xi + (idx - 1) * wi, rels, width=wi * 0.9, color=col, edgecolor="white", lw=0.3, label=dlbl, zorder=3)
    ax_ibm.set_xticks(xi)
    ax_ibm.set_xticklabels(["5", "7", "9", "11"])
    ax_ibm.set_xlabel("IBM rep. $d$", fontsize=7.6)
    ax_ibm.set_ylabel("Rel. gain (%)", fontsize=7.6)
    ax_ibm.set_ylim(0, 52)
    ax_ibm.grid(axis="y", color="#E5E8E8", lw=0.6, zorder=0)
    ax_ibm.legend(frameon=False, loc="upper center", ncol=3, fontsize=5.3, handlelength=0.8, columnspacing=0.5, handletextpad=0.3)

    # --- Panel c: Cross-hardware 5-indicator predictive ranking (46 conditions) ---
    ax = fig.add_subplot(outer[1, 0])
    despine(ax)
    pa = xhw["predictive_indicator_analysis"]["indicators"]
    ind_order = [
        ("predictive_logloss_gain", "Predictive log-loss"),
        ("lag2_autocorr", "Lag-2 autocorr. $|r(2)|$"),
        ("integrated_autocorr", "Integrated $\\sum |r|$"),
        ("adaptive_acquisition_utility", "Adaptive acq. utility"),
        ("estimated_logical_regret_pp", "Synthetic DEM regret"),
    ]
    yc = np.arange(len(ind_order))[::-1]
    cols_ind = [PALETTE["teal"], PALETTE["blue"], PALETTE["sky"], PALETTE["purple"], PALETTE["orange"]]
    for y_i, (ikey, ilbl), col in zip(yc, ind_order, cols_ind):
        m = pa[ikey]
        rho = m["spearman_rho_abs_pp"]
        lo, hi = m["spearman_ci95_abs_pp"]
        ax.barh(y_i, rho, height=0.50, color=col, alpha=0.86, edgecolor="white", lw=0.4, zorder=3)
        ax.errorbar([rho], [y_i], xerr=[[rho - lo], [hi - rho]], fmt="none", ecolor="#222222", elinewidth=1.05, capsize=2.3, zorder=4)
        ax.text(hi + 0.02, y_i, f"$\\rho={rho:.3f}$", va="center", ha="left", fontsize=6.4, fontweight="bold", color="#222222")
    ax.set_yticks(yc)
    ax.set_yticklabels([lbl for _, lbl in ind_order], fontsize=6.9)
    ax.set_xlim(0.0, 1.12)
    ax.set_ylim(-1.15, 4.55)
    ax.set_xlabel("Spearman $\\rho$ vs. held-out gain (95% CI)")
    ax.grid(axis="x", color="#E5E8E8", lw=0.6, zorder=0)
    xf = xhw["predictive_indicator_analysis"]["cross_device_transfer"]
    ax.text(
        0.02, 0.04,
        f"Zero-shot transfer: {100*xf['train_IBM_to_unseen']['selection_accuracy']:.0f}% (IBM$\\to$), "
        f"{100*xf['train_Rigetti_to_unseen']['selection_accuracy']:.0f}% (Rig.$\\to$), "
        f"{100*xf['train_Google_to_unseen']['selection_accuracy']:.0f}% (Goog.$\\to$)",
        transform=ax.transAxes, ha="left", va="bottom", fontsize=5.8,
        bbox=dict(boxstyle="round,pad=0.22", fc="#F4F6F7", ec="#CCCCCC", lw=0.5),
    )
    set_panel_title(ax, "c", "Predictive indicator ranking (46 cond.)")

    # --- Panel d: Scatter of predictive log-loss gain vs actual held-out decoding gain ---
    ax = fig.add_subplot(outer[1, 1])
    despine(ax)
    groups_d = [
        ("IBM Heron (rep.)", lambda c: c["manufacturer"] == "IBM", PALETTE["teal"], "o"),
        ("Rigetti (no reset)", lambda c: c["manufacturer"] == "Rigetti" and c["intervention"] == "without_resets", PALETTE["orange"], "^"),
        ("Rigetti (w/ reset)", lambda c: c["manufacturer"] == "Rigetti" and c["intervention"] == "with_resets", PALETTE["blue"], "v"),
        ("Google static / stab.", lambda c: c["manufacturer"] == "Google" and not c["condition_id"].startswith("g25_"), PALETTE["slate"], "s"),
        ("Google dynamic (2025)", lambda c: c["manufacturer"] == "Google" and c["condition_id"].startswith("g25_"), PALETTE["purple"], "D"),
    ]
    for glbl, pred, col, mk in groups_d:
        sub = [c for c in conds if pred(c)]
        xs = [1e3 * c["predictive_indicators"]["predictive_logloss_gain"] for c in sub]
        ys = [c["predictive_indicators"]["actual_heldout_gain_pp"] for c in sub]
        ax.scatter(xs, ys, s=28, c=col, marker=mk, alpha=0.88, edgecolors="white", linewidths=0.45, label=glbl, zorder=4)

    ax.axhline(0.0, color="#666666", ls=":", lw=0.85)
    ax.axvline(0.0, color="#666666", ls=":", lw=0.85)
    ax.set_xlabel("Out-of-sample predictive log-loss gain (mnats)")
    ax.set_ylabel("Held-out decoding gain vs. lag-1 (pp)")
    ax.set_xlim(-0.35, 8.4)
    ax.set_ylim(-1.15, 2.25)
    ax.grid(True, color="#E5E8E8", lw=0.6, zorder=0)
    r_val = pa["predictive_logloss_gain"]["pearson_r_abs_pp"]
    rho_val = pa["predictive_logloss_gain"]["spearman_rho_abs_pp"]
    ax.text(
        0.97, 0.05,
        f"Pearson $r={r_val:.3f}$\nSpearman $\\rho={rho_val:.3f}$",
        transform=ax.transAxes, ha="right", va="bottom", fontsize=6.4, fontweight="bold",
        color=PALETTE["navy"],
        bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#CCCCCC", lw=0.5, alpha=0.9),
    )
    ax.legend(frameon=False, loc="upper left", fontsize=5.9)
    set_panel_title(ax, "d", "Log-loss gain vs. held-out recovery")

    _save(fig, out_dir, "figS12_cross_hardware_validation")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--results-dir", type=Path, default=DEFAULT_RESULTS_DIR)
    parser.add_argument("--out-dir", type=Path, default=DEFAULT_OUT_DIR)
    parser.add_argument(
        "--only",
        nargs="+",
        choices=["figS10", "figS11", "figS12"],
        default=["figS10", "figS11", "figS12"],
    )
    args = parser.parse_args()

    builders = {
        "figS10": build_figS10,
        "figS11": build_figS11,
        "figS12": build_figS12,
    }
    for name in args.only:
        print(f"Generating {name}...", flush=True)
        builders[name](args.results_dir, args.out_dir)
        print(f"  wrote {args.out_dir / (name + '*.pdf')}", flush=True)


if __name__ == "__main__":
    main()
