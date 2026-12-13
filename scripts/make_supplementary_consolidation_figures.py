#!/usr/bin/env python3
"""Generate publication-quality supplementary consolidation figures directly from ``results/*.json``.

Figures produced:
  - ``figS13_robust_and_bounds.pdf`` (Section F consolidation: Experiments 15 & 16):
      a. Synthetic misspecification rescue & withheld OOF abstention across v0-v3 (Exp. 15)
      b. Conventional stopping baselines (TV/KL/param tol) vs. decision-oriented stopping
         and Theorem S5 KL calibration cost lower bounds (Exps. 15 & 16)
      c. Theorem S4 uncertainty-aware cross-decoding risk certification across N=2k, 8k, 32k (Exp. 16)
      d. Cross-hardware safety guard & hybrid labeled calibration gate across 4 hardware suites (Exp. 15)
  - ``figS14_nested_rigetti_conditional.pdf`` (Section G consolidation: Experiments 17, 18 & 19):
      a. Nested 40/20/40 validation on 9 untouched confirmatory IBM Heron configs with
         snapshot-clustered 95% CIs (Exp. 17)
      b. Rigetti Ankaa-2 reset interaction Delta_reset(r), circuit-native M(p) decomposition,
         and soft-readout MWPM control across r=8..24 (Exp. 18)
      c. Capacity-matched K-state Baum-Welch EM HMM (K=2,4,8) vs. elapsed-age renewal and
         phase-conditioned Markov forecasting across 8 multi-vendor conditions (Exp. 19)
      d. Pooled vs. vendor-demeaned, LOPO (8 devices), and LOCFO (5 circuit families)
         predictive Spearman rho across all 46 cross-hardware conditions (Exp. 19)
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
    "xtick.labelsize": 7.3,
    "ytick.labelsize": 7.3,
    "legend.fontsize": 6.8,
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


def build_figS14(results_dir: Path, out_dir: Path) -> None:
    """Supplementary Fig. S14: Nested IBM confirmation, Rigetti reset/soft control, HMMs & LOPO."""
    nest = json.loads((results_dir / "nested_cross_hardware.json").read_text())
    rig = json.loads((results_dir / "rigetti_reset_intervention.json").read_text())
    cond = json.loads((results_dir / "conditional_hardware_prediction.json").read_text())

    fig, axes = plt.subplots(2, 2, figsize=(11.4, 8.2), gridspec_kw={"wspace": 0.30, "hspace": 0.38})

    # ------------------------------------------------------------------
    # Panel a: Untouched confirmatory IBM configs (9 configs, snapshot-clustered CIs)
    # ------------------------------------------------------------------
    ax = axes[0, 0]
    despine(ax)
    ibm_conf = [r for r in nest["ibm_conditions"] if r["split_role"] == "untouched_confirmatory"]
    dev_order = {"ibm_kingston": 0, "ibm_pittsburgh": 1, "ibm_fez": 2}
    cfg_order = {"d9_r7": 0, "d11_r7": 1, "d11_r9": 2}
    ibm_conf.sort(key=lambda r: (dev_order.get(r["device"], 9), cfg_order.get(r["config"], 9)))

    labels_a = []
    unlab_v, unlab_lo, unlab_hi = [], [], []
    vallab_v, vallab_lo, vallab_hi = [], [], []
    oracle_v = []
    for r in ibm_conf:
        short_dev = r["device"].replace("ibm_", "")[:4].capitalize()
        labels_a.append(f"{short_dev} {r['config']} ({r['n_snapshots']}s)")
        u = r["frozen_unlabeled_vs_order1"]
        vl = r["frozen_val_labeled_vs_order1"]
        unlab_v.append(u["gain_pp"])
        unlab_lo.append(max(0.0, u["gain_pp"] - u["cluster_ci95_pp"][0]))
        unlab_hi.append(max(0.0, u["cluster_ci95_pp"][1] - u["gain_pp"]))
        vallab_v.append(vl["gain_pp"])
        vallab_lo.append(max(0.0, vl["gain_pp"] - vl["cluster_ci95_pp"][0]))
        vallab_hi.append(max(0.0, vl["cluster_ci95_pp"][1] - vl["gain_pp"]))
        oracle_v.append(r["retrospective_oracle_gain_pp"])

    y = np.arange(len(labels_a))
    h = 0.35
    ax.axvline(0.0, color="#444444", lw=0.8, ls="--")
    ax.barh(y - h / 2, unlab_v, height=h, color=PALETTE["blue"], alpha=0.88, label="Frozen unlabeled selector")
    ax.errorbar(
        unlab_v, y - h / 2, xerr=[unlab_lo, unlab_hi],
        fmt="none", ecolor=PALETTE["navy"], elinewidth=1.0, capsize=2.0,
    )
    ax.barh(y + h / 2, vallab_v, height=h, color=PALETTE["teal"], alpha=0.88, label="Frozen val-labeled selector")
    ax.errorbar(
        vallab_v, y + h / 2, xerr=[vallab_lo, vallab_hi],
        fmt="none", ecolor="#0B5345", elinewidth=1.0, capsize=2.0,
    )
    ax.scatter(oracle_v, y, marker="D", s=24, color=PALETTE["orange"], zorder=5, label="Retrospective oracle")

    ax.axhline(2.5, color="#D5D8DC", lw=0.7, ls="-")
    ax.axhline(5.5, color="#D5D8DC", lw=0.7, ls="-")
    ax.set_yticks(y)
    ax.set_yticklabels(labels_a, fontsize=6.9)
    ax.invert_yaxis()
    ax.set_xlabel("Final held-out gain vs. lag-1 (pp; snapshot-clustered 95% CI)")
    ax.set_xlim(-0.30, 1.82)
    ax.grid(axis="x", alpha=0.22, lw=0.5)
    ax.legend(loc="lower right", frameon=True, facecolor="white", framealpha=0.92, fontsize=6.5)
    ax.text(
        0.98, 0.42,
        "Untouched IBM (9c, 967k shots)\n6/6 King./Pitt. CIs > 0\nVal-lab: +0.280 vs +0.309 oracle",
        transform=ax.transAxes, ha="right", va="center", fontsize=6.5,
        bbox=dict(boxstyle="round,pad=0.3", fc="#F4F6F7", ec="#BDC3C7", lw=0.6),
    )
    set_panel_title(ax, "a", "Nested 40/20/40 validation on untouched IBM snapshots")

    # ------------------------------------------------------------------
    # Panel b: Rigetti Ankaa-2 reset interaction, native M(p) & soft-IQ control
    # ------------------------------------------------------------------
    ax = axes[0, 1]
    despine(ax)
    matched_r = [8, 12, 16, 20, 24]
    by_key = {(c["arm"], c["rounds"]): c for c in rig["circuits"]}

    no_12 = [by_key[("without_resets", r)]["hard_contrasts_full50k"]["order1_vs_order2"]["delta_pp"] for r in matched_r]
    no_12_lo = [no_12[i] - by_key[("without_resets", r)]["hard_contrasts_full50k"]["order1_vs_order2"]["boot_ci95_pp"][0] for i, r in enumerate(matched_r)]
    no_12_hi = [by_key[("without_resets", r)]["hard_contrasts_full50k"]["order1_vs_order2"]["boot_ci95_pp"][1] - no_12[i] for i, r in enumerate(matched_r)]

    no_nat = [by_key[("without_resets", r)]["hard_contrasts_full50k"]["order1_vs_circuit_native"]["delta_pp"] for r in matched_r]
    yes_12 = [by_key[("with_resets", r)]["hard_contrasts_full50k"]["order1_vs_order2"]["delta_pp"] for r in matched_r]
    yes_12_lo = [yes_12[i] - by_key[("with_resets", r)]["hard_contrasts_full50k"]["order1_vs_order2"]["boot_ci95_pp"][0] for i, r in enumerate(matched_r)]
    yes_12_hi = [by_key[("with_resets", r)]["hard_contrasts_full50k"]["order1_vs_order2"]["boot_ci95_pp"][1] - yes_12[i] for i, r in enumerate(matched_r)]

    no_soft12 = [by_key[("without_resets", r)]["soft_readout_control"]["lag2_beyond_soft_s1_vs_s2"]["delta_pp"] for r in matched_r]
    no_soft12_lo = [no_soft12[i] - by_key[("without_resets", r)]["soft_readout_control"]["lag2_beyond_soft_s1_vs_s2"]["boot_ci95_pp"][0] for i, r in enumerate(matched_r)]
    no_soft12_hi = [by_key[("without_resets", r)]["soft_readout_control"]["lag2_beyond_soft_s1_vs_s2"]["boot_ci95_pp"][1] - no_soft12[i] for i, r in enumerate(matched_r)]

    ax.axhline(0.0, color="#444444", lw=0.8, ls="--")
    ax.errorbar(
        matched_r, no_12, yerr=[no_12_lo, no_12_hi],
        fmt="-o", color=PALETTE["orange"], lw=1.6, ms=5.0, capsize=2.5,
        label="No resets: Hard lag-1 → lag-2",
    )
    ax.plot(
        matched_r, no_nat, "--s", color=PALETTE["amber"], lw=1.3, ms=4.5, mfc="white",
        label="No resets: Hard lag-1 → native $M(p)$",
    )
    ax.errorbar(
        matched_r, yes_12, yerr=[yes_12_lo, yes_12_hi],
        fmt="-o", color=PALETTE["blue"], lw=1.6, ms=5.0, capsize=2.5,
        label="With resets: Hard lag-1 → lag-2",
    )
    ax.errorbar(
        matched_r, no_soft12, yerr=[no_soft12_lo, no_soft12_hi],
        fmt=":^", color=PALETTE["teal"], lw=1.4, ms=5.0, capsize=2.5,
        label="No resets: lag-2 on top of Soft-IQ",
    )

    pool_h = rig["hard_interaction_50k"]["pooled"]
    sl_h = rig["hard_interaction_50k"]["duration_trend_slope_pp_per_round"]
    ax.text(
        0.03, 0.97,
        f"Hard $\\Delta_{{\\mathrm{{reset}}}} = +{pool_h['delta_reset_pp']:.3f}$ pp "
        f"[{pool_h['delta_reset_ci95_pp'][0]:.2f}, {pool_h['delta_reset_ci95_pp'][1]:.2f}]\n"
        f"Slope: $+{sl_h['delta_reset_slope_pp_per_r']:.3f}$ pp/round ($p={sl_h['boot_p_two']:.3f}$)\n"
        f"Soft-IQ alone cuts err. $+3.95$–$5.03$ pp",
        transform=ax.transAxes, ha="left", va="top", fontsize=6.4,
        bbox=dict(boxstyle="round,pad=0.3", fc="#FEF9E7", ec="#F5B041", lw=0.6),
    )
    ax.set_xticks(matched_r)
    ax.set_xlabel("Circuit duration $r$ (syndrome rounds)")
    ax.set_ylabel("Logical error reduction (pp)")
    ax.set_ylim(-1.62, 2.35)
    ax.grid(alpha=0.22, lw=0.5)
    ax.legend(loc="lower right", frameon=True, facecolor="white", framealpha=0.95, fontsize=6.2, ncol=1)
    set_panel_title(ax, "b", "Rigetti Ankaa-2 reset interaction & soft-IQ decomposition")

    # ------------------------------------------------------------------
    # Panel c: Capacity-matched K-state Baum-Welch HMM vs Renewal & Phase-Markov
    # ------------------------------------------------------------------
    ax = axes[1, 0]
    despine(ax)
    cap = cond["capacity_matched_hmm_comparison"]
    short_names = {
        "ibm_kingston_d7_r7": "IBM King.\nd7r7",
        "ibm_pittsburgh_d7_r7": "IBM Pitt.\nd7r7",
        "ibm_fez_d7_r7": "IBM Fez\nd7r7",
        "rigetti_without_resets_r20": "Rigetti\nno-rst r20",
        "rigetti_with_resets_r20": "Rigetti\nrst r20",
        "g24_willow_d5_Z_r50": "Willow\nd5 Z",
        "g25_walk_d5_Z_r48": "Walk\nd5 Z",
        "g25_iswp_d5_Z_r48": "iSWAP\nd5 Z",
    }
    x = np.arange(len(cap))
    w = 0.25
    g_ren = [1e3 * (r["models"]["lag1_markov"]["nll"] - r["models"]["renewal_age"]["nll"]) for r in cap]
    g_hmm = [1e3 * (r["models"]["lag1_markov"]["nll"] - r["models"][r["best_hmm"]]["nll"]) for r in cap]
    g_ph2 = [1e3 * (r["models"]["lag1_markov"]["nll"] - r["models"]["phase2_lag2_markov"]["nll"]) for r in cap]

    ax.axhline(0.0, color="#444444", lw=0.8, ls="--")
    ax.bar(x - w, g_ren, width=w, color=PALETTE["blue"], label="Elapsed-age renewal")
    ax.bar(x, g_hmm, width=w, color=PALETTE["purple"], label="Best EM HMM ($K\\in\\{2,4,8\\}$)")
    ax.bar(x + w, g_ph2, width=w, color=PALETTE["teal"], label="Phase-2 lag-2 Markov")

    # Annotate which K won for HMM where HMM > Renewal
    for i, r in enumerate(cap):
        if g_hmm[i] > g_ren[i] + 0.05:
            k_lbl = r["best_hmm"].replace("hmm_", "").upper()
            ax.text(x[i], max(g_hmm[i], 0.0) + 0.25, k_lbl, ha="center", va="bottom", fontsize=6.0, color=PALETTE["purple"], fontweight="bold")

    ax.set_xticks(x)
    ax.set_xticklabels([short_names.get(r["condition_id"], r["condition_id"]) for r in cap], fontsize=6.4)
    ax.set_ylabel("Held-out NLL gain over lag-1 (mnats)")
    ax.set_ylim(-5.5, 13.0)
    ax.grid(axis="y", alpha=0.22, lw=0.5)
    ax.legend(loc="upper right", frameon=True, facecolor="white", framealpha=0.92, fontsize=6.4)
    ax.text(
        0.02, 0.04,
        "Renewal beats capacity-matched HMM on 4/8;\nHMM ($K{=}4,8$) wins 4/8 (esp. Pitt. & Rig.-rst)",
        transform=ax.transAxes, ha="left", va="bottom", fontsize=6.3,
        bbox=dict(boxstyle="round,pad=0.28", fc="#F4F6F7", ec="#BDC3C7", lw=0.6),
    )
    set_panel_title(ax, "c", "Capacity-matched EM HMM vs. renewal forecasting")

    # ------------------------------------------------------------------
    # Panel d: Pooled vs Vendor-Demeaned, LOPO, LOCFO Spearman rho
    # ------------------------------------------------------------------
    ax = axes[1, 1]
    despine(ax)
    cp = cond["conditional_prediction"]
    ind_order = [
        ("predictive_logloss_gain", "Pred.\nLL gain"),
        ("lag2_autocorr", "Lag-2\n$|r(2)|$"),
        ("integrated_autocorr", "Integ.\nAC"),
        ("estimated_logical_regret_pp", "Synth.\nregret"),
        ("adaptive_acquisition_utility", "Acq.\nutility"),
    ]
    xi = np.arange(len(ind_order))
    wb = 0.19
    v_pool = [cp["within_strata"]["pooled_all_46"]["indicators"][k]["spearman_rho_best_ext"] for k, _ in ind_order]
    v_dm = [cp["vendor_demeaned_pooled"][k]["spearman_rho_best_ext"] for k, _ in ind_order]
    v_lopo = [cp["lopo_device_best_ext"]["models"][f"univariate_{k}"]["oof_spearman_rho"] for k, _ in ind_order]
    v_locfo = [cp["locfo_family_best_ext"]["models"][f"univariate_{k}"]["oof_spearman_rho"] for k, _ in ind_order]

    ax.axhline(0.0, color="#444444", lw=0.8)
    ax.bar(xi - 1.5 * wb, v_pool, width=wb, color=PALETTE["navy"], label="Pooled (46c)")
    ax.bar(xi - 0.5 * wb, v_lopo, width=wb, color=PALETTE["blue"], label="LOPO (8 devices)")
    ax.bar(xi + 0.5 * wb, v_locfo, width=wb, color=PALETTE["sky"], label="LOCFO (5 families)")
    ax.bar(xi + 1.5 * wb, v_dm, width=wb, color=PALETTE["orange"], label="Vendor-demeaned")

    ax.set_xticks(xi)
    ax.set_xticklabels([lbl for _, lbl in ind_order], fontsize=7.0)
    ax.set_ylabel("Spearman rank correlation $\\rho$")
    ax.set_ylim(-0.04, 1.15)
    ax.grid(axis="y", alpha=0.22, lw=0.5)
    ax.legend(loc="upper center", frameon=True, facecolor="white", framealpha=0.94, fontsize=6.2, ncol=2)
    ax.text(
        0.98, 0.77,
        "Covariates: in-sample $R^2{=}0.754$\n"
        "but LOPO $\\rho{=}{+}0.13$, LOCFO ${-}0.25$\n"
        "Pred. LL LOPO/LOCFO AUROC = 0.996",
        transform=ax.transAxes, ha="right", va="top", fontsize=6.1,
        bbox=dict(boxstyle="round,pad=0.26", fc="#EBF5FB", ec="#85C1E9", lw=0.6),
    )
    set_panel_title(ax, "d", "Pooled vs. within-vendor & out-of-group transfer")

    _save(fig, out_dir, "figS14_nested_rigetti_conditional")
    print(f"Saved {out_dir / 'figS14_nested_rigetti_conditional.pdf'}")


def build_figS13(results_dir: Path, out_dir: Path) -> None:
    """Supplementary Fig. S13: Misspecification rescue, stopping baselines, Thm S4 & Thm S5."""
    rob = json.loads((results_dir / "robust_adaptive_calibration.json").read_text())
    bnd = json.loads((results_dir / "risk_matrix_and_info_bounds.json").read_text())

    fig, axes = plt.subplots(2, 2, figsize=(11.4, 8.2), gridspec_kw={"wspace": 0.30, "hspace": 0.38})

    # ------------------------------------------------------------------
    # Panel a: Synthetic misspecification rescue & withheld OOF abstention (Exp 15)
    # ------------------------------------------------------------------
    ax = axes[0, 0]
    despine(ax)
    syn = rob["part_a_b_synthetic_robustness"]
    gen_order = [
        ("nonrenewal_regime_hmm", "2-regime\nHMM"),
        ("persistent_burst_hmm", "Burst\nHMM"),
        ("mixture_mem_lag3", "Mem+Lag3\nmix"),
        ("noisy_readout_005_010", "Noisy\nreadout"),
        ("withheld_3state_cyclic_hmm", "Withheld\n3-st HMM"),
        ("withheld_asym_mix_lag1_lag4", "Withheld\nasym mix"),
        ("withheld_extreme_noisy_readout", "Withheld\next. RO"),
        ("infamily_lag3_v75", "In-family\nLag-3"),
    ]
    vars_plot = [
        ("v0_renewal_unguarded", "v0: Ren. unguarded", PALETTE["red"]),
        ("v1_renewal_lowdim_guard", "v1: Ren. + LD guard", PALETTE["amber"]),
        ("v2_heterogeneous_lowdim_guard", "v2: Het. + LD guard", PALETTE["blue"]),
        ("v3_heterogeneous_plus_ref_guard", "v3: Het. + LD + Ref", PALETTE["teal"]),
    ]
    xg = np.arange(len(gen_order))
    wb = 0.20
    for vi, (vk, vlbl, col) in enumerate(vars_plot):
        vals = [100.0 * syn[gk][vk]["spurious_cert_rate"] for gk, _ in gen_order]
        ax.bar(xg + (vi - 1.5) * wb, vals, width=wb, color=col, label=vlbl)

    ax.axvline(3.5, color="#7F8C8D", ls=":", lw=0.9)
    ax.axvline(6.5, color="#7F8C8D", ls=":", lw=0.9)
    ax.text(1.5, 103, "Prev. failed (4)", ha="center", va="bottom", fontsize=6.4, color="#555555", fontweight="bold")
    ax.text(5.0, 103, "Withheld OOF (3)", ha="center", va="bottom", fontsize=6.4, color="#555555", fontweight="bold")
    ax.text(7.0, 103, "Ctrl", ha="center", va="bottom", fontsize=6.4, color="#555555", fontweight="bold")
    ax.set_xticks(xg)
    ax.set_xticklabels([lbl for _, lbl in gen_order], fontsize=6.3)
    ax.set_ylabel("Spurious certification rate (%)")
    ax.set_ylim(0, 138)
    ax.grid(axis="y", alpha=0.22, lw=0.5)
    ax.legend(loc="upper center", frameon=True, facecolor="white", framealpha=0.94, fontsize=6.1, ncol=2)
    set_panel_title(ax, "a", "Spurious certification under misspecification & withheld OOF")

    # ------------------------------------------------------------------
    # Panel b: Conventional stopping baselines & Theorem S5 KL lower bound
    # ------------------------------------------------------------------
    ax = axes[0, 1]
    despine(ax)
    conv = rob["part_d_conventional_stopping_baselines"]
    lb_p03 = bnd["part_b_information_lower_bounds"]["multilag_T6_hardest_rival"]["0.030"]
    laws_b = [
        ("memoryless", "Mem."),
        ("lag2_v75", "Lag-2"),
        ("lag3_v75", "Lag-3"),
        ("lag5_v75", "Lag-5"),
    ]
    modes_b = [
        ("decision_oriented", "DO (dec. stop)", PALETTE["navy"]),
        ("info_gain_tv_001", "IG (TV≤0.01)", PALETTE["sky"]),
        ("info_gain_kl_5e4", "IG (KL≤5e-4)", PALETTE["amber"]),
        ("info_gain_param_tol_15", "IG (param tol)", PALETTE["purple"]),
        ("info_gain_single_law", "IG (single-law)", PALETTE["red"]),
    ]
    xb = np.arange(len(laws_b))
    wb = 0.16
    for mi, (mk, mlbl, col) in enumerate(modes_b):
        vals = [conv[lk][mk]["median_cost"] for lk, _ in laws_b]
        ax.bar(xb + (mi - 2.0) * wb, vals, width=wb, color=col, label=mlbl)
    # Overlay Theorem S5 lower bound markers
    lbs = [lb_p03[lk]["exact_kl_lower_bound_rounds"] for lk, _ in laws_b]
    ax.scatter(xb, lbs, marker="_", s=340, lw=2.6, color="#111111", zorder=6, label="Thm. S5 KL lower bound")
    for i, (lk, _) in enumerate(laws_b):
        rat = lb_p03[lk]["ratio_do_median_to_lb"]
        if rat is not None and i >= 2:
            ax.text(xb[i] - 2.0 * wb, conv[lk]["decision_oriented"]["median_cost"] * 1.15, f"{rat:.1f}×LB", ha="center", va="bottom", fontsize=6.0, fontweight="bold", color=PALETTE["navy"])
    ax.set_yscale("log")
    ax.set_xticks(xb)
    ax.set_xticklabels([lbl for _, lbl in laws_b], fontsize=7.2)
    ax.set_ylabel("Median calibration cost (rounds, log)")
    ax.set_ylim(10, 16000)
    ax.grid(axis="y", alpha=0.22, lw=0.5)
    ax.legend(loc="upper left", frameon=True, facecolor="white", framealpha=0.94, fontsize=5.9, ncol=2)
    set_panel_title(ax, "b", "Conventional stopping rules & Thm. S5 lower bound")

    # ------------------------------------------------------------------
    # Panel c: Theorem S4 risk-matrix uncertainty across N = 2k, 8k, 32k (d=5, 7)
    # ------------------------------------------------------------------
    ax = axes[1, 0]
    despine(ax)
    rm = bnd["part_a_risk_matrix_certification_audit"]
    d5_lad = rm["d5"]["ladder"]
    d7_lad = rm["d7"]["ladder"]
    ns5 = [2048, 8192, 32768]
    ns7 = [2048, 8192]

    def _mean_cert(lad: dict, n_list: list[int], mode: str) -> list[float]:
        out = []
        for n_rm in n_list:
            ep = lad[str(n_rm)]["adaptive_episodes"]
            out.append(100.0 * float(np.mean([v[mode]["certified_rate"] for v in ep.values()])))
        return out

    ax.plot(ns5, _mean_cert(d5_lad, ns5, "plugin_rel10"), "--o", color=PALETTE["slate"], lw=1.4, ms=5.0, label="$d{=}5$ Plug-in (uncorrected)")
    ax.plot(ns5, _mean_cert(d5_lad, ns5, "marginal_rel10"), "-s", color=PALETTE["red"], lw=1.6, ms=5.2, label="$d{=}5$ Thm. S4 Marginal ($0\\%$ all $N$)")
    ax.plot(ns5, _mean_cert(d5_lad, ns5, "paired_rel10"), "-o", color=PALETTE["teal"], lw=1.8, ms=5.6, label="$d{=}5$ Thm. S4 Paired ($\\varepsilon_{\\mathrm{rel}}{=}10\\%$)")
    ax.plot(ns7, _mean_cert(d7_lad, ns7, "paired_rel10"), ":^", color=PALETTE["blue"], lw=1.7, ms=5.6, label="$d{=}7$ Thm. S4 Paired ($\\varepsilon_{\\mathrm{rel}}{=}10\\%$)")
    ax.plot(ns7, _mean_cert(d7_lad, ns7, "paired_abs05pp"), "-.D", color=PALETTE["purple"], lw=1.4, ms=4.8, label="$d{=}7$ Thm. S4 Paired (comb. $+0.5$pp)")

    ax.set_xscale("log", base=2)
    ax.set_xticks(ns5)
    ax.set_xticklabels(["2,048", "8,192", "32,768"])
    ax.set_xlabel("Risk-matrix simulation shots per cell ($N_{\\mathrm{rm}}$)")
    ax.set_ylabel("Mean certification rate across 4 regimes (%)")
    ax.set_ylim(-6, 114)
    ax.grid(alpha=0.22, lw=0.5)
    ax.legend(loc="lower right", bbox_to_anchor=(0.99, 0.08), frameon=True, facecolor="white", framealpha=0.95, fontsize=5.9)
    ax.text(
        0.03, 0.84,
        "$d{=}11$ lag-2 ($R\\approx 0.29\\%$):\n"
        "• Comb. $+0.2$pp$+10\\%$: certifies at 8k\n"
        "• Pure $10\\%$ rel.: needs $\\approx 131$k shots",
        transform=ax.transAxes, ha="left", va="top", fontsize=5.9,
        bbox=dict(boxstyle="round,pad=0.26", fc="#FEF9E7", ec="#F5B041", lw=0.6),
    )
    set_panel_title(ax, "c", "Thm. S4 risk-matrix uncertainty: marginal vs. paired")

    # ------------------------------------------------------------------
    # Panel d: Hardware safety guard & hybrid labeled gate across 4 suites
    # ------------------------------------------------------------------
    ax = axes[1, 1]
    despine(ax)
    hw_rows = rob["part_c_hardware_safety_guards"]["conditions"]
    groups_d = [
        ("IBM King./Pitt.", [r for r in hw_rows if r["vendor"] == "IBM" and ("kingston" in r["label"] or "pittsburgh" in r["label"])]),
        ("IBM Fez", [r for r in hw_rows if r["vendor"] == "IBM" and "fez" in r["label"]]),
        ("Rig. no-rst", [r for r in hw_rows if r["vendor"] == "Rigetti" and "without_resets" in r["label"]]),
        ("Rig. rst", [r for r in hw_rows if r["vendor"] == "Rigetti" and "with_resets" in r["label"]]),
        ("Willow26\nSI1000", [r for r in hw_rows if r["vendor"] == "Google_Willow2026" and "SI1000" in r["label"]]),
        ("Willow26\nFreq", [r for r in hw_rows if r["vendor"] == "Google_Willow2026" and "Freq" in r["label"]]),
        ("Google\nDynamic", [r for r in hw_rows if r["vendor"] == "Google_Dynamic2025"]),
    ]
    xd = np.arange(len(groups_d))
    wb = 0.25
    u_unprot = [float(np.mean([r["unprotected_gain_vs_ref_pp"] for r in rs])) if rs else 0.0 for _, rs in groups_d]
    u_safe10 = [float(np.mean([r["unlabeled_safety_guard"]["eps_10"]["gain_vs_ref_pp"] for r in rs])) if rs else 0.0 for _, rs in groups_d]
    u_hyb = [float(np.mean([r["hybrid_labeled_gate"]["gain_vs_ref_pp"] for r in rs])) if rs else 0.0 for _, rs in groups_d]

    ax.axhline(0.0, color="#444444", lw=0.8)
    ax.bar(xd - wb, u_unprot, width=wb, color=PALETTE["red"], alpha=0.85, label="Unprotected lag-2/3")
    ax.bar(xd, u_safe10, width=wb, color=PALETTE["blue"], alpha=0.88, label="Unlabeled Prop. S3 ($U_{\\mathrm{dis}} \\leq 1.0\\%$)")
    ax.bar(xd + wb, u_hyb, width=wb, color=PALETTE["teal"], alpha=0.90, label="Micro 1k labeled cal. gate")
    ax.set_xticks(xd)
    ax.set_xticklabels([lbl for lbl, _ in groups_d], fontsize=6.4)
    ax.set_ylabel("Mean held-out gain vs. reference (pp)")
    ax.set_ylim(-0.72, 1.62)
    ax.grid(axis="y", alpha=0.22, lw=0.5)
    ax.legend(loc="upper right", frameon=True, facecolor="white", framealpha=0.94, fontsize=6.0)
    ax.text(
        0.02, 0.96,
        "Prop. S3 blocks 8/8 Willow26\n& 6/8 Dynamic (0 labels);\npowered 20% val-gate → Fig. S14a",
        transform=ax.transAxes, ha="left", va="top", fontsize=5.9,
        bbox=dict(boxstyle="round,pad=0.25", fc="#EBF5FB", ec="#85C1E9", lw=0.6),
    )
    set_panel_title(ax, "d", "Hardware safety guard & micro-budget labeled gate")

    _save(fig, out_dir, "figS13_robust_and_bounds")
    print(f"Saved {out_dir / 'figS13_robust_and_bounds.pdf'}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--results-dir", type=Path, default=DEFAULT_RESULTS_DIR)
    parser.add_argument("--out-dir", type=Path, default=DEFAULT_OUT_DIR)
    parser.add_argument("--only", choices=("all", "figS13", "figS14"), default="all")
    args = parser.parse_args()

    if args.only in ("all", "figS13"):
        build_figS13(args.results_dir, args.out_dir)
    if args.only in ("all", "figS14"):
        build_figS14(args.results_dir, args.out_dir)


if __name__ == "__main__":
    main()
