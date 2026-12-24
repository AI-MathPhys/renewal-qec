"""Draw the renewal and calibration panels from the stored experiments.

The revised Figure 3 joins the ideal-check results with synthetic injections
on archived IBM records. The distance sweeps now accompany the exact surface
code comparison in Figure S7. The S16 selector still generates the standalone
IBM panels for earlier manuscript versions.
"""

from __future__ import annotations

import argparse
import csv
import json
from pathlib import Path

import matplotlib as mpl

mpl.use("Agg")
import matplotlib.patches as patches
import matplotlib.pyplot as plt
import numpy as np

from renewal_qec.repetition import recurrence_cutoff

ROOT = Path(__file__).resolve().parents[1]

# Dimensions in PDF points, measured on the original 7.2-inch artwork.
WIDTH = 518.4
CARD = {
    "title": "#18344d", "subtitle": "#395b78", "grid": "#c5d6e4",
    "border": "#9fb9cd", "header": "#d6e2ec", "blue": "#236bad",
    "teal": "#158570", "rust": "#b94f44", "amber": "#cf792e", "purple": "#8871ae",
}
STYLE = {
    # Use the same fallback list in the standalone and collection drivers.
    "font.family": "DejaVu Sans", "mathtext.fontset": "dejavusans",
    "font.sans-serif": ["DejaVu Sans", "Arial", "Helvetica"],
    "font.size": 8.2, "axes.labelsize": 8.2, "axes.labelpad": 1.5,
    "axes.labelcolor": CARD["title"], "axes.edgecolor": CARD["subtitle"],
    "axes.linewidth": .82, "axes.spines.top": False, "axes.spines.right": False,
    "text.color": CARD["title"], "legend.frameon": False, "legend.fontsize": 7.35,
    "xtick.color": CARD["subtitle"], "ytick.color": CARD["subtitle"],
    "xtick.labelsize": 7.6, "ytick.labelsize": 7.6,
    "xtick.major.size": 2.7, "ytick.major.size": 2.7,
    "xtick.major.pad": 2.3, "ytick.major.pad": 2.3,
    "axes.titleweight": "bold", "axes.titlesize": 9.0,
    "pdf.fonttype": 42, "ps.fonttype": 42,
    "savefig.bbox": None, "savefig.pad_inches": 0.05,
}


def _panel(fig, col, top, height, letter, title, *, left=40, right=14, above=29, below=30):
    """Place a rounded header and plot area on the paper's two-column grid."""
    total = fig.get_figheight() * 72
    x = 5.4 + 257.76 * col
    width = 249.84
    bottom = total - top - height
    card = patches.FancyBboxPatch(
        (x / WIDTH, bottom / total), width / WIDTH, height / total,
        boxstyle=f"round,pad=0,rounding_size={4.6 / WIDTH}",
        mutation_aspect=WIDTH / total, transform=fig.transFigure,
        facecolor="white", edgecolor=CARD["border"], lw=.95, zorder=-3,
    )
    fig.add_artist(card)
    strip = patches.Rectangle(
        (x / WIDTH, 1 - (top + 21.2) / total), width / WIDTH, 21.2 / total,
        transform=fig.transFigure, fc=CARD["header"], lw=0, zorder=-2,
    )
    strip.set_clip_path(card)
    fig.add_artist(strip)
    fig.text((x + 10.4) / WIDTH, 1 - (top + 13.9) / total, letter, size=11.7, weight="bold")
    fig.text((x + 26.4) / WIDTH, 1 - (top + 13.3) / total, title, size=10.3, weight="bold")
    ax = fig.add_axes([(x + left) / WIDTH, (bottom + below) / total,
                       (width - left - right) / WIDTH, (height - above - below) / total])
    ax.set_axisbelow(True)
    ax.grid(axis="y", color=CARD["grid"], lw=.64, ls=(0, (1.15, 2.5)))
    return ax


def _save(fig, out_dir, stem):
    try:
        if out_dir.resolve().is_relative_to((ROOT / "figures").resolve()):
            raise ValueError("Choose a replot directory outside the archived figures/ folder")
        out_dir.mkdir(parents=True, exist_ok=True)
        # Stable PDF bytes for a given Python / Matplotlib stack.
        fig.savefig(out_dir / f"{stem}.pdf", metadata={"CreationDate": None})
    finally:
        plt.close(fig)


def _legend(ax, size=7.35):
    handles, labels = ax.get_legend_handles_labels()
    ax.legend(handles, labels, loc="lower center", bbox_to_anchor=(.5, 1),
              ncol=len(handles), fontsize=size, handlelength=1.6,
              columnspacing=1, handletextpad=.35, borderaxespad=.2)


def _csv(results_dir, name):
    with (results_dir / "theorem3" / f"{name}.csv").open(encoding="utf-8", newline="") as src:
        return list(csv.DictReader(src))


def _ordered(rows, distances, name):
    selected = sorted(rows, key=lambda r: int(r["d"]))
    if [int(r["d"]) for r in selected] != list(distances):
        raise ValueError(f"Missing or duplicate distances in {name}")
    return selected


def _cutoff(p=.03):
    """Positive crossing of the two overlap factors at K = 2."""
    return recurrence_cutoff(2, p)


def _interval(results_dir, lo):
    return _ordered((r for r in _csv(results_dir, "interval")
                     if int(r["scan"]) == 1601 and np.isclose(float(r["lo"]), lo)
                     and float(r["hi"]) == .75), [15, 31, 63, 127], "interval")


def _budget(results_dir, family):
    rows = _ordered((r for r in _csv(results_dir, "budgets")
                     if int(r["width"]) == 12 and r["family"] == family and int(r["d"]) >= 255),
                    [2**i - 1 for i in range(8, 15)], family)
    for row in rows:
        gap = .035 * (np.sqrt(255 / int(row["d"])) if family == "moving" else 1)
        if not np.allclose([float(row["v"]), float(row["w"])], [.065 - gap, .065 + gap]):
            raise ValueError(f"Unexpected {family} pair at distance {row['d']}")
    return rows


def _distances(ax, rows, step=1):
    ticks = [int(r["d"]) for r in rows[::step]]
    ax.set_xscale("log", base=2)
    ax.set_xticks(ticks, [f"{d:,}" for d in ticks])
    ax.xaxis.set_minor_locator(mpl.ticker.NullLocator())
    ax.set_xlabel("Code distance $d$")


def _plot_percent(ax, rows, field, color, marker, label, ls="-"):
    ax.plot([int(r["d"]) for r in rows], [100 * float(r[field]) for r in rows],
            label=label, marker=marker, color=CARD[color], ls=ls,
            lw=1.65, ms=4.6, mec="white", mew=.5)


def _theory(fig, results_dir):
    a = _panel(fig, 0, 5.4, 155, "a", "Dominant fault histories", left=47, above=43)
    b = _panel(fig, 1, 5.4, 155, "b", "Uncertainty over pairs and intervals", above=43)
    c = _panel(fig, 0, 167.4, 156, "c", "Two full-width calibration records", right=19, above=43)
    p, vc = .03, _cutoff()
    v = np.linspace(0, .2, 1001)
    mass = 1 - 3*p + p*v
    a.plot(v, 2*np.sqrt(p*(1-v))*(np.sqrt(mass)+np.sqrt(p*v)),
           color=CARD["rust"], lw=1.65, label="Endpoint $E_v$")
    a.plot(v, 2*np.sqrt(p*mass), color=CARD["teal"], ls="--", lw=1.65, label="Interior $I_v$")
    a.axvline(vc, color=CARD["title"], lw=.85, ls=":")
    a.scatter([vc], [2*np.sqrt(p*(1-3*p+p*vc))], color=CARD["title"], s=15, zorder=4)
    a.text(vc+.005, .334, rf"$v_c\simeq {vc:.5f}$", size=8.2)
    a.set(xlabel="Recurrence probability $v$", ylabel="Overlap factor",
          xlim=(0, .2), xticks=[0, .05, .1, .15, .2], ylim=(.319, .337),
          yticks=[.32, .325, .33, .335])
    _legend(a)

    # The refined scan estimates the worst case. It is not a certified upper bound.
    wide, high = _interval(results_dir, p), _interval(results_dir, vc)
    endpoints = _ordered((r for r in _csv(results_dir, "pairs")
                          if float(r["v"]) == p and float(r["w"]) == .75 and int(r["d"]) >= 15),
                         [15, 31, 63, 127], "endpoints")
    _plot_percent(b, wide, "scanned_upper", "rust", "o", "[0.03, 0.75]")
    _plot_percent(b, high, "scanned_upper", "teal", "s", r"[$v_c$, 0.75]")
    _plot_percent(b, endpoints, "exact_relative", "blue", "^", "Endpoints", "--")
    _distances(b, wide)
    b.set(ylabel="Minimax excess (%)", yticks=range(0, 41, 10), ylim=(-1.9, 42))
    for row, offset, align in [(wide[0], (0, 5), "left"), (wide[-1], (-5, 1), "right")]:
        y = 100 * float(row["scanned_upper"])
        b.annotate(f"{y:.1f}%", (int(row["d"]), y), xytext=offset, ha=align,
                   textcoords="offset points", color=CARD["rust"], weight="bold", size=8.1)
    _legend(b, 7.05)

    fixed = _budget(results_dir, "fixed")
    moving = _budget(results_dir, "moving")
    if not np.isclose(float(fixed[0]["two_extra"]), float(moving[0]["two_extra"])):
        raise ValueError("The two pairs must coincide at d=255")
    for rows, family, color, marker, style in [
        (fixed, "fixed", "teal", "s", "-"), (moving, "moving", "rust", "o", "--")
    ]:
        _plot_percent(c, rows, "two_extra", color, marker, family.capitalize()+" pair", style)
        y = 100 * float(rows[-1]["two_extra"])
        c.annotate(f"{y:.1f}%", (int(rows[-1]["d"]), y), xytext=(5, 12) if family == "fixed" else (2, 7),
                   ha="right",
                   textcoords="offset points", color=CARD[color], weight="bold", size=8.1)
    _distances(c, fixed, 2)
    c.set(ylabel="Minimax excess (%)", ylim=(-1, 93), yticks=range(0, 81, 20))
    _legend(c)


def figure3_distances(results_dir: Path) -> list[dict[str, float]]:
    """The seven ideal-check points in panel 3d."""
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


def _markov(ax, points, *, relative=False):
    """The original pair and Markov penalty share the same archived distances."""
    ds = [int(r["d"]) for r in points]
    color = CARD["blue" if relative else "rust"]
    field = "minimax_relative" if relative else "markov_over_oracle_B"
    ys = [r[field] * (100 if relative else 1) for r in points]
    ax.plot(ds, ys, marker="o" if relative else "s", lw=1.7, ms=4.6,
            color=color, mec="white", mew=.5)
    ax.set(xticks=ds, xlabel="Code distance $d$", xlim=(2.45, 15.6),
           ylabel="Minimax excess (%)" if relative else r"Error ratio $\mathcal{R}_d$",
           ylim=(0, 30) if relative else (1, 3.24))
    for j, offset in [(0, (6, -2 if relative else -12)), (-1, (8, 6))]:
        label = f"{ys[j]:.{1 if j == 0 else 2}f}%" if relative else f"{ys[j]:.2f}×"
        ax.annotate(label, (ds[j], ys[j]), xytext=offset, textcoords="offset points",
                    ha="left" if j == 0 else "right", color=color,
                    fontsize=8.1 if j == 0 else 8.6, weight="bold")
    p, k = points[0]["p"], points[0]["K"]
    exponent = .5 * np.log((1-k*p) / (1-(k+.25)*p))
    note = r"$D_d\to 0$" if relative else rf"$(\ln\mathcal{{R}}_d)/d\to {exponent:.4f}\ldots$"
    ax.text(.96, .81 if relative else .21, note, ha="right", transform=ax.transAxes, fontsize=9.1)


def _exact_bayes(fig, results_dir, top, letters):
    """Two panels of Fig. S7."""
    blue, red, teal = CARD["blue"], CARD["rust"], CARD["teal"]
    ex_data = json.loads((results_dir / "exact_bayes_d3_validation.json").read_text(
        encoding="utf-8"))["part_a_exact_bayes_d3"]
    ax = _panel(fig, 0, top, 168, letters[0], "Exact logical error", left=43, above=41, below=31)
    ax.text(0, 1.08, r"$d=3,\ T=4,\ q=0.2\%$", transform=ax.transAxes, color=CARD["subtitle"], size=7.6)
    for key, name, c1, c2, m1, m2 in [
        ("lag2_shared_x_t4_q002", "Coupled X", red, blue, "s", "o"),
        ("lag2_indep_z_t4_q002", "Indep. Z", CARD["amber"], teal, "^", "D"),
    ]:
        rows = ex_data["exact_p_sweeps"][key]
        for field, label, color, marker, ls in [
            ("markov_1_pct", "Markov-1", c1, m1, "--"), ("full_pct", "full renewal", c2, m2, "-")
        ]:
            ax.semilogy([100*r["p"] for r in rows], [r[field] for r in rows], ls=ls,
                        marker=marker, color=color, ms=3.6, mew=.58, lw=1.48, label=f"{name}: {label}")
    for r in ex_data["exact_p_sweeps"]["lag2_indep_z_t4_q002"]:
        if r["p"] in (.005, .03):
            ax.annotate(f"{r['markov_1_pct']/r['full_pct']:.2f}×", (100*r["p"], r["full_pct"]),
                        xytext=(17, -11 if r["p"] == .03 else 1), textcoords="offset points",
                        color=teal, weight="bold", fontsize=7.2,
                        arrowprops={"arrowstyle": "->", "color": teal, "lw": .7})
    ax.set(xlabel="Stationary fault rate $p$ (%)", ylabel="Logical error (%)",
           xticks=[.5, 2, 3, 5, 8], xticklabels=["0.5", "2", "3", "5", "8"],
           yticks=[.1, 1, 10], yticklabels=["0.1", "1", "10"],
           xlim=(.2, 8.4), ylim=(.035, 32))
    ax.yaxis.set_minor_locator(mpl.ticker.NullLocator())
    ax.legend(frameon=False, loc="lower right", fontsize=6.65, labelspacing=.1, handletextpad=.3,
              handlelength=1.7, borderaxespad=0, borderpad=.2)

    ax = _panel(fig, 1, top, 168, letters[1], "Exact vs. approximate gain",
                left=86, right=13, above=41, below=31)
    paired = ex_data["paired_16384_shots"]
    conditions = [
        ("lag2_shared_x_p05_t4_q002", "Cpl. X, $T$=4, $p$=5%"),
        ("lag2_shared_x_t4_q002", "Cpl. X, $T$=4, $p$=3%"),
        ("lag2_indep_z_p06_t4_q002", "Ind. Z, $T$=4, $p$=6%"),
        ("lag2_indep_z_t4_q002", "Ind. Z, $T$=4, $p$=3%"),
        ("lag2_shared_x_t3_q010", "Cpl. X, $T$=3, $q$=1%"),
        ("lag2_shared_x_t3_q002", "Cpl. X, $T$=3, $p$=3%"),
        ("lag2_indep_z_t3_q002", "Ind. Z, $T$=3, $p$=3%"),
        ("lag3_shared_x_t4_q002", "Lag-3 coupled X"),
        ("nominal_shared_x_t3_q002", "Lag-1 control"),
    ]
    records = [paired[k]["decomposition"] for k, _ in conditions]
    approx = [r["fe_trunc_m1_minus_full_samp"] for r in records]
    ys = np.arange(len(records))[::-1]
    ax.barh(ys+.18, [r["intrinsic_trunc_m1_minus_full_exact_pp"] for r in records], .36,
            color=blue, label="Exact Bayes")
    ax.barh(ys-.18, [r["delta_pp"] for r in approx], .36, xerr=[1.96*r["se_pp"] for r in approx],
            color="#84b5d9", error_kw={"elinewidth": .75, "capsize": 1.3}, label="FastExchange")
    ax.set_yticks(ys, [s for _, s in conditions], fontsize=6.75)
    ax.set(xticks=range(7), xlim=(-.1, 6.2), xlabel="Markov-1 minus full renewal (pp)", ylim=(-.56, 8.56))
    ax.tick_params(axis="y", length=0, pad=3)
    ax.spines["left"].set_position(("data", 0))
    ax.spines["left"].set_linewidth(.6)
    ax.grid(axis="y", visible=False)
    ax.grid(axis="x", ls=(0, (1.15, 2.5)), lw=.64, color=CARD["grid"])
    ax.legend(frameon=False, loc="lower center", bbox_to_anchor=(.45, 1.01), ncol=2, fontsize=7.35,
              handlelength=1.4, columnspacing=1, handletextpad=.4)


def _surface_panels(fig, results_dir, *, top=330.4, height=125, letters="efgh"):
    """Show the same four distance sweeps in the original Figure 3 or revised S7."""
    data = json.loads((results_dir / "memory_hierarchy_summary.json").read_text(encoding="utf-8"))
    regimes = [
        ("lag2_shared_x", "Lag-2 recurrence, coupled $X$"),
        ("lag2_indep_x", "Lag-2 recurrence, independent $X$"),
        ("lag3_shared_x", "Lag-3 recurrence, coupled $X$"),
        ("nominal_shared_x", "Bursty control, coupled $X$"),
    ]
    arm_style = {
        "independent": ("Independent", "#92a1ae", ":", "x", 1.25, 3.7),
        "spatial_only": ("Spatial only", "#667e93", "--", "^", 1.32, 4.0),
        "markov_1": ("Markov-1", CARD["rust"], "-", "s", 1.70, 4.2),
        "markov_2": ("Markov-2", CARD["amber"], "-", "D", 1.60, 3.9),
        "markov_3": ("Markov-3", CARD["purple"], "-", "v", 1.60, 3.9),
        "renewal_fit": ("Renewal fit", CARD["blue"], "-", "o", 1.80, 4.5),
        "hmm_fit": ("HMM fit", CARD["teal"], "--", "P", 1.44, 3.7),
        "oracle": ("Model oracle", "#172129", ":", ".", 1.35, 3.9),
    }
    handles_all: dict[str, mpl.lines.Line2D] = {}
    for i, (key, title) in enumerate(regimes):
        y = top + (height + 7) * (i // 2)
        ax = _panel(fig, i % 2, y, height, letters[i], title)
        reg = data["regimes"][key]
        ds = reg["spec"]["distances"]
        for arm in reg["arms"]:
            label, color, ls, mk, lw, ms = arm_style[arm]
            vals = [reg["distances"][str(d)]["error_rate_pct"][arm] for d in ds]
            line, = ax.plot(ds, [v["mean_pp"] for v in vals], ls=ls, marker=mk, color=color,
                            lw=lw, ms=ms, mew=.9, label=label)
            if arm in ("markov_1", "renewal_fit") or (key == "lag3_shared_x" and arm == "markov_2"):
                ax.fill_between(ds, [v["lo_pp"] for v in vals], [v["hi_pp"] for v in vals],
                                color=color, alpha=.115, lw=0)
            handles_all.setdefault(arm, line)
        ax.set(xticks=ds, xlim=(2.6, 11.85), ylim=(0, [13.2, 7.2, 18, 17][i]),
               xlabel="Code distance $d$", ylabel="Logical error (%)")
        if i == 0:
            ax.set_yticks(range(0, 13, 3))
        elif i == 1:
            ax.set_yticks(range(0, 7, 2))
        if i < 3:
            v = reg["distances"]["11"]["error_rate_pct"]
            a, b = (v[k]["mean_pp"] for k in ("markov_1", "renewal_fit"))
            ax.annotate("", (11, a), (11, b), arrowprops={"arrowstyle": "<->", "color": CARD["title"]})
            ax.text(10.6, (a+b)/2, f"{a/b:.1f}×", color=CARD["title"], fontsize=7.25,
                    ha="right", va="center", weight="bold")
    fig.legend(handles=[handles_all[k] for k in arm_style], loc="lower center",
               ncol=4, fontsize=7.55, labelspacing=.45, handlelength=2.1,
               handletextpad=.65, columnspacing=2.6, borderaxespad=.37, labelcolor="#172129")


def _ideal_panels(fig, results_dir):
    """Keep the first four theory panels identical in both layouts."""
    _theory(fig, results_dir)
    _markov(_panel(fig, 1, 167.4, 156, "d", "Error cost of temporal truncation", above=34),
            figure3_distances(results_dir))


@mpl.rc_context(STYLE)
def build_fig3_archive(results_dir: Path, out_dir: Path) -> None:
    """Reproduce the archived paper with surface-code sweeps in panels e–h."""
    fig = plt.figure(figsize=(7.2, 619/72))
    _ideal_panels(fig, results_dir)
    _surface_panels(fig, results_dir)
    _save(fig, out_dir, "fig3_memory_hierarchy")


@mpl.rc_context(STYLE)
def build_fig3_memory_hierarchy(results_dir: Path, out_dir: Path, *, revised=True) -> None:
    """Draw the manuscript layout, retaining the earlier preprint option."""
    if revised:
        fig = plt.figure(figsize=(7.2, 510/72))
        _ideal_panels(fig, results_dir)
        e = _panel(fig, 0, 330.4, 174.2, "e", "Synthetic faults on IBM records",
                   above=43, right=17)
        f = _panel(fig, 1, 330.4, 174.2, "f", "Logical errors avoided by pooling",
                   above=43, left=44, right=19)
        _companion_panels(e, f, results_dir, annotate=True)
    else:
        points = figure3_distances(results_dir)
        fig = plt.figure(figsize=(7.2, 619/72))
        _markov(_panel(fig, 0, 5.4, 143, "a", "Cost of calibration uncertainty"),
                points, relative=True)
        _markov(_panel(fig, 1, 5.4, 143, "b", "Temporal truncation under law B"), points)
        _exact_bayes(fig, results_dir, 155.4, "cd")
        _surface_panels(fig, results_dir)
    _save(fig, out_dir, "fig3_memory_hierarchy")


@mpl.rc_context(STYLE)
def build_figS7_archive(results_dir: Path, out_dir: Path) -> None:
    """Reproduce the archived two-panel supplement."""
    fig = plt.figure(figsize=(7.2, 178.8/72))
    _exact_bayes(fig, results_dir, 5.4, "ab")
    _save(fig, out_dir, "figS6_exact_bayes_validation")


@mpl.rc_context(STYLE)
def build_figS7_exact(results_dir: Path, out_dir: Path) -> None:
    """Keep the distance-three comparison and add the four distance sweeps."""
    fig = plt.figure(figsize=(7.2, 513/72))
    _exact_bayes(fig, results_dir, 5.4, "ab")
    _surface_panels(fig, results_dir, top=180.4, height=147, letters="cdef")
    _save(fig, out_dir, "figS6_exact_bayes_validation")


def _supp_pair(height, left, right):
    fig = plt.figure(figsize=(7.2, height / 72))
    a = _panel(fig, 0, 5.4, height-10.8, "a", left, above=43, right=17)
    b = _panel(fig, 1, 5.4, height-10.8, "b", right, above=43, left=44, right=19)
    return fig, a, b


@mpl.rc_context(STYLE)
def build_figS5_controls(results_dir: Path, out_dir: Path) -> None:
    """Finite-distance cutoff and calibration controls for Fig. 3b,c."""
    upper = _interval(results_dir, _cutoff())
    fixed = _budget(results_dir, "fixed")
    fig, a, b = _supp_pair(176, r"Recovery on $[v_c, 0.75]$", "Fixed pair {0.03, 0.10}")
    _distances(a, upper)
    _distances(b, fixed, 2)
    _plot_percent(a, upper, "critical", "blue", "^", r"Bayes at $v_c$", "--")
    _plot_percent(a, upper, "scanned_upper", "teal", "s", "Distance-specific minimax")
    _plot_percent(b, fixed, "no_extra", "blue", "^", "None")
    _plot_percent(b, fixed, "one_extra", "rust", "o", "One record")
    _plot_percent(b, fixed, "two_extra", "teal", "s", "Two records")
    a.set(ylabel="Worst-case excess (%)", yticks=[0, 10, 20, 30, 40], ylim=(0, 42))
    b.set(ylabel="Minimax excess (%)", yscale="log", ylim=(1.4, 6e5))
    b.set_yticks([10, 100, 1000, 10000, 100000])
    b.yaxis.set_minor_locator(mpl.ticker.NullLocator())
    _legend(a, 7.2)
    _legend(b, 7.2)
    _save(fig, out_dir, "figS_uniform_controls")


def _companion_panels(a, b, results_dir, *, annotate=False):
    """Use only matched IBM jobs and the paired job-bootstrap intervals."""
    summary = [r for r in _csv(results_dir, "ibm_summary") if r["cohort"] == "balanced"]
    paired = _csv(results_dir, "ibm_paired")
    counts = np.arange(4)
    b.axhline(0, color=CARD["title"], lw=.7)
    for offset, metric, label, color, marker in [
        (-.105, "shared_gain", "Shared", "blue", "o"),
        (0, "independent_gain", "Independent", "rust", "s"),
        (.105, "gain_difference", "Difference", "purple", "D"),
    ]:
        rows = sorted((r for r in paired if r["metric"] == metric), key=lambda r: int(r["k"]))
        if [int(r["k"]) for r in rows] != list(counts):
            raise ValueError(f"Expected 0 to 3 companions for {metric}")
        contrast = metric == "gain_difference"
        if not contrast:
            # Pool correct counts across device-distance groups, weighted by target shots.
            accuracy = []
            arm = metric.removesuffix("_gain")
            for r in rows:
                group = [g for g in summary if g["arm"] == arm and g["k"] == r["k"]]
                shots = sum(int(g["shots"]) for g in group)
                if shots != 1_679_360 or shots != int(r["target_shots"]):
                    raise ValueError(f"Unmatched IBM cohort for {metric} at k={r['k']}")
                correct = sum(round(int(g["shots"]) * float(g["law_correct"])) for g in group)
                accuracy.append(100 * correct / shots)
                gain = sum(int(g["saved"]) - int(g["harmed"]) for g in group) / shots
                if not np.isclose(gain, float(r["estimate"]), atol=1e-12, rtol=0):
                    raise ValueError(f"Inconsistent IBM gain for {arm} at k={r['k']}")
            a.plot(counts, accuracy, color=CARD[color], marker=marker, label=label,
                   lw=1.65, ms=4.6, mec="white", mew=.5)
            if annotate:
                if arm == "shared":
                    a.annotate(f"{accuracy[0]:.1f}%", (0, accuracy[0]), xytext=(-3, 13),
                               textcoords="offset points", size=8.1, weight="bold")
                a.annotate(f"{accuracy[-1]:.1f}%", (3, accuracy[-1]),
                           xytext=(4, 6 if arm == "shared" else -12), ha="right",
                           textcoords="offset points", size=8.1, color=CARD[color], weight="bold")
        # The contrast and both limits come directly from the paired resamples.
        y, low, high = 1e5 * np.array([[float(r[key]) for r in rows]
                                      for key in ("estimate", "low", "high")])
        b.errorbar(counts + offset, y, yerr=[y - low, high - y], color=CARD[color], label=label,
                   marker=marker, ls="--" if contrast else "-", ms=4, lw=1.5, capsize=2, elinewidth=1)
        if annotate:
            b.annotate(f"{y[-1]:.2f}".replace("-", "−"), (3.105, y[-1]), xytext=(5, 0),
                       va="center", textcoords="offset points", size=8, weight="bold",
                       color=CARD[color])
    a.set(ylabel="Injected law identified (%)" if annotate else "Correct assignments (%)",
          ylim=(50, 74), yticks=[50, 55, 60, 65, 70])
    b.set(ylabel="Per 100,000 target evaluations", ylim=(-6.5, 11.9), yticks=[-5, 0, 5, 10])
    for ax in (a, b):
        ax.set(xticks=counts, xlim=(-.27, 3.27))
        ax.set_xlabel("Companion chains", labelpad=2)
    if annotate:
        b.set_xlim(-.27, 3.72)
    _legend(a)
    _legend(b, 7.1)


@mpl.rc_context(STYLE)
def build_figS16_companions(results_dir: Path, out_dir: Path) -> None:
    """Generate the standalone companion figure for previous editions."""
    fig, a, b = _supp_pair(185, "Identifying the injected law", "Logical errors avoided")
    _companion_panels(a, b, results_dir)
    _save(fig, out_dir, "figS_companion_chains")


BUILDERS = {
    "3": build_fig3_memory_hierarchy,
    "S5": build_figS5_controls,
    "S7": build_figS7_exact,
    "S16": build_figS16_companions,
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--results-dir", type=Path, default=ROOT / "results")
    parser.add_argument("--out-dir", type=Path, default=ROOT / "figures_reproduced" / "revised")
    parser.add_argument("--figures", nargs="+", choices=BUILDERS, default=list(BUILDERS))
    args = parser.parse_args()
    for number in args.figures:
        BUILDERS[number](args.results_dir, args.out_dir)
        print(f"Generated Figure {number} -> {args.out_dir}")


if __name__ == "__main__":
    main()
