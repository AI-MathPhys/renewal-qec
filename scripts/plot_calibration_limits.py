"""Vector artwork for the low-rate and burst-noise results (Figs. 1–2).

Use scripts/make_main_figures.py --revised --figures 1 2 for the revised
comparison or omit --revised for the archived edition. The small worked
example is evaluated with fractions. The burst panels use the stored
outputs of experiments/burst_control.py with and without --comparison.
"""
from __future__ import annotations

import csv
import json
from fractions import Fraction
from pathlib import Path

import matplotlib as mpl

mpl.use("Agg")
import matplotlib.patches as patches
import matplotlib.pyplot as plt
import numpy as np

if __package__:
    from .plot_theorem3 import CARD, STYLE, WIDTH, _legend, _panel, _save
else:
    from plot_theorem3 import CARD, STYLE, WIDTH, _legend, _panel, _save


def _data(folder, stem):
    return json.loads((folder / f"{stem}.json").read_text(encoding="utf-8"))


def _canvas(fig, x, y, w, h):
    """Panel coordinates in PDF points, from the top left."""
    total = fig.get_figheight() * 72
    ax = fig.add_axes([x / WIDTH, 1 - (y + h) / total, w / WIDTH, h / total])
    ax.set(xlim=(0, w), ylim=(h, 0))
    ax.axis("off")
    return ax


def _wide(fig, top, height, letter, title, note=""):
    total = fig.get_figheight() * 72
    x, w = 5.4, WIDTH - 10.8
    box = patches.FancyBboxPatch(
        (x / WIDTH, 1 - (top + height) / total), w / WIDTH, height / total,
        boxstyle=f"round,pad=0,rounding_size={4.6 / WIDTH}",
        mutation_aspect=WIDTH / total, transform=fig.transFigure,
        facecolor="white", edgecolor=CARD["border"], lw=.95, zorder=-3,
    )
    fig.add_artist(box)
    head = patches.Rectangle(
        (x / WIDTH, 1 - (top + 21.2) / total), w / WIDTH, 21.2 / total,
        transform=fig.transFigure, fc=CARD["header"], lw=0, zorder=-2,
    )
    head.set_clip_path(box)
    fig.add_artist(head)
    fig.text((x + 10.4) / WIDTH, 1 - (top + 13.9) / total, letter, size=11.7, weight="bold")
    fig.text((x + 26.4) / WIDTH, 1 - (top + 13.3) / total, title, size=10.3, weight="bold")
    fig.text((x + w - 8) / WIDTH, 1 - (top + 13.3) / total, note, size=8.5,
             ha="right", color=CARD["subtitle"])
    return _canvas(fig, x + 6, top + 22, w - 12, height - 24)


def _label(ax, x, y, label, color="title", size=8.3, **kwargs):
    ax.text(x, y, label, fontsize=size, color=CARD.get(color, color),
            va="center", ha=kwargs.pop("ha", "center"), **kwargs)


def _horizons(fig, results_dir):
    data = _data(results_dir, "general_theory_and_calibration")
    rows = data["part_b_arbitrary_horizon_K"]["d3_unconditional_minimax_vA_p_vB_075"]
    ax = _panel(fig, 0, 5.4, 173, "a", "Low-rate decoding penalty", above=66, below=30)
    schematic = _canvas(fig, 5.4, 28, 250, 25)
    schematic.plot([25, 225], [12, 12], color=CARD["subtitle"], lw=1)
    for i, x in enumerate((25, 125, 225), 1):
        schematic.scatter(x, 12, s=275, fc="#edf4fa", ec=CARD["blue"], zorder=3)
        _label(schematic, x, 11, f"$q_{i}$", size=9, zorder=4)
    for i, x in enumerate((75, 175), 1):
        _label(schematic, x, 12, f"$Z_{i}Z_{i+1}$", "teal", 8.6,
               bbox={"boxstyle": "round,pad=.24", "fc": "#eef7f5", "ec": CARD["teal"]})
    ks = np.arange(2, 7)
    limits = 1000 / (21 * ks - 7)
    ax.plot(ks, limits, lw=1.55, color=CARD["title"], label=r"$p\to0$")
    for p, label, color, marker in [
        (.001, r"$p=10^{-3}$", "teal", "o"),
        (.01, r"$p=10^{-2}$", "amber", "s"),
        (.03, "$p=0.03$", "rust", "^"),
    ]:
        chosen = [next(r for r in rows[str(k)] if r["p"] == p) for k in ks]
        if not np.allclose([100 * r["closed_form_rel_limit"] for r in chosen], limits):
            raise ValueError("Inconsistent values of the low-rate horizon limit")
        ax.plot(ks, [100 * r["minimax_rel_excess"] for r in chosen], label=label,
                marker=marker, ms=4.3, mew=.9, mfc="white", mec=CARD[color], ls="none")
    ax.set(xlim=(1.8, 6.2), ylim=(0, 34), xticks=ks, yticks=[0, 10, 20, 30],
           xlabel="Calibration window $K$ (rounds)", ylabel="Relative excess risk (%)")
    _legend(ax, 7.25)
    _label(ax, 2.30, 29.3, f"{limits[0]:.1f}%", "blue", 9.3, weight="bold", ha="left")
    _label(ax, 5.95, 24.4, r"$10/(21K-7)$", "title", 9, ha="right")
    _label(ax, 5.99, 4.1, f"{limits[-1]:.1f}%", "blue", 8, ha="right", weight="bold")


def _worked_example(fig):
    # P(W=2) follows by fixing E[W]=3 and the second waiting time.
    p = Fraction(1, 3)
    laws = []
    for name, gap, color in [("A", 5, "blue"), ("B", 11, "amber")]:
        v = Fraction(gap - 3, gap - 2)
        masses = {"000": 1 - 3*p + p*v, "101": p*v, "100": p*(1-v),
                  "010": p, "001": p*(1-v)}
        joint = {xy: sum(prob for w, prob in masses.items() if w[:2] == xy)
                 for xy in ("00", "01", "10", "11")}
        even = sum(prob**3 for w, prob in masses.items() if w.count("1") % 2 == 0)
        odd = sum(prob**3 for w, prob in masses.items() if w.count("1") % 2 == 1)
        laws.append((name, gap, color, v, even/(even+odd)))
        if joint != {"00": p, "01": p, "10": p, "11": 0}:
            raise ValueError("The worked example needs equal two-round marginals")
    ax = _panel(fig, 1, 5.4, 173, "b", "Illustration at $p=1/3$", above=53, below=48)
    ax.set_position([299 / WIDTH, ax.get_position().y0, 103 / WIDTH, ax.get_position().height])
    for i, (name, gap, color, v, _) in enumerate(laws):
        for x, prob in ((2 + (2*i - 1)*.42, v), (gap, 1-v)):
            ax.bar(x, float(prob), .77, color=CARD[color], label=f"Law {name}" if x < 3 else None)
            _label(ax, x, float(prob)+.093, str(prob), color, 7.4)
    ax.set(xticks=[2, 5, 11], yticks=[0, .5, 1], xlim=(.6, 12.2), ylim=(0, 1.11),
           xlabel="Waiting time (rounds)", ylabel=r"$\Pr(W=w)$")
    _legend(ax)
    jt = _canvas(fig, 410, 36, 98, 102)
    _label(jt, 49, 8, "Shared two-round law", size=7.7, weight="bold")
    _label(jt, 55, 24, r"$Z_{i,t+1}$")
    _label(jt, 6, 66, r"$Z_{i,t}$", rotation=90)
    for j, x in enumerate((40, 70)):
        _label(jt, x, 38, str(j))
        for i, y in enumerate((54, 77)):
            if j == 0:
                _label(jt, 18, y, str(i))
            prob = joint[f"{i}{j}"]
            jt.add_patch(patches.Rectangle((x-14.5, y-11), 29, 22,
                                           fc="#dfecf6" if prob else "#f1f4f6", ec="none"))
            _label(jt, x, y, str(prob), size=9.3)
    shared = _canvas(fig, 265, 157, 246, 18)
    _label(shared, 123, 9, r"Both laws have $r_1=0$ and differ in $r_2$", size=8.3)

    grid = _wide(fig, 185, 128, "c", "Five histories give the same syndrome", "$y=(00,00,00)$")
    for start, width, label, bg, color in (
        (2, 194, "Identity $I$ (even parity)", "#f2f6fa", "subtitle"),
        (201, 292, "Logical flip $X_L$ (odd parity)", "#e8f4f0", "teal"),
    ):
        grid.add_patch(patches.FancyBboxPatch((start, 4), width, 81,
                       boxstyle="round,pad=0,rounding_size=4", fc=bg, ec="none"))
        _label(grid, start+width/2, 13, label, color, 8.9, weight="bold")
    for k, (x, word) in enumerate(zip((55, 145, 255, 349, 443), masses, strict=True)):
        for i, y in enumerate((38, 51, 64), 1):
            if k in (0, 2):
                _label(grid, x-36, y, f"$q_{i}$", "subtitle", 8.1)
            grid.plot([x-16, x+16], [y, y], color=CARD["border"], alpha=.75, lw=.75)
            for j, bit in enumerate(word):
                xj = x + 16*(j-1)
                if i == 1:
                    _label(grid, xj, 26, str(j+1), "subtitle", 7.1)
                hit = bit == "1"
                grid.scatter(xj, y, s=43, zorder=3, lw=.8, fc=CARD["teal"] if hit else "white",
                             ec=CARD["teal"] if hit else CARD["border"])
        _label(grid, x, 77, word, "subtitle", 8.1)
    grid.scatter(9, 95, color=CARD["teal"], s=40)
    _label(grid, 18, 95, "Physical $X$ fault", ha="left")
    _label(grid, 491, 95, "Columns show successive rounds", "subtitle", ha="right")

    bars = _wide(fig, 320, 92, "d", "The optimal recovery reverses", "Posterior probabilities given $y$")
    _label(bars, 222, 9, "50% decision boundary", "subtitle", 7.8)
    _label(bars, 444, 9, "Optimal recovery", "subtitle", 8, weight="bold")
    for (name, gap, color, v, posterior), y in zip(laws, (27, 51), strict=True):
        _label(bars, 5, y-4, f"Law {name}", color, 9.0, weight="bold", ha="left")
        _label(bars, 5, y+6, f"$r_2={v}$", "subtitle", 7.9, ha="left")
        pi = float(posterior)
        for left, width, label, bg, fg in [(0, pi, "$I$", "#e1e9ef", "title"),
                                           (pi, 1-pi, "$X_L$", CARD["teal"], "white")]:
            bars.add_patch(patches.Rectangle((71+302*left, y-9), 302*width, 18, fc=bg, ec="none"))
            _label(bars, 71+302*(left+width/2), y, f"{label}   {100*width:.1f}%", fg, weight="bold")
        _label(bars, 444, y, "Apply $I$" if pi > .5 else "Apply $X_L$",
               "title" if pi > .5 else "teal", 9.8, weight="bold")
    bars.plot([222, 222], [15, 63], "--", color="white", lw=1.25)
    bars.plot([222, 222], [15, 63], "--", color=CARD["title"], lw=.7)


@mpl.rc_context(STYLE)
def build_fig1_witness(results_dir: Path, out_dir: Path, also_png: bool = True) -> None:
    fig = plt.figure(figsize=(WIDTH/72, 417.4/72))
    _horizons(fig, results_dir)
    _worked_example(fig)
    _save(fig, out_dir, "fig1_witness")
    if also_png:
        fig.savefig(out_dir / "fig1_witness.png", dpi=250)


def _schematic(fig, col, top, height, letter, title):
    ax = _panel(fig, col, top, height, letter, title, left=4, right=4, above=22, below=3)
    ax.set(xlim=(0, 242), ylim=(height-25, 0))
    ax.axis("off")
    return ax


def _calibration_window(fig):
    ax = _schematic(fig, 0, 5.4, 150, "a", "Memory beyond the window")
    for start, y, side, text, color in [(21, 19, 1, "Calibration window ($K=4$)", "blue"),
                                      (67, 92, -1, "Shifted calibration window", "amber")]:
        ax.plot([start, start, start+154, start+154], [y+5*side, y, y, y+5*side],
                lw=1.15, color=CARD[color])
        _label(ax, start+77, y-9*side, text, color)
    ax.plot([29, 213], [45, 45], lw=1, color=CARD["border"])
    for j in range(5):
        x = 29 + 46*j
        _label(ax, x, 32, str(j+1), "subtitle", 8.1)
        hit = j in (0, 4)
        ax.scatter(x, 45, s=87, ec=CARD["teal"] if hit else CARD["border"],
                   fc=CARD["teal"] if hit else "white", linewidth=1.1, zorder=3)
    ax.annotate("", xy=(213, 51), xytext=(29, 51),
                arrowprops=dict(arrowstyle="->", connectionstyle="arc3,rad=.14",
                                color=CARD["teal"], lw=1.15))
    _label(ax, 121, 74, r"Lag-$K$ recurrence $v=r_K$", "teal")
    _label(ax, 121, 117, r"$r_1=\cdots=r_{K-1}=0$ in both laws", size=8.5)


def _burst_archive(fig, results_dir):
    ax = _panel(fig, 1, 5.4, 150, "b", "Faults in bursts", above=46, below=32)
    with (results_dir / "burst_results.csv").open(encoding="utf-8", newline="") as src:
        rows = [r for r in csv.DictReader(src) if r["p"] != "limit" and Fraction(r["p"]) == Fraction(1, 1000)]
    for duration, color, mark, ls, offset in [(3, "rust", "o", "-", 0.38), (6, "teal", "s", "--", -.46)]:
        line = sorted((r for r in rows if int(r["T"]) == duration), key=lambda r: Fraction(r["a"]))
        x = [float(Fraction(r["a"])) for r in line]
        y = [float(Fraction(r["minimax_relative_excess_percent"])) for r in line]
        if len(line) != 6 or not np.allclose(x, [.045, .09, .18, .27, .36, .45]) or not all(v >= 0 for v in y):
            raise ValueError(f"Incomplete burst sweep at T={duration}")
        ax.plot(x, y, lw=1.55, ms=5.8 if duration == 3 else 3.8, marker=mark, ls=ls, color=CARD[color], mew=.6,
                mec="white", label=f"$T={duration}$ rounds", clip_on=False)
        _label(ax, x[-1]-.005, y[-1]+offset, f"{y[-1]:.2f}%", color, 7.8, ha="right", weight="bold")
    ax.set(xlim=(.027, .468), ylim=(-.23, 4.95), yticks=[0, 1, 2, 3, 4],
           xlabel="Immediate return probability $a$", ylabel="Relative excess risk (%)")
    ax.set_xticks(x[1:], [f"{v:g}" for v in x[1:]])
    ax.set_xticks(x[:1], minor=True)
    _legend(ax)


def _burst(fig, results_dir):
    ax = _panel(fig, 1, 5.4, 150, "b", "Recovery under burst noise", above=46, below=32,
                left=35, right=41)
    with (results_dir / "burst_comparison.csv").open(encoding="utf-8", newline="") as src:
        rows = list(csv.DictReader(src))
    if len(rows) != 12 or any(Fraction(row["p"]) != Fraction(1, 1000) for row in rows):
        raise ValueError("Expected twelve burst comparisons at p=0.001")
    for duration, marker, ls in [(3, "o", "-"), (6, "s", "--")]:
        line = sorted((r for r in rows if int(r["T"]) == duration), key=lambda r: Fraction(r["a"]))
        x = [float(Fraction(r["a"])) for r in line]
        if len(line) != 6 or not np.allclose(x, [.045, .09, .18, .27, .36, .45]):
            raise ValueError(f"Incomplete burst sweep at T={duration}")
        best = np.array([float(Fraction(r["minimax_relative_excess_percent"])) for r in line])
        markov = np.array([float(Fraction(r["markov1_worst_relative_excess_percent"])) for r in line])
        if not np.all((0 <= best) & (best <= markov)):
            raise ValueError("Inconsistent minimax and matched-decoder penalties")
        for y, color in [(best, "teal"), (markov, "rust")]:
            ax.plot(x, y, lw=1.42, ms=5.4 if duration == 3 else 3.45, marker=marker, ls=ls,
                    color=CARD[color], mew=.6, mec="white", clip_on=False, zorder=duration)
            offset = -1 if color == "teal" and duration == 6 else 0
            ax.annotate(f"{y[-1]:.2f}%", (x[-1], y[-1]), xytext=(5.5, offset),
                        textcoords="offset points", ha="left", va="center", color=CARD[color],
                        fontsize=7.65, weight="bold")
    # A square-root ordinate retains the zero penalties and enlarges their low end.
    ax.set_yscale("function", functions=(lambda x: np.sign(x)*np.sqrt(np.abs(x)),
                                         lambda y: y*np.abs(y)))
    ax.set(xlim=(.027, .458), ylim=(-.07, 40), xlabel="Immediate return probability $a$",
           ylabel="Relative excess (%)")
    ax.set_yticks([0, 1, 4, 10, 20, 30, 40])
    ax.set_xticks(x[1:], [f"{v:g}" for v in x[1:]])
    ax.set_xticks(x[:1], minor=True)
    handles = [mpl.lines.Line2D([], [], color=CARD[col], label=name, lw=2)
               for col, name in [("teal", "Minimax"), ("rust", "Markov-1")]]
    handles += [mpl.lines.Line2D([], [], color=CARD["subtitle"], marker=m, ls=ls, ms=3.7,
                                label=f"$T={t}$") for t,m,ls in [(3,"o","-"),(6,"s","--")]]
    ax.legend(handles=handles, loc="lower center", bbox_to_anchor=(.5, 1.05), ncol=4,
              fontsize=7.55, handlelength=1.6, columnspacing=1, handletextpad=.4,
              borderaxespad=.2)


def _classes(fig):
    ax = _schematic(fig, 0, 162, 150, "c", "Competing CSS histories")
    _label(ax, 121, 10, r"Minimum logical support of size $d_X=2m+1$")
    for x, title, color, first in [(29, "Class 0", "subtitle", (0, 1)),
                                   (150, r"Class $\ell(\bar L)$", "teal", (2, 3, 4))]:
        _label(ax, x+38, 28, title, color, 8.7, weight="bold")
        for a, b, group, clr in [(-5, 24, "$S_1$", "blue"), (32, 44, "$S_2$", "amber"),
                                  (52, 81, "$R$", "teal")]:
            ax.plot([x+a, x+b], [49, 49], color=CARD[clr], lw=1.35)
            _label(ax, x+(a+b)/2, 41, group, clr)
        for y, label, hits in [(65, "$1$", first), (87, "$K+1$", (2,))]:
            _label(ax, x-7, y, label, size=7.5, ha="right")
            ax.plot([x, x+76], [y, y], color=CARD["border"], lw=.9)
            for j in range(5):
                ax.scatter(x+19*j, y, s=53, lw=.85, zorder=3,
                           fc=CARD[color] if j in hits else "white",
                           ec=CARD[color] if j in hits else CARD["border"])
    _label(ax, 121, 110, "Both histories affect $m+1$ sites", size=8.7, weight="bold")


def _line(ax, x, y, color, marker, label, ls="-", ms=4.0, **kwargs):
    ax.plot(x, y, label=label, marker=marker, color=CARD[color], ls=ls,
            lw=1.4, ms=ms, mec="white", mew=.4, **kwargs)


def _readout(fig, results_dir):
    data = _data(results_dir, "noisy_and_correlated_theory")
    sweeps = data["part_b_joint_scaling_and_disappearance"]["kappa_sweeps"]
    ax = _panel(fig, 1, 162, 150, "d", "Competition with readout errors", above=46, below=32)
    for key, label, col, mark in [
        ("rep3_K2", r"Repetition, $p=10^{-5}$", "blue", "o"),
        ("surf9_K2", r"Surface, $p=10^{-4}$", "amber", "s"),
    ]:
        points = sweeps[key]["rows"]
        _line(ax, [r["kappa"] for r in points], [r["minimax_rel_excess_pct"] for r in points],
              col, mark, label)
    ax.set(xlim=(-.04, 2.55), ylim=(-1.25, 31), yticks=[0, 10, 20, 30],
           xlabel=r"Readout scaling $\kappa=q^2/p$", ylabel="Relative excess risk (%)")
    _legend(ax, 7.0)


def _geometry(fig, results_dir):
    data = _data(results_dir, "spatial_mechanism_transition")["families"]
    ax = _panel(fig, 0, 318.6, 161, "e", "Geometry of pair faults", above=61, below=32)
    ax.axvspan(.25, 1, color="#f8ece2", zorder=0)
    drawing = _canvas(fig, 24, 343, 240, 32)
    for key, offset, text, color, marker in [
        ("surf9_perp_pairs_control", 17, "Perpendicular", "blue", "o"),
        ("surf9_parallel_pairs", 140, "Parallel", "amber", "s"),
    ]:
        family = data[key]
        coord = [(offset+10*(i%3), 6+10*(i//3)) for i in range(9)]
        for i, j in family["pairs"]:
            drawing.plot(*zip(coord[i], coord[j]), lw=2.1, color=CARD[color])
        drawing.scatter(*zip(*coord), s=13, fc=CARD["border"], ec=CARD["subtitle"], lw=.5, zorder=3)
        drawing.plot([offset-4, offset+24], [16, 16], color=CARD["teal"], lw=1.5, zorder=4)
        _label(drawing, offset+32, 10, text, color, 7.9, ha="left")
        _label(drawing, offset+32, 22, f"$d_{{\\mathrm{{eff}}}}={family['d_eff']}$", color, 7.8, ha="left")
        pts = [row for row in family["dense_lambda_sweep"] if row["lambda"] <= 1.25]
        if any(r["p"] != 1e-4 for r in pts) or family["q_ratio"] != 0:
            raise ValueError("Pair sweep requires p=1e-4 and q=0")
        _line(ax, [r["lambda"] for r in pts], [r["global_rel_excess_pct"] for r in pts],
              color, marker, text, ms=3.4)
    ax.set(xlim=(-.03, 1.24), ylim=(-1.5, 33), yticks=[0, 10, 20, 30],
           xticks=np.arange(0, 1.21, .2), xlabel=r"Pair amplitude $\lambda=p_{\rm pair}/p$",
           ylabel="Relative excess risk (%)")


def _circuits(fig, results_dir):
    data = _data(results_dir, "circuit_level_robustness")["sweeps"]
    ax = _panel(fig, 1, 318.6, 161, "f", "Circuit-level noise", left=47, above=61, below=32)
    handles = []
    for key, name, color, marker in [("rep_d3_K2_std", "Repetition", "blue", "o"),
                                      ("surf_d3_K2_term_all", "Surface", "amber", "s")]:
        # Use every detector in the terminal-readout surface circuit.
        sweep = {row["c_ratio"]: row["points"] for row in data[key]["by_c"]}
        for c, ls in [(0, "-"), (1, "--"), (5, ":")]:
            points = sweep[c]
            _line(ax, [r["p"] for r in points], [r["minimax_rel_excess_pct"] for r in points],
                  color, marker, name, ls=ls, ms=3.2)
        handles.append(mpl.lines.Line2D([], [], marker=marker, ms=3.6, color=CARD[color], label=name))
    leg = ax.legend(handles=handles, ncol=2, loc="lower center", bbox_to_anchor=(.47, 1.22),
                    handlelength=1.5, handletextpad=.45, columnspacing=1.5, borderaxespad=.2)
    ax.add_artist(leg)
    ax.legend(handles=[mpl.lines.Line2D([], [], color=CARD["subtitle"], ls=ls, label=f"$c={c}$")
                       for c, ls in [(0, "-"), (1, "--"), (5, ":")]],
              loc="lower center", bbox_to_anchor=(.47, 1), ncol=3, columnspacing=1.3,
              borderaxespad=.2, handletextpad=.45)
    ax.set(xscale="log", yscale="log", ylim=(5e-4, 52),
           xlabel="Stationary fault rate $p$", ylabel="Relative excess risk (%)")
    ax.set_yticks([.001, .01, .1, 1, 10])
    ax.yaxis.set_minor_locator(mpl.ticker.NullLocator())
    ax.xaxis.set_minor_locator(mpl.ticker.NullLocator())


@mpl.rc_context(STYLE)
def _fig2(results_dir: Path, out_dir: Path, burst_panel) -> None:
    fig = plt.figure(figsize=(WIDTH/72, 485/72))
    _calibration_window(fig)
    burst_panel(fig, results_dir)
    _classes(fig)
    _readout(fig, results_dir)
    _geometry(fig, results_dir)
    _circuits(fig, results_dir)
    _save(fig, out_dir, "fig2_general_theory")


def build_fig2_general_theory(results_dir: Path, out_dir: Path) -> None:
    """Compare the minimax rule and the matched first-order Markov decoder."""
    _fig2(results_dir, out_dir, _burst)


def build_fig2_archive(results_dir: Path, out_dir: Path) -> None:
    """Reproduce the archived figure with minimax curves alone."""
    _fig2(results_dir, out_dir, _burst_archive)
