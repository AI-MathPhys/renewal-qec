"""Render standalone experiment figures from the committed tables."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import pandas as pd
from common import OUT

PLOTS = OUT.parents[1] / "figures_reproduced" / "diagnostics"

plt.rcParams.update({"svg.fonttype":"none", "svg.hashsalt":"renewal-qec-t3",
                     "axes.spines.top":False,"axes.spines.right":False,
                     "axes.edgecolor":"#b4c0c7","text.color":"#162e40",
                     "axes.labelcolor":"#213a4a","axes.titleweight":"bold",
                     "font.size":10,"legend.frameon":False,"legend.fontsize":9})
BLUE,RED,GREEN = "#195c95","#bc481d","#00806e"


def table(name):
    return pd.read_csv(OUT/(name+".csv"))


def base(ax, title, ylabel, ticks=None):
    ax.set_title(title, loc="left", pad=13, fontsize=12)
    ax.grid(axis="y", color="#dee6eb", linewidth=.8)
    ax.set_axisbelow(True)
    ax.set_ylabel(ylabel)
    if ticks is not None:
        ax.set_xscale("log",base=2)
        ax.set_xticks(ticks,[f"{d:,}" for d in ticks])
        ax.set_xlabel("Code distance")


def curve(ax, frame, field, label, color, marker):
    ax.plot(frame.d,100*frame[field],marker+"-",lw=2,ms=6,label=label,color=color)


def export(fig,name):
    PLOTS.mkdir(parents=True, exist_ok=True)
    for ext in ("svg","png"):
        fig.savefig(PLOTS/(name+"."+ext),dpi=180,metadata={"Date":None} if ext=="svg" else {})
    path = PLOTS/(name+".svg")
    lines = path.read_text(encoding="utf8").splitlines()
    path.write_text("".join(line.rstrip()+"\n" for line in lines), encoding="utf8", newline="\n")
    plt.close(fig)


def scaling():
    fig,axes = plt.subplots(2,2,figsize=(11,7.8),layout="constrained")
    fig.get_layout_engine().set(w_pad=.18,h_pad=.16)
    a,b,c,d = axes.flat
    pair = table("pairs").query("d>=15 and w==0.75")
    z = table("interval").query("scan==1601")
    low,high = z[z.lo==.03],z[z.lo>.03]
    loss = "Relative excess (%)"
    base(a,"a    Which laws must one decoder cover?",loss,pair.d)
    curve(a,low,"scanned_upper","Interval [0.03, 0.75]",RED,"o")
    curve(a,high,"scanned_upper","Interval from cutoff to 0.75",GREEN,"s")
    curve(a,pair,"exact_relative","Endpoints only",BLUE,"^")
    a.set_ylim(-1,41)
    a.legend(loc="upper left")
    base(b,"b    Interval from the cutoff to 0.75",loss,pair.d)
    curve(b,high,"critical","Fixed cutoff decoder",BLUE,"^")
    curve(b,high,"scanned_upper","Minimax at each distance",GREEN,"s")
    b.set_ylim(0,41)
    b.legend()
    z = table("budgets").query("width==12 and d>=255")
    fixed,moving = z[z.family=="fixed"],z[z.family=="moving"]
    ticks = [255,1023,4095,16383]
    base(c,"c    Fixed pair  {0.03, 0.10}",loss,ticks)
    c.set_yscale("log")
    curve(c,fixed,"no_extra","No extra records",BLUE,"^")
    curve(c,fixed,"one_extra","One record",RED,"o")
    curve(c,fixed,"two_extra","Two records",GREEN,"s")
    c.legend(loc="upper left")
    base(d,"d    Two extra calibration records",loss,ticks)
    curve(d,fixed,"two_extra","Fixed pair",GREEN,"s")
    curve(d,moving,"two_extra","Moving pair",RED,"o")
    d.set_ylim(0,100)
    d.legend()
    export(fig,"scaling")


def hardware():
    fig,(a,b) = plt.subplots(1,2,figsize=(10.8,4.0),layout="constrained")
    fig.get_layout_engine().set(w_pad=.18,h_pad=.16)
    z = table("ibm_paired")
    base(a,"a    Recurrence identification","Correct assignments (%)")
    base(b,"b    Logical errors avoided","Fewer errors per 100,000 targets")
    b.axhline(0,color="#456070",lw=1)
    raw = table("ibm_targets").query("chains>=4 and k<=3")
    for arm,name,color,marker,move in [("shared","Shared law",BLUE,"o",-.04),
                                       ("independent","Independent laws",RED,"s",.04)]:
        r = raw[raw.arm==arm].groupby("k").sum(numeric_only=True)
        a.plot(r.index,100*r.law_correct/r.shots,marker+"-",color=color,label=name,lw=2)
        t = z[z.metric==arm+"_gain"]
        b.errorbar(t.k+move,1e5*t.estimate,
                   yerr=1e5*np.array([t.estimate-t.low,t.high-t.estimate]),
                   fmt=marker+"-",color=color,label=name,lw=2,capsize=4)
    for ax in (a,b):
        ax.set_xticks(range(4))
        ax.set_xlabel("Companion chains")
        ax.legend(loc="upper left")
    a.set_ylim(50,73)
    export(fig,"companions")


if __name__ == "__main__":
    scaling()
    hardware()
