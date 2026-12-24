"""Publication plots for the six-round calibration study and archived hardware tests.

The revised figures share the width, fonts and panel style of Fig. 3. All
coordinates for the layout are PDF points measured from the top left.
Regenerate with make_main_figures.py --revised --figures 5 6.
"""
from __future__ import annotations

import json
from pathlib import Path

import matplotlib as mpl
mpl.use("Agg")
from matplotlib import pyplot as plt, patches
from matplotlib.lines import Line2D
import numpy as np

if __package__:
    from .plot_theorem3 import CARD, STYLE, WIDTH, _save
else:
    from plot_theorem3 import CARD, STYLE, WIDTH, _save

INK, MUTED, GRID, BLUE, TEAL = (CARD[k] for k in ("title", "subtitle", "grid", "blue", "teal"))
ORANGE, PURPLE, SLATE = "#c75e19", "#71568f", "#546e89"
L, W, GAP, HEAD = 5.4, 507.6, 7.92, 21.2
RC = {**STYLE, "savefig.pad_inches": 0, "legend.fontsize": 7.65,
      "axes.labelsize": 8.35, "xtick.labelsize": 7.8, "ytick.labelsize": 7.8,
      "axes.titleweight": "normal", "axes.labelweight": "normal"}

def _read(root, name):
    return json.loads((Path(root) / (name + ".json")).read_text(encoding="utf-8"))

def _label(ax, x, y, value, *, color=INK, bold=False, ha="left", size=8.1, **kwargs):
    return ax.text(x, y, value, color=color, va="center", ha=ha, size=size,
                   weight="bold" if bold else "normal", **kwargs)

def _rule(ax, x, x1, y, color=GRID, lw=.7):
    ax.plot([x, x1], [y, y], color=color, lw=lw, solid_capstyle="butt")

def _panel(fig, x, top, w, h, letter, title):
    H = fig.get_figheight()*72
    ax = fig.add_axes([x/WIDTH, 1-(top+h)/H, w/WIDTH, h/H])
    ax.set(xlim=(0,w), ylim=(h,0))
    ax.axis("off")
    box = patches.FancyBboxPatch((0,0), w,h, boxstyle="round,pad=0,rounding_size=4.6",
                                  facecolor="white", edgecolor=CARD["border"], lw=.95, clip_on=False)
    ax.add_patch(box)
    strip = patches.Rectangle((0,0),w,HEAD, facecolor=CARD["header"], lw=0)
    ax.add_patch(strip)
    strip.set_clip_path(box)
    _label(ax, 10,10.3,letter,bold=True,size=11.7)
    _label(ax, 26,10.8,title,bold=True,size=10.3)
    return ax

def _axes(panel, left, top, right, bottom, grid="y"):
    fig = panel.figure
    H = fig.get_figheight()*72
    p = panel.get_position()
    a = fig.add_axes([p.x0+left/WIDTH, p.y1-bottom/H,
                      (right-left)/WIDTH, (bottom-top)/H], facecolor="none")
    a.set_axisbelow(True)
    if grid:
        a.grid(axis=grid, ls=(0,(1.15,2.5)), color=GRID, lw=.65)
    return a

def _arrow(ax, p0, p1, color=BLUE):
    ax.annotate("", xy=p1, xytext=p0, arrowprops=dict(arrowstyle="-|>", lw=1,
                color=color, shrinkA=0, shrinkB=0, mutation_scale=8))

def _key(ax, y, handles, *, size=7.7, columns=None, spacing=1.05, length=1.45):
    w,h = ax.get_xlim()[1],ax.get_ylim()[0]
    return ax.legend(handles=handles, loc="center", bbox_to_anchor=(.5,1-y/h),
                     borderpad=0, borderaxespad=0, frameon=False,
                     ncol=columns or len(handles), columnspacing=spacing,
                     handletextpad=.4, handlelength=length, labelspacing=.42,
                     fontsize=size, labelcolor=INK)

def _symbol(name, marker, color, line="none", open_mark=False):
    return Line2D([],[],label=name, color=color, ls=line, lw=1.4, marker=marker,
                  markerfacecolor="white" if open_mark else color, ms=4.2, mew=.85)

# Figure 5 -----------------------------------------------------------------
def _workflow(ax):
    # A single decision test branches into three possible actions.
    for y, title, subtitle in [
        (39, "Collect syndrome records", "Choose horizon and batch size."),
        (78, "Update the noise model", r"Posterior $\pi_t$ and confidence set $\mathcal{C}_t$"),
        (117, "Test the recovery rule", r"Check excess risk for each law in $\mathcal{C}_t$."),
    ]:
        _label(ax,48,y-4,title,bold=True,size=9.05)
        _label(ax,48,y+8,subtitle,color=MUTED,size=7.8)
    for row,bits in enumerate([[0,1,0,1,0],[1,0,0,1,1]]):
        for i,b in enumerate(bits):
            ax.add_patch(patches.Rectangle((16+i*5.3,34+row*6.7),4.4,5.6,
                         fc=BLUE if b else "#d9e6f1",lw=0))
    for baseline,heights,focus,color in [(87,[4,8,14,7,4],2,BLUE),(126,[8,11,6,17,7],3,ORANGE)]:
        for i,ht in enumerate(heights):
            ax.add_patch(patches.Rectangle((16.5+i*5.1,baseline-ht),3.8,ht,lw=0,
                                           fc=color if i==focus else "#7da6c9"))
    _rule(ax,15.5,42,87,INK,.8)
    _rule(ax,20.5,32,70,TEAL,1.4)
    ax.plot([15,42],[113.5]*2,ls="--",lw=1,color=INK)
    _arrow(ax,(28.5,50),(28.5,65))
    _arrow(ax,(28.5,90),(28.5,105))
    ax.plot([8,8,12],[155,40,40],color=BLUE,lw=.95)
    _arrow(ax,(9,40),(14.8,40))
    _rule(ax,8,15,155,BLUE,1)
    ax.plot([105,105],[132,137],color=SLATE,lw=.85)
    _rule(ax,40,174,137,SLATE,.85)
    for x,title,note,color in [(40,"Resample","Budget left",BLUE),
            (105,"Certify",r"Pass, $\mathcal{C}_t\ne\varnothing$",TEAL),(174,"Abstain","Budget spent",ORANGE)]:
        _arrow(ax,(x,137),(x,147),color)
        _label(ax,x,155,title,bold=True,ha="center",color=color,size=8.6)
        _label(ax,x,169,note,ha="center",color=MUTED,size=7.7)

def _cost_table(ax, primary, conventional):
    keys = ["memoryless"]+[f"lag{k}_v75" for k in range(2,6)]
    columns = ["None"]+[f"Lag {k}" for k in range(2,6)]
    positions = np.arange(5)*32+137
    for x,label in [(8,"Acquisition"),(66,"Stop rule")]:
        _label(ax,x,33,label,bold=True,size=8,color=MUTED)
    for x,label in zip(positions,columns):
        _label(ax,x,33,label,bold=True,ha="center",size=7.9,color=MUTED)
    _rule(ax,8,282,41)
    _rule(ax,8,282,107)
    cmap = mpl.colors.LinearSegmentedColormap.from_list("rounds",["#edf4f8","#a8c2d7","#2e5478"])
    rules = [("Risk", "Decision", "decision_oriented"),("Info gain", "Decision", "info_gain"),
             ("Full (6)", "Decision", "fixed_full"),("Short (2)", "Decision", "fixed_short"),
             ("Info gain","Single law","info_gain_param_stop"),("Info gain","TV ≤ 0.01","info_gain_tv_001"),
             ("Info gain","Δ ≤ 0.15","info_gain_param_tol_15")]
    for i,(acq,stop,policy) in enumerate(rules):
        y = 50+i*15.9+(3 if i>=4 else 0)
        for x,label in [(8,acq),(66,stop)]:
            _label(ax,x,y,label,bold=i==0,color=TEAL if i==0 else INK,size=8.1)
        for x,k in zip(positions,keys):
            result = (primary[k]["policies"] if i < 5 else conventional[k])[policy]
            val = int(result["median_cost"])
            if val==59968:
                fill,txt,ink = "#fbe8da","Limit","#9b410d"
            else:
                hue = np.clip(np.log(val/192.)/np.log(2144/192.),0,1)
                fill,txt,ink = cmap(hue),f"{val:,}",("white" if hue>.67 else INK)
            ax.add_patch(patches.Rectangle((x-15.2,y-7),30.4,14,color=fill,lw=0))
            _label(ax,x,y,txt,ha="center",color=ink,bold=i==0 or val==59968,size=8.0)
    _label(ax,145,169.5,"Limit = 59,968 rounds with two-round records.",
           color="#954311",ha="center",size=7.9)

def _checkpoints(ax, result):
    """Show reported budget checkpoints, without interpolating stopping times."""
    curve = result["curve"]
    budgets = [0,128,256,512,1024]
    idx = [curve["cost_grid"].index(b) for b in budgets]
    xs = np.arange(len(idx))
    for row,(key,label,col,top,bottom,upper) in enumerate([
        ("mean_rel_excess_pct","Mean relative excess (%)",BLUE,40,91,37),
        ("mean_entropy","Mean posterior entropy (nats)",PURPLE,111,153,3.85)]):
        vals = np.asarray(curve[key])[idx]
        _label(ax,9,top-8,label,bold=True,size=8.5)
        a=_axes(ax,9,top,200,bottom,None)
        a.set(xlim=(-.5,4.5), ylim=(0,upper), yticks=[])
        a.spines["left"].set_visible(False)
        a.spines["bottom"].set_color(MUTED)
        a.set_xticks(xs, [f"{n:,}" for n in budgets])
        a.tick_params(axis="x",length=0,labelbottom=bool(row),pad=3)
        a.bar(xs,vals,width=.59,color=col,linewidth=0)
        if row==0:
            a.axhline(10,color=ORANGE,ls=(0,(3,2)),lw=.95,zorder=1)
            _label(ax,200,top-8,"10% target",size=7.9,color="#a44717",ha="right")
            ax.plot([136,152],[top-8]*2,color=ORANGE,ls=(0,(3,2)),lw=.95)
        else:
            a.set_xlabel("Available calibration rounds",labelpad=2.2)
        for x,v in enumerate(vals):
            a.annotate(f"{v:.2f}",(x,v),xytext=(0,1.4),textcoords="offset points",
                       ha="center",va="bottom",color=col,fontsize=7.85,weight="bold",
                       bbox=dict(fc="white",ec="none",pad=.9))
    _rule(ax,9,200,184)
    _label(ax,104.5,195,f"{result['certified_count']}/{result['replicates']} certified"
           f"   ·   Median {int(result['median_cost'])} rounds",ha="center",color=TEAL,bold=True,size=8.05)

def _surface(ax, surface, audit):
    policies = surface["stage_a_exact_d3"]["p10_q02"]["targets"]["lag2_v75_coupled"]["policies"]
    cost = policies["decision_oriented"]["median_cost"]
    ref = policies["info_gain_param_stop"]["median_cost"]
    rel = policies["decision_oriented"]["mean_rel_excess_pct"]
    _label(ax,9,34,r"Coupled faults, $d=3$",bold=True,size=8.6)
    _label(ax,281,34,f"{rel:.2f}% mean relative excess",ha="right",color=MUTED,size=7.95)
    for y,v,s,col in [(51,cost,"Decision",TEAL),(67,ref,"Single law",SLATE)]:
        _label(ax,9,y,s)
        width = 147*v/ref
        ax.add_patch(patches.Rectangle((60,y-4),width,8,lw=0,fc=col))
        _label(ax,65+width,y,f"{int(v):,} rounds",bold=True,color=col)
    _rule(ax,9,281,79)
    _label(ax,9,91,"Independent sites",bold=True,size=8.6)
    for x,m,n,col in [(111,"o","Plug-in",BLUE),(173,"s","Paired",TEAL),(233,"^","Short",ORANGE)]:
        ax.plot([x],[91],m,ms=5,mec=col,mfc="white" if m=="s" else col,mew=1.1)
        _label(ax,x+6,91,n,bold=True,color=col,size=8.1)
    _label(ax,77,108,"Median rounds",bold=True,ha="center",size=8.1)
    _label(ax,220,108,"Held-out error (%)",bold=True,ha="center",size=8.1)
    _label(ax,14,123,"$d$",ha="center",color=MUTED)
    for x,marker,col in [(46,"o",BLUE),(87,"s",TEAL),(130,"^",ORANGE)]:
        ax.plot(x,123,marker,mec=col,mew=1.1,mfc="white" if marker=="s" else col,ms=4.9)
    _rule(ax,8,149,130)
    a=_axes(ax,162,116,278,186,"x")
    a.set(xlim=(-.22,8.35),ylim=(-.5,4.5),xticks=[0,2,4,6,8],yticks=[])
    a.spines["left"].set_visible(False)
    for i,d in enumerate([5,7,9,11]):
        p=surface["stage_b_scalable"][str(d)]["targets"]["lag2_indep"]["policies"]
        pi,sh=p["decision_oriented"],p["fixed_short"]
        ladder=audit.get(f"d{d}",{}).get("ladder",{})
        pair=(ladder["8192"]["adaptive_episodes"]["lag2_indep"]["paired_rel10"] if "8192" in ladder else None)
        y=3-i
        yc=186-14*(y+.5)
        _label(ax,14,yc,str(d),ha="center",bold=True)
        for x,info,col in [(46,pi,BLUE),(87,pair,TEAL),(130,sh,ORANGE)]:
            _label(ax,x,yc,f"{int(info['median_cost']):,}" if info else "—",
                   color=col if info else MUTED,ha="center",size=8.05)
        ep, es = (t["mean_deployed_risk_pct"] for t in (pi,sh))
        a.plot([ep,es],[y,y],color="#aac1d4",lw=1.2)
        if pair:
            a.plot(pair["mean_heldout_err_pct"],y,"s",mec=TEAL,mfc="white",ms=7.2,mew=1.15)
        a.plot(ep,y,"o",ms=4.1,color=BLUE)
        a.plot(es,y,"^",ms=4.5,color=ORANGE)
        if d==11:
            for x,col in [(ep,BLUE),(es,ORANGE)]:
                _label(a,x+.39,y,f"{x:.2f}",color=col,bold=True,size=7.9,
                       bbox=dict(fc="white",ec="none",pad=.5))

@mpl.rc_context(RC)
def build_fig5_decision_calibration(results_dir, out_dir):
    rep = _read(results_dir,"adaptive_repetition")["primary_multilag_p003"]
    controls = _read(results_dir,"robust_adaptive_calibration")["part_d_conventional_stopping_baselines"]
    surface = _read(results_dir,"adaptive_surface_code")
    audit = _read(results_dir,"risk_matrix_and_info_bounds")["part_a_risk_matrix_certification_audit"]
    fig=plt.figure(figsize=(WIDTH/72,403/72),facecolor="white")
    left=209
    right=W-left-GAP
    x=L+left+GAP
    _workflow(_panel(fig,L,5, left,181,"a","Sequential calibration"))
    _cost_table(_panel(fig,x,5,right,181,"b","Median rounds by recurrence lag"),rep,controls)
    _checkpoints(_panel(fig,L,194,left,204,"c","Decision stopping at lag 5"),
                 rep["lag5_v75"]["policies"]["decision_oriented"])
    _surface(_panel(fig,x,194,right,204,"d","Surface codes with lag-2 recurrence"),surface,audit)
    _save(fig,out_dir,"fig5_decision_calibration")

# Figure 6 -----------------------------------------------------------------
def _span(ax, data):
    devs=["Kingston","Pittsburgh","Fez"]
    settings=[(9,7),(11,7),(11,9)]
    trials={(c["device"],c["config"]):c for c in data["ibm_conditions"]
            if c["split_role"]!="nested_retrospective"}
    if len(trials)!=9 or sum(q["frozen_unlabeled_vs_order1"]["n_snapshots"] for q in trials.values())!=54:
        raise ValueError("The temporal-span analysis needs nine settings and 54 jobs.")
    _key(ax,33,[_symbol("Unlabeled","o",BLUE),_symbol("Labeled","s",TEAL),
                _symbol("Best on test","D",ORANGE)],size=7.9,length=.95)
    _label(ax,7,49,"Processor",bold=True,color=MUTED,size=7.85)
    _label(ax,63.8,49,"$d$",ha="center",color=MUTED,size=8.5)
    _label(ax,77,49,"$r$",ha="center",color=MUTED,size=8.5)
    _label(ax,161,49,"Gain over lag 1 (pp)",bold=True,color=MUTED,ha="center",size=8.15)
    _rule(ax,7,242,56)
    a=_axes(ax,85,58,240,187,"x")
    a.set(xlim=(-.32,1.8),xticks=[0,.5,1,1.5],xticklabels=["0","0.5","1.0","1.5"],yticks=[],ylim=(187,58))
    a.spines["left"].set_visible(False)
    a.axvline(0,color=INK,ls="--",lw=.85)
    for i,dev in enumerate(devs):
        yc=79+43*i
        _label(ax,6.5,yc,dev,bold=True,size=7.75)
        if i:
            _rule(ax,7,242,yc-21.5)
        for j,(d,r) in enumerate(settings):
            y=yc+(j-1)*13.6
            rec=trials[("ibm_"+dev.lower(),f"d{d}_r{r}")]
            for x,v in [(63.8,d),(77,r)]:
                _label(ax,x,y,str(v),ha="center",size=7.95)
            for dy,name,c,m in [(-3.6,"frozen_unlabeled_vs_order1",BLUE,"o"),
                                (0,"frozen_val_labeled_vs_order1",TEAL,"s")]:
                st=rec[name]
                lo,hi=st["block_ci95_pp" if dev=="Fez" else "cluster_ci95_pp"]
                a.hlines(y+dy,lo,hi,color=c,lw=1.05)
                a.plot(st["gain_pp"],y+dy,m,ms=3.65,mew=.32,mec="white",color=c)
            a.plot(rec["retrospective_oracle_gain_pp"],y+3.6,"D",color=ORANGE,
                   ms=3.35,mec="white",mew=.32)

def _circuit_map(ax,rig,rds,by_key):
    for x,title,lag,c in [(63,"With reset",1,BLUE),(187,"Without reset",2,ORANGE)]:
        _label(ax,x,32,title,ha="center",bold=True,color=c,size=8.5)
        _label(ax,x,46,r"$d_t=m_t\oplus m_{t-"+str(lag)+"}$",ha="center",size=8.85)
        _rule(ax,x-35,x+35,60,GRID,1.3)
        for i,label in enumerate(("$d_t$","$d_{t+1}$","$d_{t+2}$")):
            pos=x+(i-1)*35
            hit=i in (0,lag)
            ax.plot(pos,60,"o",ms=5.7,mfc=c if hit else "white",mew=.95,
                    mec=c if hit else CARD["border"])
            _label(ax,pos,70,label,ha="center",size=8.25)
    _rule(ax,8,242,79)
    a=_axes(ax,33,102,239,177)
    a.set(xlim=(7.1,24.9),xticks=rds,yticks=[0,.5,1,1.5],ylim=(-.25,1.8),
          xlabel="Syndrome rounds",ylabel="Gain (pp)")
    a.axhline(0,color=SLATE,lw=.73)
    for series,desc,c,m in [("no_reset_gain_pp","No reset",ORANGE,"o"),
                             ("with_reset_gain_pp","Reset",BLUE,"s")]:
        vals=[rig["hard_interaction_50k"]["per_round"][str(r)][series] for r in rds]
        a.plot(rds,vals,lw=1.55,color=c,marker=m,ms=3.9,label=desc)
    native=[by_key[False,r]["hard_contrasts_full50k"]["order1_vs_circuit_native"]["delta_pp"] for r in rds]
    a.plot(rds,native,"--^",lw=1.4,color=TEAL,ms=4,label="Native edges")
    _key(ax,90,a.get_legend_handles_labels()[0],size=7.85,spacing=1.2)

def _degradation(ax,data):
    a=_axes(ax,31,58,238,142)
    a.axhline(0,color=SLATE,lw=.76)
    for key,name,col,style in [
        ("rigetti_no_reset","Rigetti, no reset",ORANGE,"-o"),
        ("rigetti_with_reset","Rigetti, reset",BLUE,"--s"),
        ("ibm_o3","IBM, lag 3",TEAL,"-D"),
        ("google","Google controls",SLATE,":^")]:
        curve=data["summary"][key+"_curve"]
        a.plot([r["q_add_pct"] for r in curve],[r["mean_gain_pp"] for r in curve],
               style,ms=3.95,lw=1.45,color=col,label=name,mew=.5)
    a.set_xscale("symlog",linthresh=.1)
    a.set(xticks=[0,.1,.5,1,2,5,10],xticklabels=["0","0.1","0.5","1","2","5","10"],
          xlabel="Added error probability (%)",ylabel="Mean gain (pp)",ylim=(-.48,4.6),yticks=[0,1,2,3,4])
    _key(ax,38.5,a.get_legend_handles_labels()[0],columns=2,size=7.85,spacing=1.4)

def _soft(ax,rds,by_key):
    a=_axes(ax,32,58,238,142)
    a.axhline(0,color=SLATE,lw=.73)
    handles=[]
    for reset,color,m,xshift,desc in [(False,ORANGE,"o",-.53,"No reset"),(True,BLUE,"s",.53,"Reset")]:
        for soft,key in [(False,"hard_lag1_vs_lag2"),(True,"lag2_beyond_soft_s1_vs_s2")]:
            entries=[by_key[reset,r]["soft_readout_control"][key] for r in rds]
            v=np.array([e["delta_pp"] for e in entries])
            lo,hi=np.asarray([e["boot_ci95_pp"] for e in entries]).T
            ls="--" if soft else "-"
            name=desc+(", soft" if soft else ", hard")
            a.errorbar(np.asarray(rds)+xshift+(.26 if soft else -.26),v,yerr=[v-lo,hi-v],color=color,mec=color,
                       fmt=m,mfc="white" if soft else color,ms=3.85,mew=.95,
                       lw=1.35,elinewidth=1.05,ls=ls,capsize=0)
            handles.append(_symbol(name,m,color,ls,soft))
    a.set(xticks=rds,ylim=(-1.4,2.08),yticks=[-1,0,1,2],xlabel="Syndrome rounds",
          ylabel="Lag-2 gain (pp)",xlim=(6.8,25.2))
    _key(ax,38.5,handles,columns=2,size=7.85,spacing=1.45)


# The last row gives the nine-configuration test more space than the pilot.
_SWEEP_WIDTH = 183
_TRANSFER_WIDTH = W - _SWEEP_WIDTH - GAP

def _sweep(ax,gs):
    data=gs["part_b_aggregate_budget_curves"]["ibm_5_swept_configs"]
    a=_axes(ax,32,72,_SWEEP_WIDTH-11,178)
    xs=[10,20,30,50,75,100]
    for key,name,col,style,marker in [
        ("unlab_loo_decision","Leave-one-out",BLUE,"-","o"),
        ("unlab_add_decision","Add-one-in",PURPLE,"--","v"),
        ("val_labeled_decision","Labeled",TEAL,"-.","s"),
        ("strongest_corr","Probability",ORANGE,"-","^"),
        ("random_matched","Random",SLATE,":","D")]:
        vals=[data[f"{x}pct"][key]["mean_gain_pp"] for x in xs]
        a.plot(xs,vals,ls=style,marker=marker,color=col,lw=1.4,ms=3.95,label=name,
               zorder=4 if col==BLUE else 3,mew=.4)
    full=data["100pct"]["unlab_loo_decision"]["mean_gain_pp"]
    kept=data["20pct"]["unlab_loo_decision"]["mean_gain_pp"]
    a.axhline(full,color=INK,lw=1.05,ls=(0,(1.4,1.8)),label="Full graph")
    a.set(xlabel="Added edges retained (%)",ylabel="Mean gain (pp)",
          ylim=(0,.56),yticks=np.arange(0,.51,.1),xticks=xs,xlim=(6,104))
    a.plot(20,kept,"o",mfc="white",mec=BLUE,mew=1.15,ms=6.0,zorder=6)
    a.annotate(f"{100*kept/full:.1f}% of full gain",(20,kept),xytext=(63,.092),
               ha="center",va="center",size=8.1,weight="bold",color=BLUE,
               arrowprops=dict(arrowstyle="-",lw=.85,color=BLUE,shrinkB=4.1,
                               connectionstyle="angle,angleA=180,angleB=-81,rad=2"),zorder=5)
    _key(ax,45.7,a.get_legend_handles_labels()[0],size=7.9,columns=2,spacing=1.25)


def _ibm_transfer_panel(fig,results_dir):
    """Compare the three rankings at the same edge budget and retain the full-graph test."""
    transfer=_read(results_dir,"ibm_transfer/ibm_transfer")
    data=transfer["configurations"]
    order=[(dev,d) for dev in ("Kingston","Pittsburgh","Fez") for d in (7,9,11)]
    rows=[data[f"ibm_{dev.lower()}/d{d}_r5"] for dev,d in order]
    weights=[r["shots"] for r in rows]
    njobs=sum(len(r["snapshot_differences_pp"]) for r in rows)
    if len(data)!=len(rows) or njobs!=53 or sum(weights)!=1_091_432:
        raise ValueError("The five-round validation requires 53 jobs and 1,091,432 held-out decisions.")
    if sum(r["retained"] for r in rows)!=2485 or sum(r["candidates"] for r in rows)!=12448:
        raise ValueError("The fixed budget selects 2,485 of 12,448 additional edges.")
    methods=("loo20","prob20","random20","full")
    errs=np.array([[r["error_percent"][m] for m in methods] for r in rows])
    means=np.stack((errs.mean(axis=0),np.average(errs,axis=0,weights=weights)))
    if not np.isclose(means[0,0]-means[0,-1],transfer["mean_sparse_minus_full_pp"],atol=1e-12):
        raise ValueError("Unexpected configuration weights.")
    w=_TRANSFER_WIDTH
    panel=_panel(fig,L+_SWEEP_WIDTH+GAP,399,w,207,"f","IBM rankings at a 20% edge budget (53 jobs)")
    left, right=222,w-10
    ax=_axes(panel,left,53,right,186,"x")
    ax.set(xlim=(-.238,.238),xticks=[-.2,0,.2],xticklabels=["−0.2","0","0.2"],
           ylim=(186,53),yticks=[])
    ax.spines["left"].set_visible(False)
    ax.axvline(0,ls="--",color=INK,lw=.85)
    centers=[86,123,161,201]
    _label(panel,7,43,"Processor",bold=True,color=MUTED,size=7.7)
    _label(panel,62,43,"$d$",ha="center",color=MUTED,size=8.5)
    _label(panel,143,29,"Logical error (%)",color=MUTED,bold=True,ha="center",size=8.05)
    _rule(panel,68,217,36)
    for x,label,color in zip(centers,["LOO","Prob.","Random","Full"],[BLUE,ORANGE,SLATE,INK]):
        _label(panel,x,43,label,color=color,bold=True,ha="center",size=7.75)
    _label(panel,(left+right)/2,37,"LOO − full (pp)",color=MUTED,bold=True,ha="center",size=7.75)
    for y in [50,88,123.5,159]:
        _rule(panel,7,w-7,y)
    panel.plot([182,182],[36,186],color=GRID,lw=.7)
    panel.add_patch(patches.Rectangle((4,159.5),w-8,26.5,lw=0,fc="#edf4f8",zorder=1.1))

    def cell(x,y,s,*,left_align=False,bold=False,col=INK,size=7.9):
        _label(ax,(x-left)/(right-left),y,s,ha="left" if left_align else "center",color=col,
               bold=bold,size=size,transform=ax.get_yaxis_transform(),clip_on=False)

    def rates(y, values, aggregate=False):
        for j,(x,v) in enumerate(zip(centers,values)):
            cell(x,y,f"{v:.4f}" if aggregate else f"{v:.3f}",
                 bold=aggregate,col=BLUE if j==0 else INK,size=7.85)

    for i,((dev,d),row) in enumerate(zip(order,rows)):
        y=58.5+11*i+2.5*(i//3)
        if i%3==1:
            cell(6.5,y,dev,left_align=True,bold=True,size=7.7)
        cell(62,y,str(d))
        rates(y, errs[i])
        delta=row["sparse_minus_full_pp"]
        if not np.isclose(delta,errs[i,0]-errs[i,-1],atol=1e-12):
            raise ValueError("Check the sign and units of the gap.")
        ci=row["paired_snapshot_95_pp"]
        if dev=="Fez":
            jobs=row["snapshot_differences_pp"]
            if ci is not None or len(jobs)!=2:
                raise ValueError("Fez requires two separate job estimates per distance.")
            ax.plot(jobs,[y-3.45,y+3.45],"o",ms=3.04,mfc="white",mec=SLATE,mew=.82,zorder=3)
        else:
            ax.hlines(y,*ci,color=BLUE,lw=1.22,zorder=3)
        ax.plot(delta,y,"o",color=BLUE,ms=3.85,mew=.32,zorder=4)
    for (y,title),values in zip([(167,"Config. mean"),(179,"Pooled")],means):
        cell(7,y,title,left_align=True,bold=True,size=7.7)
        rates(y,values,aggregate=True)
        ax.plot(values[0]-values[-1],y,"D",ms=4.55,mew=.3,color=TEAL,zorder=5)

@mpl.rc_context(RC)
def build_fig6_experimental_hardware(results_dir,out_dir):
    data=_read(results_dir,"nested_cross_hardware")
    rig=_read(results_dir,"rigetti_reset_intervention")
    rd=_read(results_dir,"hardware_readout_degradation")
    gs=_read(results_dir,"hardware_geometry_selection")
    fig=plt.figure(figsize=(WIDTH/72,611/72),facecolor="white")
    w=(W-GAP)/2
    right=L+w+GAP
    rds=[8,12,16,20,24]
    by_key={(c["use_resets"],c["rounds"]):c for c in rig["circuits"]}
    _span(_panel(fig,L,5,w,207,"a","IBM temporal span on 54 jobs"),data)
    _circuit_map(_panel(fig,right,5,w,207,"b","Rigetti detector geometry"),rig,rds,by_key)
    _degradation(_panel(fig,L,220,w,171,"c","Added measurement errors"),rd)
    _soft(_panel(fig,right,220,w,171,"d","Hard and soft readout on Rigetti"),rds,by_key)
    _sweep(_panel(fig,L,399,_SWEEP_WIDTH,207,"e","IBM exploratory sweep"),gs)
    _ibm_transfer_panel(fig,results_dir)
    _save(fig,out_dir,"fig6_experimental_hardware")
