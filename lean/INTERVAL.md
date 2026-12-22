# Theorem 3 in Lean

[`RenewalQEC.Distance.Interval.theorem3`](RenewalQEC/IntervalTheorem.lean) states all the conclusions of [Theorem 3](../manuscript/renewal_qec_manuscript.pdf#page=7) together. [`sharp_cutoff`](RenewalQEC/IntervalCutoff.lean) isolates the interval result. Both are available through `import RenewalQEC`.

## Statement and scope

Fix $K\ge 2$ and $0<p\le 1/(K+17)$. Use the ideal checks of the independent renewal model over $K+1$ rounds. Lean indexes odd distances by $d=2m+1$, with $2m$ edges. The unknown recurrence belongs to an interval $V\subset[0,1)$ containing at least two distinct points. `Set.OrdConnected` permits open, closed and half-open intervals. The endpoints need not belong to $V$.

With $h=1-Kp$, $L=h/p$, $x_c=4/(L+\sqrt{L^2+8L})$ and $v_c=1-(1+x_c)^{-2}$, the result is

$$
D_d(V)=\inf_\delta\sup_{v\in V}\left(\frac{R_v(\delta)}{R_v^*}-1\right)
\longrightarrow 0 \quad\Longleftrightarrow\quad \inf V\ge v_c .
$$

The common decoder may randomize and may depend on the distance. [`Model.floor`](RenewalQEC/IntervalRisk.lean) gives $R_v^*\ge p^d/2$ even at $v=0$. This makes all relative risks well-defined and bounds the supremum at each distance. `Model.paper_penalty` identifies `D` above with the infimum of worst normalized excesses used internally.

Write $b_v=p(1-v)$, $a_v=h-b_v$ and $c_v=pv$. The two bases are $I_v=2\sqrt{a_vp}$ and $E_v=2\sqrt{b_v}(\sqrt{a_v}+\sqrt{c_v})$. [`Model.at_root` and `Model.below_iff`](RenewalQEC/IntervalRoot.lean) prove equality at $v_c$ and $I_v<E_v$ exactly for $v<v_c$ in the open unit interval.

## Why the critical rule works

The decoder uses the logical class Bayes rule at $w=v_c$ for every $v\in[w,1)$. The proof bounds its excess directly.

1. [Class comparison](RenewalQEC/IntervalCharge.lean) bounds the cost of choosing the wrong logical class by a sum of nonnegative terms. For true history masses $a,b$ and positive design masses $c,e$, the key term is $(\sqrt{ae}-\sqrt{bc})^2/\sqrt{ce}$. It vanishes when the odds agree.
2. [`Law.gap_sum` and `Law.relative_transfer`](RenewalQEC/IntervalProduct.lean) sum over both endpoint flips. The sum is exactly $4(M(v,w)^d-E_v^d)$, where $M$ is `Law.tiltSum`. Keeping the difference controls the case $v$ arbitrarily close to $w$.
3. [`Model.linear` and `Model.quadratic`](RenewalQEC/IntervalSlope.lean) give $M(v,w)=I_w-s(v-w)$ with $s>0$ and $0\le M(v,w)-E_v\le C(v-w)^2$. [Power and binomial estimates](RenewalQEC/IntervalPower.lean) control the difference of powers relative to the oracle risk.
4. [`Model.finite_upper`](RenewalQEC/IntervalUpper.lean) proves, for $2^d>K+1$ and every $\varepsilon>0$,

$$
\frac{R_v(\delta_w)}{R_v^*}-1
\le \varepsilon+(1+1/\varepsilon)\frac{C_{K,p}}{\sqrt{m+1}}
\qquad(w\le v<1).
$$

The constant is `prefactor K p`. Fixing a small $\varepsilon$ and then letting $m$ grow proves uniform convergence, including at equality. `Model.sufficiency` works for any nonempty subset of the upper interval.

## The uniform inverse square-root rate

[`uniform_rate`](RenewalQEC/RateTheorem.lean) proves the rate in G.2, step 3. For each fixed $K,p$ as above and every nonempty $V\subseteq[v_c,1)$, [`Model.subset_rate`](RenewalQEC/RateTheorem.lean) gives a finite bound whenever $2^d>K+1$,

$$
0\le D_d(V)\le\sup_{v\in V}\left(\frac{R_v(\delta_{v_c})}{R_v^*}-1\right)
\le \frac{C(K,p)}{\sqrt d}.
$$

The constant `rateConstant K p` is independent of $V$, $v$ and $d$. It may be large for small $p$. The result is an upper rate at fixed $K,p$. It gives no matching lower rate or joint limit as $p$ varies with $d$.

**Keep the likelihood ratio.** For each compared pair with design masses $c,e>0$, [`balanced_cost`](RenewalQEC/IntervalCharge.lean) keeps the weight $\min(\sqrt{c/e},\sqrt{e/c})$ multiplying the square-root gap. It is close to one at a tie and small for disparate masses. Write $B$ for the sum of these weighted gaps over histories and both endpoint shifts. The full logical class comparison gives

$$
R_v(\delta_w)-R_v^*\le \varepsilon R_v^*+(1+1/\varepsilon) B.
$$

**Estimate the weight on independent blocks.** Put $M=M(v,w)$ and $E=E_v$. The [tilted products](RenewalQEC/RateTilt.lean) have one-site masses $f(z)=P_v(z)\sqrt{P_w(jz)/P_w(z)}$ and $f(jz)$ for each endpoint flip $j$. Each sums to $M$, and the sum of their geometric means is $E$. The unweighted gap on a block of $n$ sites sums to $2(M^n-E^n)$.

* [`coin_cap`](RenewalQEC/RateCoin.lean) bounds a binomial row of likelihood ratios uniformly over any positive offset. [`small_ball`](RenewalQEC/RateMixture.lean) extracts an equal contribution $r$ from two atoms at each site and sums over the number of such sites. For $w=v_c$, the atoms $00,11$ and their images in the reverse orientation allow $r=\sqrt{pw}\sqrt{p(1-w)}>0$ uniformly up to $v\uparrow 1$.
* [`two_blocks`](RenewalQEC/RateBlocks.lean) splits the $d$ sites into $m$ and $m+1$. The squared difference of the product square roots is bounded by two terms. In each term one block supplies a squared difference, while the other supplies the weight estimate conditional on the first. [`Law.weighted_gap`](RenewalQEC/RateTilt.lean) concludes $r\sqrt{m+1}\,B\le64M(M^d-E^d)$.

**Normalize by the oracle.** [`Model.power_relative`](RenewalQEC/IntervalUpper.lean) bounds $4\sqrt{m+1}(M^d-E^d)$ by `prefactor K p` times $R_v^*$. Since $M\le I_w$, [`Model.design_gap`](RenewalQEC/RateCritical.lean) gives $(m+1)B\le F R_v^*$ with $F=16 I_w\,\mathrm{prefactor}(K,p)/r$. Taking $\varepsilon=1/\sqrt{m+1}$ gives $C(K,p)=2(1+2F)$. This proves the stated rate by a different route from the general stability estimates (G1) and (G2).

**Away from the cutoff.** For any $v_c<a<1$, [`Model.geometric`](RenewalQEC/RateInterior.lean) gives constants $C>0$ and $0<\rho<1$ such that the excess is at most $C\rho^m$ for all sufficiently large $m$, simultaneously for $w\in[v_c,a]$ and $v\in[a,1)$. [The expansion at low fault rates](RenewalQEC/CutoffExpansion.lean) gives $v_c=4p+O(p^2)$ for fixed $K$ and places the matched Markov recurrence strictly below the cutoff.

## Why a lower endpoint below the cutoff obstructs recovery

1. [`Model.interior` and `Model.alternatives`](RenewalQEC/IntervalMoving.lean) find an interior $v_0\in V\cap(0,v_c)$. For fixed $u>0$, both $v_\pm=v_0\pm u/\sqrt d$ eventually belong to $V$ and satisfy $E_{v_\pm}>I_{v_\pm}$.
2. [Exact counting](RenewalQEC/IntervalTypes.lean) groups endpoint histories by counts $(i,k-i,t,j-t)$ of $00,10,11,01$, where $k+j=d$. [`lower_sum`](RenewalQEC/IntervalConflict.lean) bounds the sum of conflicting normalized margins by eight times the two-law minimax excess. Each record has at most four such representatives. A randomized decision must pay at least the smaller of two opposing margins in the sum of its two excesses.
3. [`Law.oracle_cap`](RenewalQEC/IntervalOracle.lean) bounds $\sqrt{d+1}\,R_v^*\le (32+5K)E_v^d$ for the moving laws. The proof combines [binomial estimates](RenewalQEC/IntervalBinomial.lean), a [telescoping likelihood bound](RenewalQEC/IntervalSlab.lean) and an [overlap sum](RenewalQEC/IntervalOverlap.lean).
4. Evaluate $A=\log(a/b)>0$, $C=\log(c/b)<0$ at $v_0$. The [integer construction](RenewalQEC/IntervalPanel.lean) takes $\sqrt d\le 2t-j\le 5\sqrt d$ and rounds $2i-k$ to within two of $-(C/A)(2t-j)$. For $u=2A+\log 4$, [finite differences of the log odds](RenewalQEC/IntervalOdds.lean) force opposite signs with magnitude at least $\log 4$. [The four-history comparison](RenewalQEC/IntervalMargins.lean) turns this into a bound on the full logical class margins.
5. The central counts satisfy $|k-dq|\le\sqrt d$ with $q=\sqrt a/(\sqrt a+\sqrt c)$. [A variance bound](RenewalQEC/IntervalSplit.lean) and [change of measure](RenewalQEC/IntervalChange.lean) keep a fixed positive share of the tilted mass. [`Window.single`](RenewalQEC/IntervalWindow.lean) and [`Window.total`](RenewalQEC/IntervalSum.lean) sum the normalized margins. [`Model.local_floor` and `Model.necessity`](RenewalQEC/IntervalCutoff.lean) conclude that some real $c>0$ satisfies $D_d(V)\ge c$ for every sufficiently large odd $d$.

The positive liminf uses `ENNReal.ofReal` so it also covers a possible infinite lower limit. The real eventual bound is proved first. The interval hypothesis matters here because the two competing laws move with distance. The [exact two-law dual](RenewalQEC/ConflictDual.lean) separately gives the maximum over mixtures in G.1, including the case with no strict disagreements.

## Other conclusions and verification

[`Model.pair_eq`](RenewalQEC/IntervalTheorem.lean) connects the same minimax functional on $\{p,3/4\}$ to the [two-law theorem](RenewalQEC/DistanceSeparation.lean). [`Distance.recurrence_log_ratio`](RenewalQEC/Transition.lean) gives the pointwise Markov exponent $\log(2\sqrt{hp}/\max\{I_v,E_v\})$ for $0<v<1$. It is strictly positive exactly when $v\ne p/(h+p)$.

From `lean/`, follow the [setup instructions](README.md#quick-verification) and run

```sh
lake build --wfail
python scripts/check_lean_placeholders.py
python scripts/check_axioms.py
python scripts/check_manuscript.py
```

The [axiom ledger](Audit/RenewalQECAxiomAudit.lean) includes both entry points. Supplying the LaTeX checkout path to `check_manuscript.py` also checks source hashes and display locations. See the [Supplement G proof guide](SUPPLEMENT_G.md) for G1–G3, the finite-list theorem and calibration thresholds. The [coverage map](MANUSCRIPT.md#theorem-3-and-supplement-g) records remaining written arguments.
