# Calibration and spatial extent in Lean

The [display inventory](CURRENT.md#equations-and-displays) follows Sections B–D of the [paper](../manuscript/renewal_qec_manuscript.pdf). This guide groups the proofs by dependency. Names below omit the prefix `RenewalQEC.Distance`. The [interval guide](INTERVAL.md) covers the main Theorem 3 and its uniform rate.

## B.3–4. Finite lists

[`SuppG.finite_list`](RenewalQEC/GListFloor.lean) concerns the paper's minimax **relative excess** over all randomized rules. Take odd distance $d=2m+1$, $K\ge 2$, $0<p\le 1/(K+17)$ and a finite subset $V\subset(0,1)$ with at least two elements. Define $B$ by maximizing [`pairBase`](RenewalQEC/GPairBase.lean) over distinct candidates. The theorem gives positive constants independent of distance. For all sufficiently large odd distances,

$$D_d(V)\le C B^d,\qquad B\ge 1\ \Longrightarrow\ c B^d\le D_d(V).$$

Thus $B<1$ gives exponential recovery, $B=1$ gives bounded excess separated from zero, and $B>1$ gives exponential growth. There is no matching lower bound asserted here for $B<1$.

1. [`sharp_at_minimum`](RenewalQEC/GSharp.lean) bounds the product overlap above and below by constant multiples of $Z^d/\sqrt{d+1}$ for distinct positive finite weights at an interior minimizing tilt. The proof uses [centered sums](RenewalQEC/GCentered.lean), a [central slab](RenewalQEC/GSlab.lean) and a [weighted upper estimate](RenewalQEC/GUpper.lean). Discrete scores are allowed. [`Box.oracle_sharp`](RenewalQEC/GSharp.lean) proves the analogous bound for both branches of the oracle with uniform constants on [compact interior sets](RenewalQEC/GCompact.lean).
2. [`finite_rule`](RenewalQEC/GList.lean) chooses a candidate by its best compatible history mass divided by its oracle base to power $d$, then uses that candidate's optimal label. The loss is charged to opposite-label shifts of other candidates. [`list_upper`](RenewalQEC/GListCap.lean) sums these costs.
3. The lower bound keeps a maximizing pair. [`distinct_tilts`](RenewalQEC/GStrict.lean) and the [triple overlap](RenewalQEC/GTriple.lean) control competing histories within each law. Their contributions and the [constant histories](RenewalQEC/GExceptional.lean) are exponentially smaller when $B\ge 1$. The [record-level bound](RenewalQEC/GDebit.lean) handles multiplicities and randomized decisions. This argument also covers the equality case. The paper's entropy argument is also checked separately. [`entropy_bound`](RenewalQEC/GShannon.lean) proves the strict equality criterion for positive finite vectors. [`optimal` and `symmetric`](RenewalQEC/GEntropyTilt.lean) identify the designated scores and bound their geometric mean with either opponent. [`both_laws`](RenewalQEC/GEntropyBoth.lean) proves strict dominance for both laws and both shifts when $B\ge 1$, including $B=1$.

### The two distinct thresholds

For each interior pair, [`strict_Z` and `pair_unique`](RenewalQEC/GPairUnique.lean) give strict convexity in the tilt and uniqueness of the minimizer. [`half_bound`](RenewalQEC/GPairHalf.lean) proves the strict 1.2 estimate at half tilt. [`pair_continuous`](RenewalQEC/GPairContinuity.lean) allows both laws to vary continuously.

With $K=2$, $p=v=0.03$, [`exampleTen`](RenewalQEC/GExampleTen.lean) gives $1.00047009 < B_{v,0.10} < 1.00047010$. [`exampleLarge`](RenewalQEC/GExampleLarge.lean) gives $0.81062 < B_{v,0.75} < 0.81064$. [`exampleLow`](RenewalQEC/GExampleLow.lean) and [`exampleHigh`](RenewalQEC/GExampleHigh.lean) certify opposite signs for $B-1$ at the ends of $(0.11461390630,0.11461390631)$. [`crossing`](RenewalQEC/GExampleCrossing.lean) puts a root inside that interval and proves it exceeds the interval cutoff, whose value is in $(0.1103479,0.1103480)$. Existence here does not imply uniqueness as a function of $w$.

These checks use a positive rational probability vector for each case. [Taylor bounds](RenewalQEC/GPreciseExp.lean) enclose the atom scores with log tolerance $5\cdot10^{-14}$, using [square-root bounds](RenewalQEC/GPreciseBoxes.lean) on the oracle constants. The [lower test](RenewalQEC/GPreciseTest.lean) bounds the two mean scores and therefore all tilts. The upper test uses a single rational tilt. The numerical search for these witnesses is outside the proof.

## B.5. Uniform stability

[`Interval.Model.G1` and `Interval.Model.G2`](RenewalQEC/GStability.lean) use the same restrictions on $K,p$. On any compact $J\subset(0,1)$, G1 bounds the excess of the class MAP rule designed at $w$ under truth $v$, uniformly for $v,w\in J$ and sufficiently large odd $d$. With $\Delta=v-w$, the bound is

$$C e^{C d\Delta^2}\big(\sqrt d\,|\Delta|+d\Delta^2\big).$$

The proof needs no distance-dependent remainder. It bounds [both likelihood directions](RenewalQEC/GQuadratic.lean) and [the decision loss](RenewalQEC/GOne.lean). [G2](RenewalQEC/GTwo.lean) bounds the tilted truncated exponential moment, including the sum of absolute centered count fluctuations divided by $\sqrt d$, by $C/\sqrt d$. Its sample length is any positive integer, separate from the odd code size used to define the law. The estimate splits the sample into two parts, using concentration in one and [first absolute moments](RenewalQEC/GCounts.lean) in the other. The following additional lemmas verify the intermediate estimates in the text.

* [`Model.slab_tail`](RenewalQEC/GSlabPhysical.lean) proves $\Pr(S_w\in[b,b+1],U>r)\le C\exp(-r^2/1024)/\sqrt d$ for every real $b$, $r\ge0$ and $d>0$, uniformly on compact interior parameter sets. [`two_halves`](RenewalQEC/GSlabTail.lean) combines a bounded exponential moment of count deviations on one block with the shifted kernel estimate on the independent block.
* [`mean_exact`](RenewalQEC/GMeanGap.lean) calculates the log ratio against each remaining translate. [`gap_floor`](RenewalQEC/GLocalGap.lean) gives $\log(4)/6$ as a uniform lower bound. [`l1_change`](RenewalQEC/GNuChange.lean) controls the change of measure. The [centered count identity](RenewalQEC/GScoreCount.lean) and [`uniform_perturbation`](RenewalQEC/GScorePerturb.lean) give $|S_v-S_w|\le C(\sqrt d\,|\Delta|U+d\Delta^2)$.
* [`both_products`](RenewalQEC/GSmallWords.lean) bounds both remaining histories under both laws by the designated mass times $\exp(-d\log(4)/12)$ in a specified frequency neighborhood for sufficiently close parameters. [`disagreement`](RenewalQEC/GLocalDecision.lean) applies this to the actual two-class table on a nonconstant endpoint record. [`outside_cost`](RenewalQEC/GOutsideSlab.lean) gives exponential suppression on each translated unit interval outside the neighborhood. The direct G1 proof above is independent of this decomposition.

### C.1. A narrow interval separates finite lists from the continuum

For $K=2$, $p=0.03$ and $J=[0.0004999,0.0005001]$, [`Narrow.finite_sets` and `Narrow.constant_order`](RenewalQEC/GNarrowInterval.lean) concern the actual relative minimax excess $D_d$ for odd distances. Every fixed nonempty finite subset of $J$ admits exponentially vanishing excess. On the entire interval the excess is bounded above and away from zero for all sufficiently large distances.

* [Rational bounds on exponentials](RenewalQEC/GNarrowExp.lean) certify the logarithms and tilted weights. The [second derivative estimate](RenewalQEC/GNarrowCurvature.lean) keeps the cancellation of the squared score before bounding the terms, giving $F_v''(w)\le -10.76$ over the full square. The [diagonal identities](RenewalQEC/GNarrowDiagonal.lean) and [mean value theorem](RenewalQEC/GNarrowPair.lean) give $B_{vw}\le F_v(w)\le 1-5.38(w-v)^2$. These strengthen the displayed constants without trusting the numerical script.
* The [uniform overlap bound](RenewalQEC/GNarrowFamily.lean) allows the tilt to vary with the pair and controls both logical shifts. A [single rule](RenewalQEC/GNarrowMenu.lean) keeps risk bounded on an equally spaced grid with $\lceil\sqrt d\rceil$ cells. The Gaussian sum is bounded at each node by a geometric series. [Interpolation](RenewalQEC/GNarrowInterp.lean) applies separately to the product weights of erroneous histories and then sums them for the fixed syndrome rule. This gives the bound between grid points without giving the decoder access to the histories. The constants are conservative and only establish the asymptotic order.
* The interval lower bound uses `Model.local_floor` at $v=0.0005$. A singleton uses its own Bayes decoder. The constants in the exponential upper bound for larger lists may depend on the list.

## C.2–3. Independent calibration

[`Model.probe_split`](RenewalQEC/GProbeSplit.lean) gives a finite-sample bound for the same fitted decoder at every parameter in the compact set. It uses an estimate minimizing distance from the sample mean in probe-probability space. With $L$ the inverse error constant and $C$ the stability constant, the conditions are $L\sqrt{d/N}\le 1$ and $CL^2d/N\le 1/32$ for sufficiently large $d$. For any split at $s\ge0$, [`tail_mgf`](RenewalQEC/GDeviation.lean) bounds the large-error probability by $2\exp(-Ns^2/(32L^2))$. [`weighted_moments` and `far_cost`](RenewalQEC/GWeightedMoment.lean) control the weighted moments of orders zero through two and the contribution beyond $s$. [`ordinary_cost`](RenewalQEC/GOrdinaryCost.lean) bounds the contribution of any subset, including the full sample space, by $65CL\exp(1)\sqrt{d/N}$. This uses the global G1 bound and implies the stated order in M3005.

[`paid` and `cost`](RenewalQEC/GCalibration.lean) let the calibration outcome select an arbitrary randomized decision rule on the entire deployment syndrome. The deployment record is independent of calibration conditional on the common parameter. Assume a compact nondegenerate interval $J\subset(0,1)$ with its lower end strictly below the cutoff.

| Independent observation | Necessary and sufficient for uniform relative excess to vanish |
| --- | --- |
| $N_d$ lag-$K$ probes | [`Model.probe_iff`](RenewalQEC/GProbe.lean) gives $N_d/d\to\infty$. |
| $N_d$ full-width syndrome records of length $K+1$ | [`Model.records_iff`](RenewalQEC/GRecordBudget.lean) gives $N_d\to\infty$. |
| Complete calibration fault words for those records | The second equivalence in `Model.records_iff` gives the same condition. |

The [estimator](RenewalQEC/GEstimator.lean) combines G1 with a [quadratic exponential moment](RenewalQEC/GSubgaussian.lean). The [converse](RenewalQEC/GConverse.lean) uses [product affinity](RenewalQEC/GAffinity.lean) and the [moving pair](RenewalQEC/IntervalCutoff.lean). Each complete syndrome record [provides $m$ independent probes](RenewalQEC/GRecords.lean) on disjoint edges. A [common side law](RenewalQEC/GCalibration.lean) leaves minimax excess exactly unchanged by averaging the rules. This last argument requires the side law to be independent of deployment. It does not apply to overlapping windows.

### C.4. One versus two extra records

[`OneRecord.one_record`](RenewalQEC/GOneBudget.lean) proves an eventual excess of at least $c\exp(0.00006d)$ for some $c>0$ with zero or one record, for **every** subset of $(0,1)$ containing $0.03$ and $0.10$, with $K=2$ and $p=0.03$. The one-record bound holds even with the full calibration faults revealed.

* A [rational four-atom distribution](RenewalQEC/GCertificate.lean) supplies lower log scores for the two opposed normalized deployment laws. A Taylor remainder bound checks the exponentials. Both score means are at least $0.00046$, so [every deployment tilt](RenewalQEC/GEntropy.lean) has moment at least $\exp(0.00046)$. The finite-list theorem gives the uncalibrated lower bound.
* On the [calibration alphabet](RenewalQEC/GReference.lean), use the physical source at $v=0.059$ as a common law. Both mean scores are at least $-0.00036$. A [second-moment bound](RenewalQEC/GProductFloor.lean) gives overlap at least $\tfrac12\exp(-0.0004d)$ eventually. The product of this overlap and the deployment conflict bounds the calibrated minimax excess from below up to a constant factor.

This gives a short proof of the strict sign. The following joint argument also certifies the paper's sharper lower bound.

[`Paired.enclosure`](RenewalQEC/GPairedRate.lean) gives $1.00012344 < B^{[1]} < 1.00012347$ with an interior minimizer. [`Paired.split`](RenewalQEC/GPaired.lean) identifies this base with the minimum of the product of the deployment and calibration moments. [`Paired.all_tilts` and `test_value`](RenewalQEC/GPairedValue.lean) use rational weights on four deployment letters and five calibration letters. The two weighted mean log scores give a common lower bound for every tilt. The upper estimate evaluates at the paper's $t=0.5023158856$. Every proposed score is checked by real inequalities with rational Taylor bounds.

[`Paired.one_record_rate`](RenewalQEC/GPairedLower.lean) proves $1+D_d^{[1]}\ge c(B^{[1]})^d$ and the analogous inequalities with the full calibration history and with zero calibration. The argument includes every randomized policy. [The two injective maps](RenewalQEC/GPairedMap.lean) keep the calibration history fixed and toggle the deployment history. The two records seen by the policy agree and the correct labels differ. The sum of the conditional error probabilities is one. [Oracle normalization](RenewalQEC/GPairedCharge.lean) cancels the inverse square-root prefactor in the paired overlap. This certifies the stated lower bound. It does not identify the optimal exponent for a decoder trained on one record.

For $K=2$, $p=0.03$ and $v,w\in[0.03,0.10]$, [G3](RenewalQEC/GThree.lean) proves the half-tilt inequality with coefficient $0.03p/4$. It uses [analytic bounds](RenewalQEC/GCoordinates.lean) on the whole interval. [`exact_F` and `exact_ratio`](RenewalQEC/GExactCoordinates.lean) retain both unrounded radicals. [`increasing_factor` and `factor_bound`](RenewalQEC/GSharpSlope.lean) prove strict increase on $[0,1/3]$ and an endpoint value below $1.94$. [All eight shifts](RenewalQEC/GTranslate.lean) of a site word are controlled. [`syndrome_cap`](RenewalQEC/GSyndrome.lean) bounds the affinity of one observed record by $8\rho^d$. Independence squares the bound for two records.

Combining the [weighted decision inequality](RenewalQEC/GWeighted.lean) with G3, [`TwoRecords.pair_budget`](RenewalQEC/GTwoBudget.lean) gives

$$D_d^{[2]}(\{v,w\})\le C\sqrt{d+1}\,\exp(-0.000225\,d(v-w)^2).$$

[`pair_exponential`](RenewalQEC/GTwoBudget.lean) gives eventual geometric decay for any **fixed distinct pair**, including the paper's endpoints. As the pair approaches the diagonal the displayed decay rate goes to zero. Together these results prove [the endpoint threshold](RenewalQEC/GOneBudget.lean).

### The full interval

[`interval_threshold`](RenewalQEC/GRecordExponent.lean) proves the same threshold of two records for matching the error exponent on $J=[0.03,0.10]$. In fact [`interval_exponent`](RenewalQEC/GRecordExponent.lean) gives zero log rate for every nonempty subset of $J$ at budget two. The bound uses one finite cover for each target exponent.

1. [`choose_rule`](RenewalQEC/GMenuRule.lean) selects a candidate by its weighted history score. For each true candidate, the excess of this rule is bounded by the sum of the excesses of the corresponding pair rules. By G3, the cost on any fixed menu is at most linear in distance.
2. [`pay_ratio`](RenewalQEC/GGrid.lean) controls a change of recurrence by less than $a/100$. The two calibration records, deployment and inverse oracle risk together cost a factor of at most $\exp(4ad)$ on one plus the excess.
3. Given $\epsilon>0$, take $a=\epsilon/5$ and cover $J$ at that resolution. The linear cost of the fixed menu is eventually absorbed by $\exp(ad)$. Thus $1+D_d^{[2]}\le\exp(\epsilon d)$ eventually. The menu size can depend on $\epsilon$.

[`fixed_budget`](RenewalQEC/GRecordExponent.lean) shows that every fixed budget $k\ge2$ gives exponential recovery on the endpoints, but a positive lower bound on excess and zero log rate on the interval.

[`constant_order`](RenewalQEC/GConstant.lean) sharpens this to $c_k\le D_d^{[k]}(J)\le C$ for all sufficiently large odd $d$. Here $K=2$, $p=0.03$ and $J=[0.03,0.10]$. The upper constant works for every $k\ge2$ since additional records may be ignored. The positive lower constant can depend on $k$. The proof does not bound excess away from zero for growing budgets.

1. The [shifted concentration estimate](RenewalQEC/GOffset.lean) and [uniform half tilt](RenewalQEC/GUniformHalf.lean) give the $1/\sqrt{d+1}$ factor for weighted product overlaps uniformly in the calibration weights. [Weighted minima](RenewalQEC/GWeightedMin.lean) and [the two shifts](RenewalQEC/GHalfFamily.lean) let [the oracle prefactor cancel it](RenewalQEC/GSharpPoint.lean).
2. The [simultaneous rule](RenewalQEC/GSharpMenu.lean) pays a sum of terms bounded by $A\exp(-0.000225d(v-w)^2)$. On a [mesh](RenewalQEC/GMesh.lean) of $\lceil\sqrt d\rceil$ subintervals the sum is bounded independently of $d$.
3. For an off-grid parameter, [supporting inequalities](RenewalQEC/GTangents.lean) apply jointly to three histories and the normalization by the active affinity. The sign of the combined slope selects an adjacent endpoint for each hidden triple. [Summing both endpoint costs](RenewalQEC/GInterpolate.lean) bounds the very same syndrome rule throughout the interval. The interpolation cost $\exp(6000)$ suffices for the order result and is too large to give a useful practical performance estimate.

## D.2. Line moments with two readout stages

[`Line.joint`](RenewalQEC/GLineRecord.lean) is the sum over hidden site masks of the product of the measured site laws and the noisy two-bit edge factors. A `Record n` has $n+1$ effective terminal bits and $n$ observed edge masks. For concatenation [`Line.F`](RenewalQEC/GLine.lean) adds one independent uniform two-bit observation at the first site. [`F_augment` and `H_joint`](RenewalQEC/GLineRecord.lean) prove that this divides each likelihood by four and leaves the moment unchanged after summation. [`test_joint`](RenewalQEC/GLineOverlap.lean) gives the same equality for arbitrary weighted overlaps.

The assumptions are $0<v,w<1$, $0<q\le1/2$ and $0\le r<1$, with center probability $0.03$. Thus the reference line at $r=0$ is included. The first factor of the second block is the only one replaced at a join. [`piece`](RenewalQEC/GLineJoin.lean), [`F_cut`](RenewalQEC/GLineCut.lean) and [`H_cut`](RenewalQEC/GLineMoment.lean) bound the change of both likelihood and moment by the factors $4q^2$ and $4(1-q)^2$. The [two-sided additive defect lemma](RenewalQEC/GAlmostAdd.lean) applies subadditivity to both signs of the log moment. For every $k\ge1$,
$$
\frac{\log H_k(t)+\log(4q^2)}k \le \log L(t)
\le \frac{\log H_k(t)+\log(4(1-q)^2)}k.
$$
[`slope_limit`](RenewalQEC/GLineLimit.lean) gives the log limit and this enclosure. [`joint_limit`](RenewalQEC/GLineOverlap.lean) gives the root limit on the exact observation space. These bounds establish existence without certifying the numerical grids.

[`line_uniform`](RenewalQEC/GLineRegular.lean) proves uniform convergence in tilt. Continuity, convexity and same-law optimality at one half follow. For real $b,c$, [`line_overlap` and `test_power`](RenewalQEC/GLineRate.lean) give the log and root limits of $\sum\min(e^{-nb}F_v,e^{-nc}F_w\circ\mathrm{flip})$. The log rate is $\min_t[\log L(t)-tb-(1-t)c]$.

[`test_cut`](RenewalQEC/GLineTest.lean) gives a lower bound for the test of two successive blocks. The weighted log overlap then has a limit by [one-sided subadditivity](RenewalQEC/GTestLimit.lean). For each block size $k$, [`repeat_test`](RenewalQEC/GLineRepeat.lean) pays $4q^2$ per copy to compare actual observations with a product experiment. [`copies_lower`](RenewalQEC/GTestFloor.lean) bounds the product loss by a fixed score radius times the square root of the number of copies. Letting that number grow and then sending $k$ to infinity identifies the limit. This argument also covers $r=0$ and endpoint tilt minimizers.

[`source_rows` and `joint_one`](RenewalQEC/GLineRows.lean) verify the three masks and normalization. [`lifts_flip`](RenewalQEC/GLineDecision.lean) pairs the two complementary lifts of each syndrome. The same-law test has exactly twice the Bayes risk. [`changing_test`](RenewalQEC/GLineShift.lean) handles convergent log weights per site, so [`U_limit`](RenewalQEC/GLineOracle.lean) uses actual oracle denominators at each distance.

[`base_at` and `line_result`](RenewalQEC/GLineResult.lean) prove the minimum and all three claims of M3087. The index $n$ counts edges, so distance is $n+1$. The limsup conclusion is stated as an eventual bound for each strict upper target. [`decay`](RenewalQEC/GLineResult.lean) gives an exponential upper bound when $B<1$, and [`growth`](RenewalQEC/GLineGrowth.lean) gives an exponential lower bound for every base strictly between one and $B$.

[`family_uniform`](RenewalQEC/GLineContinuity.lean) only needs a positive lower bound on $q$ over the parameter family. [`B_continuous`](RenewalQEC/GLineCrossing.lean) includes $r=0$. At $r=0.008$, continuity gives a crossing in $(0.002,0.008)$ by [the verified growth and decay bounds](RenewalQEC/GTiltResult.lean). The two decay signs in M3064 have [independent proofs](RenewalQEC/GReadResult.lean).

### From finite row tests to the limiting comparisons

[`line_from_rows` and `square_from_rows`](RenewalQEC/GGridCrossings.lean) reduce the two examples to **six finite certificate obligations**. The original exact-interpolation route is formalized as an implication. The independent one-sided witnesses below prove the physical conclusions. No script output, floating-point assumption or external numerical solver is introduced as an axiom.

1. [`start_sum`](RenewalQEC/GForwardStart.lean) gives the physical moment at length $n+1$ as the sum of two orientations of the exact [forward recursion](RenewalQEC/GForwardMoment.lean) at horizon $n$. `unitRow` has ones precisely on positive coordinates. This includes the $r=0$ case with a missing coordinate. [`horizon`](RenewalQEC/GGridHorizon.lean) gives upper and lower exponential bounds uniform in $n$.
2. A [`Mesh`](RenewalQEC/GGridMesh.lean) supplies normalized forward vectors, positive scales, nonnegative weights and a destination for each symbol and interpolation choice. For `Ordinary` the weighted vectors recover the exact updates after rescaling. For `Powered` the weighted **products** of the two square-root coordinates recover the corresponding products for every pair of coordinates. Independently interpolating the two vectors suffices for this identity. A physical row vector may have zero entries. The proof uses both orientations. An implementation identifying symmetric nodes must supply their two orientations or prove a lifting argument.
3. [`interpolate_lower`](RenewalQEC/GGridLower.lean) applies Hölder to a common finite mixture at every tilt. [`interpolate_upper`](RenewalQEC/GGridNorm.lean) writes the half-tilt moment for one observed future as the Euclidean norm of an array indexed by pairs of hidden paths, then applies the triangle inequality. [`lower_walk` and `upper_walk`](RenewalQEC/GGridIterate.lean) iterate these comparisons on the exact functions. [`lower_limit` and `upper_limit`](RenewalQEC/GGridTransfer.lean) pass to the physical rate.
4. The [grid rate](RenewalQEC/GGridRate.lean) is the infimum of $a\ge0$ for which every row sum of every power $n$ is at most $C a^n$ for one finite positive $C$. [`row_bounds`](RenewalQEC/GGridTest.lean) proves both row-ratio tests. [`norm_blend`](RenewalQEC/GGridConvex.lean) proves log convexity for a fixed lower graph normalized by fixed upper bounds on the self comparisons. [`noisy_secant`](RenewalQEC/GOppositeSecant.lean) gives the exact lower bound $1.00017837$ from the three quoted intervals for that one graph.
5. [`Decays`](RenewalQEC/GGridRows.lean) requires two self lower certificates and a cross upper certificate. [`Samples`](RenewalQEC/GGridGrowth.lean) requires two self upper certificates and three tests on one lower graph. For D.2 the lower tests are at $256t=131,132,133$. For D.3–D.6 the tested values are $129,130,131$. Each row test permits its own positive vector.

### Exact identities and conditional error budget

[`Integer.update_eq`](RenewalQEC/GIntegerEntry.lean) identifies the physical forward vector on the three supported masks with the integer update divided by $100000 R Q^2 n^4$ for the noisy terminal channel. [`Integer.reported`](RenewalQEC/GIntegerScale.lean) checks the 64-bit denominator condition in all three reported noisy-terminal cases. The general bounds include the wide products for choosing a cell.

[Ordinary and rationalized fractions](RenewalQEC/GCellWeights.lean) reproduce the normalized coordinate or its square root. The [corner product](RenewalQEC/GCorner.lean) and [`Cell`](RenewalQEC/GCornerMesh.lean) give the two mesh identities from per-coordinate conditions. A destination with weight zero can be arbitrary. [`eight`](RenewalQEC/GDyadic.lean) verifies the exact dyadic power recurrence for $0\le m<256$.

[`Rounded`](RenewalQEC/GRowRounding.lean) is a hypothesis on the operations, with unit $2^{-51}$ in log error. The model assumes nonnegative outputs and exact zeros. For the operations in this model, [the dyadic recurrence](RenewalQEC/GRoundedPower.lean) costs at most six units including the initial divisions. [The interpolation bounds](RenewalQEC/GRoundedCell.lean) allow twenty units per fraction with exact small integer factors. [`coefficient_error` and `graph_padded`](RenewalQEC/GRoundedRows.lean) prove a bound of ninety units for the product and the graph implication of outward row bounds. The more conservative allowance of 600 units for a coefficient gives 730 units for a row of up to 128 terms, including division by the represented test value. The padding comparison is in exact reals.

The scripts in [experiments/transition](../experiments/transition/README.md) give a separate numerical calculation. The results above do not establish a correspondence with compiled C or NumPy, normal-range evaluation, rounded final padding, or the concrete test vectors, destinations and inequalities for every row. Those obligations are separate from the implications proved in Lean.

### Which raw bounds still need verification

[`readout_signs` and `localized_signs`](RenewalQEC/GRawCrossings.lean) take six collections of unnormalized row bounds. The following table specifies the four [decay tests](RenewalQEC/GRawTargets.lean). The first two numbers in each row are lower bounds for the two self comparisons. The third is an upper bound for the cross comparison. The required inequalities apply to **every** row of the corresponding mesh for a positive test vector. All tests use $v=0.03$.

| Input | $w$ | $q$ | $r$ | Grid order used by script | Self $v$ | Self $w$ | Cross |
|---|---:|---:|---:|---:|---:|---:|---:|
| `readoutOne` | .50 | .001 | .008 | 14 | .3821139761 | .3442105291 | .3621234050 |
| `readoutTwo` | .50 | .002 | .008 | 19 | .3862404132 | .3500042835 | .3676484865 |
| `perfectOne` | .30 | .001 | 0 | 18 | .3533267692 | .3418459539 | .3472469991 |
| `perfectEight` | .75 | .008 | 0 | 10 | .3881719322 | .3445394001 | .3613096751 |

For growth the two self comparisons are upper bounds. The cross tests must share the same ordinary mesh at three tilts, each with its own test vector. Here $q=0.008$.

| Input | $w$ | $r$ | Grid order | Self $v$ | Self $w$ | $256t$ | Raw cross interval |
|---|---:|---:|---:|---:|---:|---:|---|
| `readoutGrowth` | .50 | .008 | 17 | .4069115078 | .3708753650 | 131 | [.3890817207, .3890817226] |
| | | | | | | 132 | [.3891655825, .3891655844] |
| | | | | | | 133 | [.3893102573, .3893102591] |
| `perfectGrowth` | .30 | 0 | 24 | .3888708663 | .3725087236 | 129 | [.3808447988, .3808447997] |
| | | | | | | 130 | [.3808731882, .3808731891] |
| | | | | | | 131 | [.3809630363, .3809630373] |

[`normalized`](RenewalQEC/GRawRatios.lean) compares 256th powers, eliminating final floating point operations from the normalization proof. The rational targets were chosen by widening the raw outputs of `check_readout.py` and `noisy_bounds.make`. The grid orders describe that calculation. Lean accepts any witnesses meeting the specified inequalities. The exact-interpolation witnesses for these six inputs remain separate from the one-sided certificates below. All six physical signs now have independent integer proofs.

[`Fold.expand`](RenewalQEC/GFold.lean) restores both orientations from even and odd rows when the laws agree and $t=1/2$. [`Fold.low` and `Fold.high`](RenewalQEC/GFoldTransfer.lean) check the permutation of the inputs, output coordinates, weights and starts. [`initial_active` and `forward_pos`](RenewalQEC/GGridSupport.lean) characterize support, including the missing even coordinate at perfect terminal readout. [`exact_update`](RenewalQEC/GIdealEntry.lean) identifies the perfect-terminal numerator and verifies the scale bounds.

### Fixed grid orders and reachable rows

[`Lattice.grid`](RenewalQEC/GLatticeMesh.lean) constructs the finite meshes at any positive order. Each [side of a node](RenewalQEC/GLatticeNode.lean) has three integer coordinates between zero and $n$, at least one equal to $n$, and exactly zero in an inactive position. Nodes store the two candidates in fixed law order and keep the current bit. Shared chart faces represent the same point. The two starts are the all-ones rows on the active coordinates.

[`decompose`](RenewalQEC/GLatticeSplit.lean) divides a forward vector by its positive maximum and constructs a [product distribution](RenewalQEC/GLatticeProduct.lean) on [adjacent grid points](RenewalQEC/GLatticeAxis.lean). [`axis`](RenewalQEC/GLatticeInterp.lean) pins both endpoints so every child is valid even on a zero-weight branch. [`grid_ordinary`](RenewalQEC/GLatticeMesh.lean) and [`grid_powered`](RenewalQEC/GLatticeRoot.lean) then establish both interpolation identities. Lean uses finite real choices for cell selection. This construction does not assume the outputs of a floating point implementation.

[`reach_min`](RenewalQEC/GGridReach.lean) gives the smallest subset containing both starts and closed under nonzero interpolation weights. [Restriction to that set](RenewalQEC/GGridRestrict.lean) preserves both identities and the weighted action on every retained row. [`Lattice.samples`](RenewalQEC/GLatticeTests.lean) uses one such subset at all three sample tilts. [`Lattice.readout_signs` and `Lattice.localized_signs`](RenewalQEC/GLatticeCrossings.lean) specialize the construction to the six orders in the tables. Their remaining inputs are positive test vectors satisfying the specified row inequalities on the reachable states. The integer proofs below bypass those particular vectors and graphs.

### Checked initial rows

[`power_bounds`](RenewalQEC/GCheckPower.lean) checks a proposed lower and upper integer bound for a dyadic power product by cross multiplication and 256th powers. [`step_bounds`](RenewalQEC/GCheckRow.lean) propagates scaled bounds through a complete weighted sum. [`noisy_scale` and `ideal_scale`](RenewalQEC/GCheckMax.lean) identify the physical normalizers directly from integer updates. [`ordinary_frac` and `root_frac`](RenewalQEC/GCheckFraction.lean) check both sorts of interpolation by integer inequalities. The [axis calculation](RenewalQEC/GCheckAxis.lean) and [index calculation](RenewalQEC/GCheckIndex.lean) recover the expected grid index for an interior coordinate.

As an end-to-end verifier test, take $v=w=0.03$, $q=0.001$, $r=0.008$, $n=14$ and $t=1/2$. Lean checks the full action on either all-ones starting state $i$ for two input vectors. With $z=1$, [`first_row`](RenewalQEC/GCheckStart.lean) encloses $(Gz)_i$ in $[1.0985589168524856,1.0985589168524864]$. With $z$ equal to one plus the index of the third mask in the left vector, [`marginal_bound`](RenewalQEC/GCheckMarginal.lean) checks all eight symbol-specific means. [`ordinary_demo` and `powered_demo`](RenewalQEC/GCheckDemo.lean) enclose the two row sums near $7.46849550106319$ and $7.55822504322709$, respectively. The checked intervals have width below $10^{-14}$. The varying vector tests the interpolation weights as well as the normalizers. These tests are limited to the two starts and these particular vectors. They do not bound the radius of the full mesh.

### Separate tables and one-sided moment tests

[`GFactor`](RenewalQEC/GFactor.lean) and [`GFactorPairs`](RenewalQEC/GFactorPairs.lean) build the two-vector interpolation from single-vector tables and prove closure on the opposite terminal bits. At half tilt this yields a simpler certificate with rational weights. For one site update $u$ and proposed successors $x_j$ with nonnegative weights $a_j$, check each component $k$ separately. The lower test is $(\sum_j a_j)(\sum_j a_j x_{jk})\le u_k$. The upper test is $u_k\le(\sum_j a_j\sqrt{x_{jk}})^2$. The weights incorporate the square root of the normalizer, so they need not sum to one.

[`below`](RenewalQEC/GFactorLoose.lean) and [`above`](RenewalQEC/GFactorUpper.lean) justify the tests, including zero components. Each paired row uses products of the two weights, with opposite terminal bits and identical early symbols. [`lower_rate` and `upper_rate`](RenewalQEC/GFactorLimit.lean) transfer row inequalities on all such pairs to the physical line rate. The lower test uses a bounded vector positive somewhere. The upper test uses a vector bounded below by four. These are sufficient conditions for proving a rate bound independently of any floating-point implementation.

### The order-10 localized sign

[`localized_eight`](RenewalQEC/GTenResult.lean) proves $e^{\gamma}<0.98801$ at $p_b=10^{-16}$, $r=10^{-20}$, $q=0.008$, $v=0.03$, $w=0.75$. This statement has **no numerical hypothesis**. The line used for comparison has perfect terminal readout. Its bounds at $t=1/2$ are as follows.

| Line | Checked bound | Paired rows |
|---|---:|---:|
| [First same-law rate](RenewalQEC/GTenLeft.lean) | $\ge 0.388171932673$ | 6,848 |
| [Second same-law rate](RenewalQEC/GTenRight.lean) | $\ge 0.344539400603$ | 7,562 |
| [Cross-law rate](RenewalQEC/GTenCross.lean) | $\le 0.361309674638$ | 7,250 |

[`covers`](RenewalQEC/GCertData.lean) checks the states, supports, starts and destinations. [`minor` and `major`](RenewalQEC/GCertSide.lean) check integer moment inequalities for each physical symbol. [`pair_eq`](RenewalQEC/GCertPair.lean) identifies the integer sum with the physical action after rescaling. [`lower` and `upper`](RenewalQEC/GCertRate.lean) convert all paired row tests to rate inequalities. The normalized line bound is $<0.988$. [`high_recurrence`](RenewalQEC/GCertTransfer.lean) then uses P11. [`remaining`](RenewalQEC/GTenResult.lean) states exactly which two other line inequalities would suffice for both crossings.

From `lean/`, run `lake build --wfail RenewalQEC.GTenResult`. The integer literals are part of the checked sources. Lean uses `decide +kernel` for the Boolean tests. No external calculation is trusted. To regenerate candidate witnesses, run `python scripts/line_witness.py` with NumPy and SciPy. The script overwrites the three data modules. It uses sparse iteration to propose test vectors and packs consecutive integers in little-endian order. The denominators of the transition weights and lower test vectors are $10^{12}$ and $10^{14}$. Slightly different proposals can require adjusting the last digits of the stated bounds before rebuilding. The numerical code and its particular interpolation graph are outside the proof.

### Adaptive certificates for the other three decay signs

The same checker accepts irregularly spaced integer points. The [generator](scripts/adaptive_witness.py) adds points near updates with high interpolation error, using left and right iterates to prioritize them. It recomputes simplexes on each face and proposes rational weights. The proof needs no assumption about the triangulation, probability estimates, convergence of iteration, or numerical accuracy. It checks the actual integers.

| Line parameters $(w,q,r)$ with $v=0.03$ | First rate ≥ | Second rate ≥ | Cross rate ≤ | Paired rows | Verified conclusion |
|---|---:|---:|---:|---:|---|
| $(0.30,0.001,0)$ | 0.353368047181 | 0.341850392479 | 0.347195672005 | 5,358 | [Half ratio below 0.99917 and square base below 0.99931](RenewalQEC/GOneResult.lean) |
| $(0.50,0.001,0.008)$ | 0.382078344307 | 0.344157039480 | 0.362030050100 | 5,508 | [Line base below 0.99851](RenewalQEC/GReadResult.lean) |
| $(0.50,0.002,0.008)$ | 0.386232773842 | 0.349977825730 | 0.367622621786 | 13,628 | [Line base below 0.99993](RenewalQEC/GReadResult.lean) |

The square uses the same perturbative background as the order-10 example. The other two cases refer to the noisy line itself. Run `lake build --wfail RenewalQEC.GReadResult` from `lean/` to check all four signs, or `python scripts/adaptive_witness.py` to regenerate the nine adaptive data files. The three rate bounds in each row are at half tilt. They suffice for the stated upper bounds on the minima. The growth direction requires a lower bound valid for every tilt. [`via_growth`](RenewalQEC/GOneResult.lean) and [`via_noisy_growth`](RenewalQEC/GReadResult.lean) isolate these two inputs, discharged below.

### Uniform growth and end-to-end statements

[`line_signs`, `square_signs`, `line_risks` and `square_risks`](RenewalQEC/GTiltResult.lean) have no numerical premises. For the noisy line they give a crossing for $q\in(0.002,0.008)$. For the localized square they give a crossing for $q\in(0.001,0.008)$ at $w=0.30$ and a crossing for $w\in(0.30,0.75)$ at $q=0.008$. These are existence results. No uniqueness or monotonicity is assumed. The risk statements apply eventually and give no explicit starting distance.

The main step for growth is keeping **one graph fixed** while the tilt varies. Given a lower table with rounded weights $a_j$ and positive sum $s$, [`normTable`](RenewalQEC/GTiltTable.lean) takes probabilities $a_j/s$ and normalizer $s^2$. [`comparison`](RenewalQEC/GTiltPair.lean) proves the paired mean is dominated by the actual forward vector on each side. [`normalized`](RenewalQEC/GTiltMesh.lean) transfers the comparison to the limit for every tilt. [`conclude`](RenewalQEC/GTiltGrowth.lean) then applies the opposite-secant argument to this graph.

For each side the tilted coefficient is $a_j s^{2t-1}$, with $1-t$ replacing $t$ on the right. [`bracket`](RenewalQEC/GTiltScale.lean) checks the factor by raising to the 256th power. [`enclose`](RenewalQEC/GTiltEnclose.lean) uses denominators $10^{10}$ and $10^{10}-10$ and the same integer numerator for both bounds. [`raw`](RenewalQEC/GTiltCheck.lean) checks positive test vectors and every row in both orientations.

| Adaptive lower graph | $256t$ | Normalized radius interval | Paired rows per tilt |
|---|---:|---:|---:|
| [Perfect terminal](RenewalQEC/GIdealGrowth.lean) | 129 | [1.00050711, 1.00050714] | 5,334 |
| Perfect terminal | 130 | [1.00040989, 1.00040992] | 5,334 |
| Perfect terminal | 131 | [1.00047348, 1.00047351] | 5,334 |
| [Noisy terminal](RenewalQEC/GLateGrowth.lean) | 131 | [1.00058750, 1.00058753] | 6,048 |
| Noisy terminal | 132 | [1.00043691, 1.00043695] | 6,048 |
| Noisy terminal | 133 | [1.00044212, 1.00044216] | 6,048 |

Both use $q=0.008$ and $v=0.03$. For $w=0.30,r=0$ the self upper bounds are $0.388854179270$ and $0.372507101355$. For $w=0.50,r=0.008$ they are $0.406829693253$ and $0.370873368912$. The secants prove the required strict lower bounds $1.00028$ and $1.00017$ on the physical minima. These intervals describe the new graphs. They do not certify the precise intermediate grid radii or the compiled code printed in the manuscript.

From `lean/` run `lake build --wfail RenewalQEC.GTiltResult` to verify the entire chain. The optional [growth witness generator](scripts/growth_witness.py) overwrites twelve data modules. It uses the other two witness scripts as libraries. Regeneration can vary across numerical libraries. The committed Lean checks need no Python or floating-point computation.

## D.3–D.6. Noisy experiments and the localized square

### A widening region

[`Strip.Known.independentExterior`](RenewalQEC/StripExterior.lean) proves Proposition S6 with any normalized, nonnegative exterior site laws that are independent and known, common to all candidates. The site tables may vary with distance. The exterior can even be deterministic. The proof below describes the homogeneous exterior specialization.

[`Strip.widening`](RenewalQEC/GWidening.lean) proves the result on the actual odd square for every sequence of contiguous strips containing the central column whose widths tend to infinity. The left and right extents may differ. The recurrence is drawn from any fixed nonempty finite subset of $[0,1]$. [`Good`](RenewalQEC/GStripLaw.lean) uses $0<p_b\le 0.01$, $0\le r<1/2$, $0\le q\le 1$, central rate $0.03$ and known exterior recurrence $0.03$.

* [`enough`](RenewalQEC/GStrip.lean) selects $N\ge dw_d/24$ disjoint four-site checks on the longer side when $w_d\ge16$. [`face_value`](RenewalQEC/GStripChecks.lean) reads each from the actual observed syndrome. [`push_obs`](RenewalQEC/GStripProduct.lean) computes the product Bernoulli law with mean $[1-(1-2u)^4]/2$. [`separated`](RenewalQEC/GFaceMean.lean) proves distinct means.
* [`same_record` and `opposite_class`](RenewalQEC/GStripPair.lean) pair the quiet column with a column of middle-round increments, preserving all readout flips. [`oracle_floor`](RenewalQEC/GStripFloor.lean) sums the paired weights to give $R_v^*\ge0.03^d$.
* [`rule`](RenewalQEC/GNearestStrip.lean) chooses a nearest expected count and applies that candidate's oracle on the full record. Take $0<t\le1$ with every pair of distinct means separated by at least $4t$. A direct [exponential moment estimate](RenewalQEC/GStripDeviation.lean) gives [absolute excess](RenewalQEC/GStripCost.lean) at most $2\exp(-t^2 N)$. The ratio to the oracle floor tends to zero uniformly over the list. This calculation uses a conservative exponent.

### From tables to a single uncertain column

For any two finite binary tables with positive oracle risks, [`Comparison.sandwich`](RenewalQEC/GComparison.lean) compares normalized opposite-label overlap $U$ and minimax excess $D$ via $U/2\le 1+D$ and $0\le D\le U$. [`experiment_rate`](RenewalQEC/GRiskRate.lean) allows the record space to change with distance. Given a log overlap rate $\gamma$, it gives the rate $\max(0,\gamma)$ for $1+D$ and the upper root bound for $D$. [`corrections` and `correction_limit`](RenewalQEC/GCorrection.lean) quantify which changes of normalization preserve a rate.

The following results are in `Distance.Surface`. The physical square requires more than these finite-table and limit arguments.

| Part | What Lean checks | Additional input for the square |
| --- | --- | --- |
| P1–P2 | [Measured word probabilities](RenewalQEC/GPosterior.lean), [exact benchmark checks and likelihood comparison](RenewalQEC/GSurface.lean). For $p_b=0.005,r=0.008$ the bulk mass is $0.0226924$ and $\rho<0.894$. At $p_b=0.01,r=0.008$ the criterion fails. | None beyond the model parameters. The [column involution](RenewalQEC/GSquare.lean) and [physical P2](RenewalQEC/GColumnRatio.lean) include both orientations. |
| P3–P5, P8 | [Common stochastic channels](RenewalQEC/GChannel.lean), [block overlap](RenewalQEC/GBlock.lean), [finite minimax and attainment](RenewalQEC/GMenu.lean), [finite subcover and variational limits](RenewalQEC/GVariational.lean). | Fixed-block gluing, uniform convergence of the physical moments in log scale and the Z limit are proved below. The oracle exponent and the root upper bound follow as well. The physical weighted P3 limit and the minimax exponent for all signs are proved below. |
| P6–P7 | [Tilted marginal control](RenewalQEC/GPosterior.lean), the [path cover probability](RenewalQEC/GSparse.lean) and the [exponential tail](RenewalQEC/GPaths.lean) given the geometric inputs. [Union and height correction](RenewalQEC/GBlock.lean) give the one-sided error $(\log J+\log 2+2C\sqrt d)/d$ under the selected mass bounds. | The selected rectangle and P7 are proved below. The reverse direction follows by fixed-block repetition. |
| Readout sensitivity | [Independent binary channel derivative and log moment identity](RenewalQEC/GReadout.lean). [Posterior bit ratios and derivative bound](RenewalQEC/GCoupled.lean) give $4\mathbb E_t[D_{\rm sites}]/(dq(1-q))$ for $0<q<1/2$. | All finite readout estimates hold for the physical model. The limiting statement follows from physical P4. |
| P9 | [Exact reduction of the physical square](RenewalQEC/GPhysicalP9.lean) and [all-tilt lower bound](RenewalQEC/GColumnChannel.lean). | No path estimate is used. |
| P10 | [Physical shifted line for any family of covering intervals](RenewalQEC/GIntervalP10.lean). | The construction of the path family from square trials is part of the exterior estimate. |
| P11 | [Physical comparisons](RenewalQEC/GPhysicalP11.lean) and [transfer to normalized limits](RenewalQEC/GSquareTransition.lean). | The finite bound needs path summability. The limits also use P1. |
| Signs and crossings | [Exact constants, rational sign propagation and intermediate values](RenewalQEC/GSigns.lean). | [All inputs and both crossings](RenewalQEC/GTiltResult.lean) are proved. |

### Physical likelihoods and coupling

All the modules in this subsection use `Distance.Surface.Square`. [`outcome`](RenewalQEC/GSquare.lean) uses a $(2m+1)\times(2m+1)$ array. At row interface $i$ the group of column $j$ is $\lfloor(j+(i\bmod 2))/2\rfloor$. The raw sample keeps the three cumulative bits per site with the last already measured and two independent flips per check. The [site law](RenewalQEC/GSiteSupport.lean) and [product law](RenewalQEC/GSquareLaw.lean) specify the probabilities. The column involution keeps all observed checks, complements the top parity and changes just $d=2m+1$ factors. [`likelihoods` and `square_P2`](RenewalQEC/GColumnRatio.lean) compare the two full tables at every output, including null records. The constant uses sums of single-site ratios over the finite alphabet and is independent of $m$.

There is an alternative proof of the posterior coupling. Given the same record and opposite labels with positive mass, draw two independent full trials conditional on their respective outcomes. Mark every differing site linked through differing sites to the center column or top row. Switch the histories away from the marked components. At a check with no marked site also switch its noise. Report the original left trial and the switched right trial.

* [`mix_twice` and `connected`](RenewalQEC/GConnected.lean) show the switch is an involution on pairs and every remaining disagreement is linked in the reported pair.
* At each check, every differing input is on the same side of the switch. [`mix_outcome`](RenewalQEC/GMixRecord.lean) proves that both trials keep their own observations and labels. The center priors are unchanged and the other site weights exchange in equal pairs. [`kernel_symmetry`](RenewalQEC/GMixLaw.lean) gives exact invariance of the conditional product weight.
* [`posterior_left` and `posterior_right`](RenewalQEC/GCoupling.lean) prove both marginal identities against arbitrary functions. The kernel is zero on null fibres. [`flag_law`](RenewalQEC/GFlagLaw.lean) gives the exact independent flag distribution on any injective list of bulk sites after averaging under either corresponding record law.

### The box inequality in D.5

[`Boxes.patch_tail`](RenewalQEC/GBoxResult.lean) proves the displayed box probability bound on the physical posterior coupling. For a positive integer $L$ we assign each site to the box given by integer division of its row and column by $L$. The [frame](RenewalQEC/GBoxRim.lean) consists of the boxes meeting the maximum-norm neighborhood of the outer rim and center column of radius $4L+4$. For $L\ge4$, its size is at most $605(\lfloor(d-1)/L\rfloor+1)$.

* [Connected prefixes](RenewalQEC/GBoxWalk.lean) are encoded by walks without stationary steps, giving at most $8^{4s}$ possible prefixes for $s$ additions with $s$ at least the frame size.
* [Color selection](RenewalQEC/GBoxTiles.lean) fixes $k=\lceil s/64\rceil$ boxes with equal row and column residues modulo eight. This choice uses only the prefix. [Site lists](RenewalQEC/GBoxFamily.lean) have at most $L^2$ starting sites and $2\cdot3^L$ possible paths per chosen box. The paths use distinct bulk sites.
* [`coupled_tail`](RenewalQEC/GBoxTail.lean) yields $2\exp(2Cd)8^{4s}(100L^2\rho^L)^k$ for any connected frame that includes the boxes of the $2L$ neighborhood of the top row and middle column. [`uniform_tail`](RenewalQEC/GBoxVolume.lean) gives the exponential tail when the likelihood constant is bounded and the bulk parameter is bounded strictly below one. [`compact_tail`](RenewalQEC/GBoxCompact.lean) verifies these hypotheses on compact admissible parameter sets and gives a uniform expectation bound. The separate path argument below is still used by the main limit proof.

### From P1 to sparse cuts on the physical square

[`square_P6`](RenewalQEC/GSquareTail.lean) specializes the probability estimate to these physical histories. It requires a deterministic family of injective lists of $Lk$ bulk sites, the cardinality bound below and a proof that each exceptional connected configuration contains such a list of disagreements. The following construction supplies the family using separated starting sites. It proves the required physical tail with different finite constants from the box argument.

1. The [incidence bounds](RenewalQEC/GIncidence.lean) and [shortest distance](RenewalQEC/GSteps.lean) to the sources within disagreements give a [path of $L$ distinct bulk sites](RenewalQEC/GTrail.lean) from each disagreement of distance greater than $L$. Each step decreases distance by one. At most two initial checks are available and each visited check has at most three other sites. A later step cannot return through the same check by shortest distance. The path count per root is at most $2\cdot3^L$.
2. Start with the [top row and center column](RenewalQEC/GFrame.lean). If the current radius-$2L$ neighbourhood leaves a disagreement outside, connectivity supplies a new root at distance $2L+1$ from the current set in the maximum norm. [Packing](RenewalQEC/GPacking.lean) gives $k$ such roots if $D>(2d+k)(4L+1)^2$, where $D$ counts differing sites. Their paths are disjoint.
3. A [tour](RenewalQEC/GTours.lean) visits the [frame](RenewalQEC/GFrameTour.lean) and all selected roots in $4d+2k$ steps, inserting a two-step detour per root. Removing the deterministic frame recovers the set of roots. [Enumeration](RenewalQEC/GEnumeration.lean) takes a fixed order for each set. For $L=2^n$ and $k\ge d$, the [total number of path lists](RenewalQEC/GPathCover.lean) is at most $8^{4(n+3)k}(100 L^2 3^L)^k$.
4. With $B$ the likelihood constant from P2, [`tail_raw`](RenewalQEC/GPhysicalTail.lean) bounds the exceptional probability by $2e^{2Bd}(100\cdot 8^{12} L^{14}\rho^L)^k$. Under P1, fix a dyadic $L$ making the parenthesis at most $e^{-1}$ and take $k=ad$ with integer $a>2B+2$. [`physical_tail`](RenewalQEC/GPhysicalTail.lean) gives a natural $C$ independent of the tilt and distance with $\Pr_t(D>Cd)\le e^{-d}$. [`physical_mean`](RenewalQEC/GTiltSquare.lean) gives $\mathbb E_t D\le Cd+d^2e^{-d}$. These are existence estimates. The finite constants can be very large.

[`odd_rows`](RenewalQEC/GRowParity.lean) propagates the opposite terminal labels using exact final checks. [`odd_delta` and `sparse_delta`](RenewalQEC/GHalves.lean) then apply to either half-interface phase, including the two free boundaries. Given at most $Cd$ disagreements with natural $C$, set $n=\lfloor\sqrt d\rfloor$ and $b=3Cn$. [`end_cuts`](RenewalQEC/GCuts.lean) and [`square_cuts`](RenewalQEC/GCutScale.lean) find two rows in the end windows retaining height at least $d-2n$. Each odd shift has at most $b$ nonzero groups.

[`choice_count`](RenewalQEC/GCutCount.lean) bounds the number of possible choices by $d^2(\sum_{k=0}^b\binom{m+1}{k}7^k)^2$. The count includes all choices made after sampling and uses exactly seven nonzero words per occupied group. [`log_count` and `count_limit`](RenewalQEC/GCutScale.lean) bound its logarithm by $(2+6C)\sqrt d\log(14d)$ and prove the normalized limit zero. [`physical_cuts` and `physical_union`](RenewalQEC/GPhysicalCuts.lean) give failure probability at most $e^{-d}$ and sum of individual cut probabilities at least $1-e^{-d}$ without selecting a cut in advance. The following comparison completes P7 for the physical cut reports.

### The exposed block bound

[`coupled_holder`](RenewalQEC/GRestrictedHolder.lean) groups successful paired trials by their common report. The two measures have densities $P(y)K_y(s)$ and $Q(y)K_y(s)$. Their geometric mean is the same kernel times the geometric mean of the two record masses. On each report fibre, Hölder bounds the overlap by the product of the two marginal powers. Empty fibres contribute zero even at $t=0,1$. [`block_compare`](RenewalQEC/GPairedBlock.lean) identifies these report marginals with the actual square laws.

[`report`](RenewalQEC/GExposed.lean) keeps the internal checks and the noiseless half vectors at the two cut rows. It uses a fixed ambient index set with unused check entries set to false. The shifted second report agrees with the first on the selected event. The mass $F$ is defined as a marginal of the full physical product experiment. This avoids conditioning explicitly on an exterior kernel.

[`physical_P7`](RenewalQEC/GPhysicalP7.lean) proves for every odd $d$ and tilt that some admissible rectangle with odd boundary shifts and positive common overlap $H_T$ satisfies
$(1-e^{-d})H_d^{vw}(t)\le J_d H_T(t),\qquad n_T\ge d-2\lfloor\sqrt d\rfloor.$
Here $J_d$ counts the candidate cuts and shifts. This is an upper comparison. The lower bound uses the reflected pairs constructed below.

### Arbitrary rectangle heights and both phases

[`Rect.shape`](RenewalQEC/GRectShape.lean) embeds height $n>0$ and width $2k+1$ in a square of half-width $k+2n$. Either starting phase works. Both odd edge vectors are extended by zero on groups outside the active columns. [`Window`](RenewalQEC/GRectP4.lean) keeps rectangles with nonempty common support. Its observation uses zero exterior sites and zero readout errors on checks disjoint from the active columns.

The key inequality is [`le_cut`](RenewalQEC/GRectOrder.lean). [Exchange of the exterior](RenewalQEC/GRectSwap.lean) preserves the joint raw law even for two different central parameters. [Adding a common exterior](RenewalQEC/GRectFlux.lean) preserves a shifted match. The [coupling argument](RenewalQEC/GRectLift.lean) then bounds the cropped moment by the full cut moment at every tilt, including both endpoints. Taking all columns recovers every cut exactly. Hence [`envelope` and `all_rectangles_P4`](RenewalQEC/GRectP4.lean) give the same variational formula with no aspect-ratio restriction. [`all_rectangles_P5`](RenewalQEC/GRectP5.lean) gives the lower comparison even without P1. The same file proves continuity, convexity and nonpositivity of each rectangle profile.

### Upper comparison with the physical block family

[`Block`](RenewalQEC/GBlocks.lean) ranges over all ordered cuts of all finite odd ambient squares with odd shifts and nonempty common support. Its field `width` is the half-width parameter $m$ of the ambient square. This family suffices for the upper estimate because it contains every cut selected by P7. The rectangle comparison proves this family has the full supremum even when some rectangles are taller than their width.

[The common-support calculation](RenewalQEC/GProfile.lean) proves positivity at every tilt from positivity at a single tilt, continuity and convexity of the logarithm. Each profile $g_T$ is nonpositive. The supremum $G(t)$ is bounded below uniformly by the minimum of a single nonempty profile. [`finite_upper`](RenewalQEC/GUp.lean) proves, for constants $C,B$ independent of distance and tilt,
$$
d^{-1}\log H_d^{vw}(t)\le G(t)+(\log J_d+\log 2+2B\sqrt d)/d.
$$
[`overhead_zero`](RenewalQEC/GUp.lean) checks the correction tends to zero. [`all_rectangles_upper`](RenewalQEC/GUpperRate.lean) bounds it by $K\log(d)/\sqrt d$ simultaneously for every tilt and all odd $d\ge15$. The constant depends on the physical parameters. This upper estimate gives no reverse rate. [`limit_of_repetition`](RenewalQEC/GUp.lean) isolates the lower comparison proved in physical P5. For each fixed block $T$ and each $b<g_T(t)$ it needs the normalized log moment to exceed $b$ eventually. The mixed-block lower comparison for P3 is stronger.

### Lifting a block report to physical trials

[`Block.paired`](RenewalQEC/GBlockLift.lean) extends each common report $j$ by two full physical trials drawn from their conditional laws given that report. The second law uses the shifted report. Both weights are multiplied by this same conditional kernel. Zero-mass fibres contribute zero, including at tilt endpoints. On the support of either weight, [`Block.matching`](RenewalQEC/GBlockLift.lean) gives equality of the internal observations and the specified boundary differences. For any finite list of blocks, even of different widths, `menu_product` gives the exact product moment and `menu_left` and `menu_right` bound the two marginal integrals against every nonnegative test function.

[`place_group`](RenewalQEC/GEmbedWidth.lean) verifies the phase rule $(M-m+I)\bmod 2=i\bmod 2$ for placing a row of width $2m+1$ inside width $2M+1$. The center site stays central and the law on every placed site is unchanged. The [paired sign identities](RenewalQEC/GPadTop.lean) retain each difference on the placed groups, force zero difference outside and preserve the product of the two row signs. These results concern horizontal placement. The construction below adds the vertical placement and end costs.

### Comparing placements with the square law

A [wire](RenewalQEC/GPin.lean) selects distinct source coordinates and can set a subset of its outputs to prescribed values. [`flatten_law`](RenewalQEC/GSourceBank.lean) rewrites independent trials of different widths and one common exterior trial as two arrays of independent variables. [`Wiring.dom`](RenewalQEC/GWireDom.lean) compares any nonnegative test on the resulting data and readout to its true expectation. Copied coordinates must have their physical laws. Each prescribed value must have physical probability at least $0<c\le 1$. If at most $N$ values are prescribed, multiplication by $c^N$ suffices.

A [`Placement`](RenewalQEC/GPlacement.lean) consists of one such pair of array maps for each candidate. They must yield equal observations and opposite labels on every compatible input pair with the same exterior trial. `Placement.caps` constructs the common output channel and checks its two pointwise bounds. `Placement.lower` and `Placement.risk` prove
$$
H_d(t)\ge c^N\prod_i H_{T_i}(t),\qquad
\sum_o\min(aP_d(o),bQ_d(o))\ge c^N\sum_z\min(aL(z),bR(z))
$$
for every tilt in the closed interval and all nonnegative weights $a,b$. Here $L,R$ are the products of the conditional lifts. The weights can depend on distance.

For $k$ copies with $k n_T\le d$, [`repetition_bound`](RenewalQEC/GRepeat.lean) gives $d^{-1}\log H_d(t)\ge g_T(t)+d^{-1}\log(c^N)$, since $g_T(t)\le0$. `limit_of_placements` therefore reduces P4 to producing a placement of bounded cost for each fixed block at every sufficiently large odd distance. These comparison theorems are conditional on the construction of such maps.

### Local tests for a vertical stack

[`same_reading`](RenewalQEC/GJoinBits.lean) characterizes equality of a raw check by a product of two half differences and a readout difference. It handles the terminal reading with zero readout difference. [`copiesGate.inner`](RenewalQEC/GInnerGate.lean) proves the test for an internal gate of a copied block in either orientation. At a join, [`adjacent_join`](RenewalQEC/GPlacedRow.lean) applies when the two exposed shifts coincide. [`joinRead.correct`](RenewalQEC/GInnerGate.lean) allows unequal early shifts if their difference is also applied to the two readout bits. The terminal shifts must still coincide. [`carries.oddRow`](RenewalQEC/GPlacedRow.lean) recovers the opposite logical labels at a top row carrying an odd shift.

[`cap_solution`](RenewalQEC/GFiller.lean) chooses one terminal row that transmits the same prescribed terminal vector across either phase. With zero earlier bits, `cap_carries` proves its padded half differences. For interior readout parameters, `affordable_both` gives a common positive lower bound across both candidates, all distances, all sites with the specified zero early word and either terminal bit, and both readout bit values. A bound for the **number** of prescribed coordinates requires a global layout.

### Constructing the physical maps from a vertical layout

A [`Plan`](RenewalQEC/GPlan.lean) assigns rows and gates to a copy and a source index, or leaves them unassigned. No source row or gate can appear twice and only unassigned gates can be marked as borders. The [two coordinate maps](RenewalQEC/GPlanWire.lean) use a common exterior and copy the central strip. Every unassigned row uses a cap inside the strip. At unassigned gates only marked borders require prescribed noise. [`Plan.cost`](RenewalQEC/GPlanCost.lean) bounds the number of prescribed values by $(2m+1)R+2(m+1)J$, where $R$ counts cap rows and $J$ counts marked borders. The bound uses the **copied** half-width $m$, independent of the ambient half-width $M$.

[`follows`](RenewalQEC/GPlanRules.lean) requires the first row to be a cap or a correctly oriented endpoint. Each gate must be internal to a copy in either orientation, a seam with matching shifts, or a marked transition from a cap to an upper endpoint or conversely. [`plan_placement`](RenewalQEC/GPlanProof.lean) constructs both physical maps from these rules and the budget bound. The next construction supplies these rules and the budget at every sufficiently large distance.

### Fixed-block repetition and the physical limit

[`Rail`](RenewalQEC/GRail.lean) indexes alternating forward and reversed copies by a copy number and an offset within the block. [`middle`](RenewalQEC/GRailPhase.lean) verifies both internal checkerboard phases. [`turn` and `final_turn`](RenewalQEC/GRailSeams.lean) verify the shared shift at a reflection and the transition to the final cap. [`legal`](RenewalQEC/GRailValid.lean) exhausts the positions of a gate. It includes height one, where there are no internal gates.

Let a fixed shifted cut have height $n$ and width $2m+1$. In a square of side $2M+1$ with $M\ge\max(m,n+1)$, [`rail_exists`](RenewalQEC/GPhysicalP5.lean) takes $\lfloor(M-1)/n\rfloor$ reflected pairs. Using one or two initial rows fixes the phase. There are at most $2n+2$ cap rows and two marked interfaces. The number of prescribed coordinates is bounded by
$$
N=(2n+2)(2m+1)+4(m+1).
$$
With $c$ from `affordable_both` this proves the fixed-block lower bound with an explicit correction $\log(c^N)/(2M+1)$.

[`physical_P5` and `physical_P4`](RenewalQEC/GPhysicalP5.lean) establish the lower comparison and, under P1, the pointwise limit of the normalized log moment at every tilt, including zero and one. All inputs are model parameters and inequalities. There is no geometric or convergence hypothesis. The supremum is over the cut family defined above. It suffices to prove existence of the physical limit. The rectangle comparison extends this result to all aspect ratios. The weighted minimum in P3 requires a further argument because its minimizing tilt can vary with the block.

### Uniform convergence and the normalized minimum

[`tilt_lip`](RenewalQEC/GTiltLimit.lean) applies the two likelihood bounds to each summand of the physical moment. The normalized log moment is Lipschitz in tilt with the same constant at every odd distance. The limiting profile inherits that bound and is convex as a supremum of convex profiles. [`physical_uniform`](RenewalQEC/GUniformTilt.lean) uses a finite cover to upgrade pointwise convergence to uniform convergence on $[0,1]$.

[`weight_uniform`](RenewalQEC/GWeightedTilt.lean) applies to arbitrary convergent endpoint weights. In particular take the two normalized same-law log moments at tilt one half. The objective then equals the normalized logarithm of the finite ratio defining $Z_d$. [`Z_limit`](RenewalQEC/GZLimit.lean) proves positivity, attainment via `Z_at` and `gamma_at`, and
$$
\lim_{d\to\infty} d^{-1}\log Z_d=\gamma.
$$
The proof does not require uniqueness or convergence of minimizing tilts. The following same-law argument gives the oracle exponent directly.

### Oracle risk and one side of the excess transition

On a same-law lifted block, [`Block.reverse`](RenewalQEC/GOracleBlock.lean) swaps the two full trials and shifts their common report. This involution exchanges the weights even at reports of zero mass. Their affinity is $H_T(1/2)$. The [product bound from Supplement F](RenewalQEC/DistanceOverlap.lean) therefore applies to repeated copies for every positive base strictly below that affinity. [`large_placement`](RenewalQEC/GSquareBayes.lean) supplies arbitrarily many copies with the same cost bound at every sufficiently large distance. The output overlap sums both orientations and equals twice the Bayes risk.

[`oracle_limit`](RenewalQEC/GPhysicalOracle.lean) takes the supremum over the fixed blocks and uses the opposite inequality from the half moment. It proves
$$
\lim_d d^{-1}\log R_v^*=f_{vv}(1/2).
$$
This proof needs only a single block type at a time. [`excess_root`](RenewalQEC/GPhysicalRisk.lean) applies the pointwise minimum bound at a minimizing tilt of the limiting normalized objective. For every $a>e^\gamma$ it proves $D_d^{1/d}<a$ eventually. In particular [`vanishing` and `risk_nonpositive`](RenewalQEC/GNegative.lean) establish
$$
\gamma<0\ \Longrightarrow\ \exists a\in(0,1),\ 0\le D_d<a^d\text{ eventually},
\qquad \gamma\le0\ \Longrightarrow\ d^{-1}\log(1+D_d)\to0.
$$
These are implications under the physical model and P1. They do not determine a numerical sign. The cross-law comparison below supplies the matching lower bound for positive $\gamma$.

### Two types and the finite cost of passing to risk

[`two_cover` and `two_menu`](RenewalQEC/GTwoMenu.lean) apply to any family of continuous convex functions on the unit interval. If each tilt admits a profile strictly above a target, two profiles suffice. Otherwise all the closed sublevel intervals meet pairwise. The supremum of their left endpoints would belong to every interval. The two-element minimax theorem then gives one mixing weight valid simultaneously for all tilts. [`select_menu`](RenewalQEC/GSelectMenu.lean) applies this argument to the physical profiles with both exponential weights.

For any valid physical placement with pin budget $N$ and pin probability floor $c$, write $W(t)=\sum_i\log H_{T_i}(t)-tB-(1-t)C$. If the score of each paired block lies in $[l_i,u_i]$ on its positive support, [`Placement.menu_bound`](RenewalQEC/GMenuBound.lean) gives
$$
\sum_o \min\{e^{-B}P(o),e^{-C}Q(\bar o)\}
\ge c^N\exp\left(\min_t W(t)-\sqrt{V}\right),
\qquad V\ge\sum_i (u_i-l_i)^2/4.
$$
[Common-support differentiation](RenewalQEC/GMenuTilt.lean) gives the two one-sided signs at any constrained minimum. [Independent centered scores](RenewalQEC/GMenuVariance.lean) give the sum of variances for different alphabets and the squared-range bound. [The tilted product](RenewalQEC/GProductTilt.lean) and [the overlap estimate](RenewalQEC/GMenuFloor.lean) retain the two weights exactly. In particular if $(u_i-l_i)^2\le 4C_1n_i$ and the used heights sum to at most $d$, one may take $V=C_1d$. This controls the finite loss relative to a chosen product. The construction below realizes the chosen height proportions.

### Joining two reflected runs

[`mixed_placement`](RenewalQEC/GJoinRuns.lean) proves that any two fixed blocks admit simultaneous placements for every sufficiently large square, with a fixed pin budget `joinBudget`. For heights $m,n$, [`portions`](RenewalQEC/GPortions.lean) reserves $m+n+4$ pairs of rows before rounding. Both runs get at least one reflected pair, even at a mixing endpoint. The surplus of either run over its target is at most twice its block height. Only a bounded number of rows remain uncovered.

* [`bridge`](RenewalQEC/GBridgeRow.lean) centers the cap patterns in the wider strip. Their total terminal parities agree. One new row matches the upper pattern at the preceding partition and the lower pattern at the next partition. The result holds after padding to the full square.
* [`paired_inj`](RenewalQEC/GSplicePin.lean) and [`Splice.valid`](RenewalQEC/GSpliceWire.lean) show that private input coordinates cannot collide across the two runs, and the shared exterior can only supply its own coordinate. [`Splice.cost`](RenewalQEC/GSpliceCost.lean) charges data pins only to rows free in both plans. [`two_pins`](RenewalQEC/GTwoRuns.lean) counts these rows by disjointness.
* [`Splice.paired`](RenewalQEC/GSpliceProof.lean) verifies the terminal logical flip and equality of the complete observed syndrome, including both checks adjacent to the new row. [`Splice.placement`](RenewalQEC/GSplicePlace.lean) combines this with coordinate legality and the pin count.

### Physical weighted P3 and the exact excess exponent

[`physical_P3`](RenewalQEC/GPhysicalP3.lean) has only the physical model assumptions, P1 and convergence of the two weight rates. For $d=2m+1$, $B_m/d\to b$, $C_m/d\to c$ it proves
$$
\lim_m d^{-1}\log\sum_o\min\{e^{-B_m}P(o),e^{-C_m}Q(\bar o)\}
=\min_{0\le t\le 1} [f_{vw}(t)-tb-(1-t)c].
$$
Here $Q$ is the unflipped second law and $\bar o$ flips its orientation. The model has independent site words, one exceptional column, two independently corrupted intermediate rounds and exact final checks after terminal data noise. The assumptions are `Params` for the first law, $w,q\in(0,1)$, bulk fault probability below $1/2$ and $\rho<1$. The center rate is fixed to $0.03$. No sign is imposed on $b,c$.

[`upper_rate`](RenewalQEC/GUpperRisk.lean) evaluates the moment bound at the limiting optimizer. For every strict target below that value, two blocks and a fixed proportion suffice. [`round_floor` and `small_loss`](RenewalQEC/GMixedLoss.lean) control rounding and the score ranges. [`mixed_lower`](RenewalQEC/GMixedLower.lean) uses the physical join and uniform convergence of the weighted two-profile objectives. This lets the minimizing tilt vary with distance.

[`cross_limit` and `physical_excess`](RenewalQEC/GPhysicalP3.lean) take the weights directly from the oracle risks. The exact factor-two comparisons give
$$
\lim_d d^{-1}\log(1+D_d)=\max(0,\gamma).
$$
[`positive_rate`](RenewalQEC/GPhysicalRates.lean) proves that if $\gamma>0$, eventually $D_d>1$, $d^{-1}\log D_d\to\gamma$ and $D_d^{1/d}\to e^\gamma$. The same module checks $k_i/d\to0$ and $k_\times/d\to0$ separately. The zero case gives a subexponential rate for $1+D_d$. Determining the signs at the numerical points requires the separate line and background estimates.

### Connecting rows and local readout continuity

[`connector`](RenewalQEC/GConnector.lean) solves the two alternating clipped partitions for every odd width. All odd-phase bits and all but the last even-phase bit determine the row. Their count is exactly the number of data bits. The omitted bit is forced by agreement of the two total parities. [`attainable`](RenewalQEC/GSupportSquare.lean) realizes any requested record and label with strictly positive mass for $0<q,r<1$ and the interior site assumptions. It sets earlier site bits to zero, uses the independent readout flips and solves successive terminal rows. The fixed and mixed placement results above treat embedding costs.

[`mass_slope`](RenewalQEC/GFlipRead.lean) differentiates the physical product law. [`swap_ratio` and `four_bits`](RenewalQEC/GNoiseSites.lean) give its posterior flip ratio and the incidence bound. Two compatible trials with different noise at a check must differ at some incident site. Each site touches at most two checks with two noisy readings each. Applying the common posterior coupling, [`physical_slope`](RenewalQEC/GPhysicalSlope.lean) gives
$$
\frac{|\partial_q\log H_d^{vw}(t)|}{d}\le\frac{4\,\mathbb E_t D}{dq(1-q)},\qquad 0<q<1/2.
$$
Under P1, [`uniform_mean`](RenewalQEC/GUniformNoise.lean) puts the constant outside the quantifiers for $q$, $d$ and $t$. [`uniform_q`](RenewalQEC/GLipschitzQ.lean) then supplies a single Lipschitz constant on each closed subinterval of $(0,1/2)$, for every tilt and distance. [`limit_q`](RenewalQEC/GLipschitzQ.lean) passes that estimate to any pointwise limit. [`physical_q`](RenewalQEC/GPhysicalP5.lean) applies this to the physical limit without a convergence hypothesis.

### Probability estimate for a given cover

[`coupled_P6`](RenewalQEC/GPosterior.lean) allows arbitrary dependence between the two histories. Each original law must give independent Bernoulli flags of parameter $a$ on the $Lk$ visited sites of each fixed path choice. The flags indicate a nonzero measured word. The two marginals use the **same** conditional kernel for the paired histories, averaged against their own record laws. The ratio bounds imply domination by $\exp(2Cd)$ under the tilted law.

For a path choice witnessing the event, at least one history is nonzero at each visited site. [`either_nonzero`](RenewalQEC/GBulk.lean) bounds the event indicator by two products using the factor $\sqrt{(1-a)/a}$ on a nonzero word and its reciprocal otherwise. The mean factor is $2\sqrt{a(1-a)}$. Summing over a supplied cover of size at most $8^{4s}(100 L^2 3^L)^k$ gives P6. Neither the cardinality nor coverage is inferred from a square lattice in this theorem. [`expected_disagreements`](RenewalQEC/GSparse.lean) gives the expectation estimate once the exceptional probability and disagreement caps are available.

[`recur_limit`](RenewalQEC/GRecurrenceLimit.lean) bounds the change of $f_{vw}(t)$ as both recurrences vary in $[a,b]\subset(0,1)$. The bound is $\max(|v-x|,|w-y|)/\min(a,1-b)$ at every tilt. It follows by comparing [site probabilities](RenewalQEC/GRecurrence.lean) at fixed label and charging only the exceptional column. [`gamma_recur`](RenewalQEC/GGammaRecurrence.lean) gives three times this bound for $\gamma$. [`gamma_q`](RenewalQEC/GGammaLip.lean) gives the analogous local Lipschitz result in $q\in(0,1/2)$ by adding the three physical moment bounds and comparing attained minima.

[`tiny_bulk` and `example_continuous`](RenewalQEC/GPhysicalCrossing.lean) check P1 at the stated perturbative background and continuity on both parameter segments. `physical_crossings` needs only the three sign enclosures from the table. It then gives two interior zeros without an assumption of uniqueness. The [integer certificates](RenewalQEC/GTiltResult.lean) supply the three enclosures.

The [numerical checks](../experiments/transition/README.md) include finite-list examples and the noisy line calculations. The Lean library does not certify the floating-point enclosures. In particular the perturbation series used for signs at $p_b=10^{-16},r=10^{-20}$ fails its convergence test at $p_b=0.005$. Passing P1 at that rate gives no sign conclusion.

## Verification

Run the [library checks](README.md#quick-verification) from `lean/`. To compare against a local checkout of the paper, pass its directory to `python scripts/check_manuscript.py`. The index check tests source hashes, display positions and declaration references. Inspect theorem signatures to check mathematical scope. All proof entry points are imported by [`RenewalQEC.lean`](RenewalQEC.lean) and the public theorem and lemma names appear in the [axiom ledger](Audit/RenewalQECAxiomAudit.lean).

### P9 on the physical square

[`split_law`](RenewalQEC/GAssemble.lean) partitions the actual site and readout coordinates with a bijection. [`ignore_hidden`](RenewalQEC/GContactBits.lean) cancels the intermediate column masks against their two contact error bits. [`view_law`](RenewalQEC/GExterior.lean) moves the column terminal flips to the independent exterior. The resulting channel carries the reference line at $r=0$ into the entire observed square and commutes with the logical reversal. [`lower_H` and `lower_limit`](RenewalQEC/GColumnChannel.lean) give the lower bounds at every tilt for finite and limiting moments.

[`rows_exact`](RenewalQEC/GRecoverRows.lean) recovers each row parity from the top label and interface products. [`projected`](RenewalQEC/GRecoverContact.lean) retains the noncontact terminal observations with a fixed false bit in each omitted contact slot. The row parities and early contact masks are the line record plus an exterior vector, with addition given by Boolean XOR. [`reduced_left` and `reduced_right`](RenewalQEC/GActualConvolution.lean) compute the two projected laws exactly.

[`physical_P9`](RenewalQEC/GPhysicalP9.lean) proves the upper sum for the physical patch, including the terminal flips and the exterior observations. The shift $s$ in Lean combines both $s$ and $t'$ in P9. [`unshifted`](RenewalQEC/GPhysicalP9.lean) identifies $J(0,0)$ with the perfect-terminal reference moment. These statements hold for every positive odd width under `Params` and $0<q\le1/2$. The estimate of the remaining sum is a separate step.

### P10 for arbitrary overlapping intervals

[`interval_P10`](RenewalQEC/GIntervalP10.lean) takes a finite family of half-open row intervals $[a_i,b_i)$ whose union covers the nonzero terminal shifts. Each interval has an assigned length at least $b_i-a_i$. For $v,w\le0.75$, perfect terminal readout and $0<q\le1/2$ it bounds the actual $J$ in P9 by the unshifted line moment divided by $0.15^k[4q(1-q)]^{2m+j}$. Here $k$ is the sum of assigned lengths, $m$ is the family size and $j$ counts nonzero early shifts on contacts with both adjacent rows outside the union. This includes the empty family.

* [`edge_lower`](RenewalQEC/GEdgeAffinity.lean) and [`mix_lower`](RenewalQEC/GMixture.lean) prove the bridge factor for two-bit noise with arbitrary mixtures of endpoint masks. [`disintegrate`](RenewalQEC/GJoinEdge.lean) supplies those mixtures from the line law.
* [`cost_cut` and `cost_glue`](RenewalQEC/GCostCut.lean) bound shifted and ordinary joins. [`cost_floor`](RenewalQEC/GCostFloor.lean) keeps only the all-zero hidden mask and sums its normalized independent readings.
* [`cost_partition`](RenewalQEC/GPhysicalP10.lean) treats covered components as whole pieces. [`changes_bound`](RenewalQEC/GIntervalCount.lean) charges at most two boundaries per interval, including overlapping and repeated intervals.

The upper bound applies as soon as the intervals cover the shifted sites. The physical construction of the intervals is below.

### Exact inputs to the positive-background crossings

[`transfer`](RenewalQEC/GActualTransfer.lean) applies the actual square and line limits, the lower bound at every tilt and the minimizers. It assumes eventual finite upper bounds at one half of the form $H_\square/H_0\le\exp(C+d k)$ for the cross pair and both same-law pairs. The proof eliminates the boundary constant $C$.

[`from_line_signs`](RenewalQEC/GSquareTransition.lean) gives the three stated square inequalities and both crossings. It uses the following verified inputs at $p_b=10^{-16}$ and $r=10^{-20}$.

| $w$ | $q$ | P11 upper comparison proved | Perfect-terminal line enclosure required |
| --- | --- | --- | --- |
| 0.30 | 0.001 | Cross pair | Half-tilt ratio below 0.99917 |
| 0.30 | 0.008 | Both same-law pairs | Minimized base above 1.00028 |
| 0.75 | 0.008 | Cross pair | Half-tilt ratio below 0.988 |

Lean proves all four upper comparisons at the exact constants in P11. The transfer theorem takes three inequalities for the limiting line model. The adaptive proofs discharge the first two and the order-10 proof discharges the third. No floating-point output is introduced as a Lean axiom.

### Edge and contact costs in P11

[`terminal_law`](RenewalQEC/GContactSource.lean) computes the terminal bit law for arbitrary site parameters. For $r\le p_b$ it gives the bound $4\sqrt{p_b}$ on the two assignments of opposite terminal bits. The mass of the zero intermediate mask is exactly $1-2p_b$.

[`pair_bad`](RenewalQEC/GContactLocal.lean) bounds the nonzero mask probability for two independent exterior sites by $4p_b$. [`shift_charge`](RenewalQEC/GContactAffinity.lean) bounds its affinity under a nonzero shift by $5\sqrt{p_b}$ for $p_b\le1/16$. [`product_charge`](RenewalQEC/GContactTotal.lean) gives $(1+15\sqrt{p_b}/c)^{d-1}16^{m_b}$ by summing all shifts with their exact P10 charges. This theorem takes the product of the local affinities as input, with at most $2m_b$ exceptional factors incident to covered rows. The physical identification of that product is proved below.

### Conditional contact independence and the assignment cover

[`spoke_inj`](RenewalQEC/GCompanion.lean) proves that the two exterior sites at each interface are distinct across all contacts. [`delta_mask`](RenewalQEC/GSpokeMask.lean) computes the actual mask as their XOR. [`pin_contacts`](RenewalQEC/GPinMarginal.lean) proves the exact joint mass of any subset of prescribed bulk terminal bits, any subset of column terminal flips and all contact masks. Each prescribed bit contributes its terminal probability and the remaining mask law is a product, by [`independent`](RenewalQEC/GContactIndep.lean).

[`marked_pair`](RenewalQEC/GPinProject.lean) sums out the other coordinates by Cauchy-Schwarz. [`pattern_cost`](RenewalQEC/GPinCost.lean) then pays for all early shifts with the actual P10 multiplicities. [`union_product`](RenewalQEC/GPatternCover.lean) works directly with joint masses so zero-probability observations require no posterior convention. [`covered_P9`](RenewalQEC/GPatternUnion.lean) sums each assignment only at its prescribed terminal shift.

[`assigned_sum`](RenewalQEC/GAssigned.lean) bounds the physical square affinity by the line affinity times $(1+15\sqrt{p_b}/c)^{d-1}$ times the sum of assignment charges. Each assignment specifies the two terminal patterns, their shift, intervals, lengths and exceptional contacts. The input `Covers` means that every pair of exterior trials with matching noncontact checks is covered by at least one assignment with the corresponding row shift. The geometric extraction of trails is below. The last step below sums the resulting assignment charges.

### Physical trail extraction

[`differences_balance`](RenewalQEC/GDisagreements.lean) uses agreement on the noncontact terminal readings. The disagreement edges have even incidence at each constrained check. [`drain`](RenewalQEC/GDrain.lean) erases one edge at a time, moving the parity defect until it exits at a free end. The unused set strictly decreases. [`decompose`](RenewalQEC/GDecompose.lean) extracts disjoint trails. [`closed_even`](RenewalQEC/GClosedRows.lean) multiplies the checks on each level to propagate even parity through the closed remainder, starting at the top.

[`physical_cover`](RenewalQEC/GShiftCover.lean) gives the actual row shift as the parity of the retained sites and parallel flips. This construction allows repeated vertices, never repeated edges. It can retain same-level trails. [`trail_span`](RenewalQEC/GRowSpan.lean) uses the entire interval of visited rows, whose length is bounded by the edge count. This covers both the nonzero shift and all contact endpoints, as required for P10.

[`candidates_bound`](RenewalQEC/GBorderStarts.lean) counts at most $8d\,3^{\ell-1}$ possible supports for a trail of length $\ell$. [`no_ports`](RenewalQEC/GInnerPorts.lean) and [`short_size`](RenewalQEC/GShort.lean) bound the number of exceptional one-edge supports by four. [`peel`](RenewalQEC/GPeel.lean) ensures each extracted trail has at most two sites incident to free ends.

### Summing the assignments and passing to the limit

[`covers_all`](RenewalQEC/GCoversAll.lean) chooses the prescribed terminal bits from the first exterior trial. The second trial has the opposite bits on the selected sites. [`charge_total`](RenewalQEC/GChargeSum.lean) sums over these choices and the disjoint trail families. [`length_budget`](RenewalQEC/GLengthCount.lean) bounds the sum by length, separating one-edge trails from the geometric series.

[`physical_P11`](RenewalQEC/GPhysicalP11.lean) gives both finite inequalities at all odd widths. In addition to the physical parameter restrictions it uses $0<r\le p_b\le 1/16$, $0<q\le 1/2$, $v,w\le 0.75$ and $\mathrm{pathRatio}(\sqrt{p_b})<1$. [`physical_transfer`](RenewalQEC/GSquareTransition.lean) applies P1 to obtain the limiting comparison. In the same file `example_upper` instantiates the finite result, and `from_line_signs` applies the line inequalities listed above to the physical square. Neither crossing is asserted to be unique.
