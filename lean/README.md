# Lean 4 formalization

Self-contained Lean **4.30.0** / Mathlib **`v4.30.0`** formalization accompanying:

> ***Temporal memory and the information required for optimal quantum error correction*** — Aurélien Pélissier (2026)

The [proof map](CURRENT.md) follows the [manuscript](../manuscript/renewal_qec_manuscript.pdf) by LaTeX label and printed number. It indexes 37 numbered results, 71 labelled equations and 131 unlabelled displays. Each row gives its scope and starting declarations. The four A.6.2 displays have formal derivations in [Burst.lean](RenewalQEC/Burst.lean). The [Python experiment](../experiments/burst_control.py) evaluates selected finite examples. Hardware outcomes, floating-point fits and simulation results are empirical.

| Topic | Paper | Where to start |
| --- | --- | --- |
| Identical windows and opposite corrections | A | [Numbered results](CURRENT.md#numbered-results) and [exact witness](../src/renewal_qec/exact.py) |
| Noisy readout and correlated faults | A | [Scope notes](#scope-notes) |
| Distance and truncation | B | [Distance proofs](#supplement-b) |
| Uniform recovery and spatial extent | B–D | [Interval argument](INTERVAL.md) and [calibration and geometry](SUPPLEMENT_G.md) |
| Identification and decision guarantees | E | [Calibration budget](#noisy-three-round-calibration-budget) and [risk matrices](#risk-matrices-and-independent-validation) |
| Inference, scoring and validation | F–H | [Methods](#supplement-f-methods) and [validation scores](#validation-scores-and-fitted-curves) |

## Main results

Use the identifiers below after `import RenewalQEC`. The names omit the `RenewalQEC.` prefix. Each link points to the file containing the indicated statement.

| Result | Entry points | Scope |
| --- | --- | --- |
| Theorem 1 | [`horizon_k_theorem1_waitingTimeLaws`](RenewalQEC/HorizonNonIdentifiability.lean) | Waiting laws with equal K-round windows and a nonvanishing low-rate loss for three sites. |
| Theorem 2 | [`css_universal_reversal`](RenewalQEC/CSSNonIdentifiability.lean) | The crossing depends on the class multiplicities. [`PaperResults.manyClasses`](RenewalQEC/PaperResults.lean) instantiates a four-class example. |
| Theorem 3 | [`PaperResults.allThreeParts`](RenewalQEC/PaperResults.lean) | The specified pair, the sharp interval criterion and rate, and the temporal truncation exponent including equality. |
| Theorem 4 | [`PaperResults.calibrationBudgets`](RenewalQEC/PaperResults.lean) | Independent probes, full records, full histories and arbitrary finite statistics of independent K-round prefixes. |

The [paper index](../manuscript/INDEX.md#mathematical-results) links all numbered statements and labelled equations to their pages and Lean declarations. For stable cross-references use the TeX label. Some module comments and declaration names retain an earlier numbering.

## Quick Verification

Install [Elan](https://github.com/leanprover/elan), then run from this directory (`lean/`):

```bash
# 1. Fetch prebuilt Mathlib v4.30.0 oleans (fast; avoids building Mathlib from source)
lake exe cache get

# 2. Build the entire library with warnings treated as errors
lake build --wfail

# 3. Run the ledger and reject missing results or unexpected dependencies
python3 scripts/check_axioms.py

# 4. Scan all 762 owned Lean sources for proof placeholders and custom axioms
python3 scripts/check_lean_placeholders.py

# 5. Optionally append the directory containing main.tex to check source drift
python3 scripts/check_manuscript.py
```

---

The audit covers 3862 declarations. The checker inventories all public `theorem` and `lemma` headers across the original modules, the shared foundations and the extensions, then checks the ledger against Lean's output. Run `lake env lean Audit/RenewalQECAxiomAudit.lean` to print individual dependencies. The allowed set is `propext`, `Classical.choice` and `Quot.sound`.

## Statement checks

Run `python scripts/check_statements.py` after building. This optional screen inspects the elaborated types of public and private proofs for repeated premises, trivial equalities and simple inconsistencies. It reports the three reviewed partial repeats described under [scope notes](#scope-notes) and fails if the findings change. Seven controls test both positive and negative cases. The screen treats unrecognized mathematical expressions as propositional atoms. It cannot decide general consistency, mathematical relevance or equivalence to the paper.

## Uniform recovery and spatial extent

[IntervalTheorem.lean](RenewalQEC/IntervalTheorem.lean) proves the cutoff in Theorem 3 for every positive-length interval in $[0,1)$. The [proof guide](INTERVAL.md) traces the minimax risk through the critical Bayes rule, the moving alternatives below the cutoff, the Markov exponent and the original pair. Lean uses a direct bound on disagreements and finite sums over histories. [`uniform_rate`](RenewalQEC/RateTheorem.lean) gives the $O(d^{-1/2})$ bound in B.5. [`Model.geometric`](RenewalQEC/RateInterior.lean) proves exponential decay on intervals separated from the cutoff. The [exact binary minimax formula](RenewalQEC/ConflictDual.lean) allows empty conflict sets and ties. The [calibration and geometry guide](SUPPLEMENT_G.md) traces the finite-list theorem, G1–G3, the calibration budgets and the physical square, posterior coupling and limit arguments for localized columns. [The joint conclusions](RenewalQEC/GTiltResult.lean) include both localized crossings and the noisy-line crossing, with no numerical hypotheses. See the [coverage map](CURRENT.md) and [numerical checks](../experiments/transition/README.md).

## Supplement B

The [two-law specialization of Theorem 3](RenewalQEC/DistanceSeparation.lean) combines [uniform convergence](RenewalQEC/DistanceUniform.lean) and the [log ratio](RenewalQEC/DistanceTiltedSite.lean) at the same fixed rate. The decoder experiment has $2m$ edges and distance $2m+1$. Lean identifiers `Distance.S9`, `Distance.S5`, `Distance.S10`, `Distance.S11`, and `Distance.S12` denote Theorem S5, Proposition S3 and Theorems S6, S8 and S9. See the [label index](CURRENT.md) for the statements and their assumptions.

### Model and conventions

[DistanceWaiting](RenewalQEC/DistanceWaiting.lean) proves that prefix parities and the terminal bit are bijective coordinates on the original fault words. `waiting_source` derives their masses from the constructive dead-time waiting law. [DistanceEndpoints](RenewalQEC/DistanceEndpoints.lean) proves normalization of the source and the full readout experiment.

[DistanceChain](RenewalQEC/DistanceChain.lean) uses $n$ edges and $d=n+1$ sites. Each intermediate parity check compares neighbors. The terminal record stores exact parity differences to site zero, and the hidden label is that site's terminal bit. [DistanceDecoder](RenewalQEC/DistanceDecoder.lean) defines the likelihood decision and its risk under a possibly different law. A tie selects logical zero. The common-risk objective takes the infimum over randomized rules. `minimax_attained` proves existence of an optimizer.

### Proof map

| Result | What the Lean statement establishes | Where to follow the proof |
| --- | --- | --- |
| B.1, S5 | At $d=2m+1$, the limit of the full relative minimax risk is $10/(21K-7)$ for $m=1$ and $4r/[(K-1)4^r+2r+2K+4]$ for $r=m+1$ otherwise. | [Classification](RenewalQEC/DistanceConflict.lean), [counting](RenewalQEC/DistanceIndex.lean), [split coefficients](RenewalQEC/DistanceSplitLimit.lean), [negligible tails](RenewalQEC/DistanceSmall.lean), [uniform singleton records](RenewalQEC/DistanceUniformRows.lean), [mixture risks](RenewalQEC/DistanceMixture.lean), [minimax bounds](RenewalQEC/DistanceDual.lean), [S5](RenewalQEC/DistanceReduction.lean) |
| B.2, Proposition S3 | For disjoint checks, the full-table excess is at most $\eta^M/s^d$ and tends to zero when $M/d$ diverges. | [Endpoint law](RenewalQEC/DistanceEndpoints.lean), [logical support pairing](RenewalQEC/DistanceReadoutTable.lean), [block distribution](RenewalQEC/DistanceDisjoint.lean), [finite bound](RenewalQEC/DistanceSpatial.lean), [family limit](RenewalQEC/DistanceTheorems.lean) |
| B.2–3, logarithmic expansions | For fixed $w$, the next coefficient of $-\log\eta$ after $3wp/8$ is $-w\sqrt{3w}/2$ at order $p^{3/2}$. For $0<p\le 1/(2K+2)$, $0\le\log(h/a)-p/4\le (K+1)p^2$. | [Endpoint identities](RenewalQEC/DistanceExpansion.lean), [remainder estimates](RenewalQEC/DistanceRemainder.lean) |
| B.2, uniform ideal bound | `uniform_bound` gives both displayed inequalities for the full minimax risk. `uniform_convergence` quantifies over every $0<p\le 1/(K+17)$ after a single distance cutoff. `joint_penalty` permits any sequence tending to zero from above. | [Orbit classification](RenewalQEC/DistanceOrbit.lean), [common decoder](RenewalQEC/DistanceShared.lean), [marked sum](RenewalQEC/DistanceMarked.lean), [exact partition](RenewalQEC/DistancePartition.lean), [interior loss](RenewalQEC/DistanceInterior.lean), [binomial tails](RenewalQEC/DistanceMaj.lean), [normalization](RenewalQEC/DistanceEnvelope.lean), [uniform bound](RenewalQEC/DistanceUniform.lean) |
| B.3, S6 | The exact oracle and matched Markov risk roots converge to $H(P)$ and $2\sqrt{hp}$. The strict gap is equivalent to $v\ne p/(h+p)$. `exact_B_log_ratio` proves the logarithmic ratio under B. | [Overlap](RenewalQEC/DistanceOverlap.lean), [one-site maximum](RenewalQEC/DistanceSiteLaw.lean), [ideal likelihood](RenewalQEC/DistanceIdeal.lean), [fractional moments](RenewalQEC/DistanceScore.lean), [root limits](RenewalQEC/DistanceTiltedSite.lean) |
| B.6, joint limit | For every positive sequence $p_m$ tending to zero, `joint_equivalent` proves that $(R_{\rm M}/R^*-1)/[2(h/a)^m/(K-1)]$ tends to one. `joint_crossover` gives the exponential crossover when $(2m+1)p_m$ has a finite limit. | [Endpoint majorities](RenewalQEC/DistanceMajorities.lean), [two-majority probability](RenewalQEC/DistanceEndpointLoss.lean), [oracle endpoint bound](RenewalQEC/DistanceAxisBound.lean), [finite estimates](RenewalQEC/DistanceRateBounds.lean), [exact risks](RenewalQEC/DistanceExactRisks.lean), [normalized limits](RenewalQEC/DistanceVanishing.lean), [joint theorem](RenewalQEC/DistanceJoint.lean) |
| B.6, order of limits | `fixed_ratio` gives the exact small-rate coefficient for every $m \ge 1$, including the exceptional $d=3$ denominator. `low_first` proves the iterated limit $(K+1)/(K-1)$ and `odd_distance_first` proves divergence in reverse order. | [Coincident supports](RenewalQEC/DistanceCoincidence.lean), [iterated limits](RenewalQEC/DistanceOrders.lean) |
| D.1, S8 | Two limsup bounds use the complex spectral radius of the transfer matrix. A strict cross-law gap implies convergence of the common excess. At $K=2,p=0.03$, `four_state_convergence` proves this for every $0\le q\le10^{-4}$. | [Path sum](RenewalQEC/DistancePairing.lean), [oracle floor](RenewalQEC/DistanceChainFloor.lean), [Gelfand formula](RenewalQEC/DistanceSpectral.lean), [rational certificate](RenewalQEC/DistanceCertificate.lean), [four states](RenewalQEC/DistanceFourState.lean) |
| D.1, S9 | For B and the matched Markov prior, there exists a positive readout interval on which the normalized log risk ratio has an eventual positive lower bound. The readout channel is the same for both decoders. | [Clean competitors](RenewalQEC/DistanceDecoder.lean), [boundary sampling](RenewalQEC/DistanceBoundary.lean), [moment test](RenewalQEC/DistanceTilt.lean), [shift classification and gap](RenewalQEC/DistanceMarkov.lean) |
| D.1, sampling bound | The exact KL base on the four sampled words gives the full lower bound on the liminf of the risk roots. At K = 2 and p = 0.03 the bound exceeds 0.33527 times the probability of clean readings on one edge, for the conservative S8 readout interval. | [Entropy identity](RenewalQEC/MethodsBase.lean), [limit inferior](RenewalQEC/MethodsChange.lean), [small-noise and numerical cases](RenewalQEC/MethodsTest.lean) |
| B.3, overlap and endpoint probabilities | The finite oracle sandwich has the manuscript’s factor of two. The tilted identity and exponential concentration hold for the common support. Simultaneous endpoint majorities are exponentially negligible relative to one specified majority for fixed 0 < v < 1. | [Overlap.sandwich](RenewalQEC/MethodsOverlapPair.lean), [Overlap.exact_tilt](RenewalQEC/MethodsOverlapTilt.lean), [Overlap.weak_law](RenewalQEC/MethodsOverlapWindow.lean), [Ends.geometric](RenewalQEC/MethodsTwoTail.lean) |
| B.6, divergent product | Along every positive sequence p → 0 with dp → ∞, the Markov risk ratio diverges, its logarithm divided by dp tends to 1/8 and the ideal minimax penalty tends to zero. | [LargeProduct.diverges](RenewalQEC/MethodsDiverging.lean) |
| E.4, support of sequential observations | At every positive-probability history, the expected next likelihood ratio equals its current value times the candidate probability of the true support. | [Update.candidate and Update.mixture](RenewalQEC/MethodsUpdate.lean) |
| A.5.3, independent spatial backgrounds | The leading law may have different lower-order corrections in each round. The class probabilities, uniform oracle bound, relative minimax obstruction and subcritical crossing in the invariant cases survive those corrections. | [Spatial.leading](RenewalQEC/MethodsDressed.lean), [Spatial.orders](RenewalQEC/MethodsSpatialOrder.lean), [Spatial.survives](RenewalQEC/MethodsSpatialFloor.lean), [Spatial.exact_crossing](RenewalQEC/MethodsSpatialCrossing.lean), [Spatial.independent](RenewalQEC/MethodsHyperedges.lean) |
| A.5.1, finite noisy crossing | The weight-m error is bounded uniformly in v by the leading scale times an explicit linear function of p and q. On every interior compact interval straddling the subcritical root, stationary waiting laws have identical noisy calibration records and a unique converging decision threshold for all sufficiently small rates along the prescribed sequence. | [Readout.expansion](RenewalQEC/MethodsThin.lean), [Readout.simple](RenewalQEC/MethodsRootSlope.lean), [Interp.crossing](RenewalQEC/MethodsPerturbed.lean), [Readout.stationary_crossing](RenewalQEC/MethodsNoisyCrossing.lean) |
| A.3 and B.1, fixed-distance rate | Every fixed horizon and odd distance has linear error in p about the low-rate minimax limit. This also holds on the three-site proportional plateau at fixed c ≥ 1. The constants may depend on all fixed parameters. | [Finite dual](RenewalQEC/MethodsPrice.lean), [one-sided signs](RenewalQEC/MethodsRight.lean), [removable singularities](RenewalQEC/MethodsRemovable.lean), [minimax regularity](RenewalQEC/MethodsFinite.lean), [code rates](RenewalQEC/MethodsCodeRate.lean), [split margins](RenewalQEC/MethodsSix.lean), [uniform decoder bound](RenewalQEC/MethodsSplitRisk.lean) |
| G.1, counting records | At odd distance, labelled boundary histories with one count vector give distinct clean records. Two count vectors share records exactly when related by an endpoint shift. The record count for an orbit is the multinomial coefficient. | [Assignments](RenewalQEC/MethodsHistogram.lean), [boundary records](RenewalQEC/MethodsRecordCounts.lean) |
| A.1 and G.1, sorting disagreements | For two binary tables with positive oracle risks, trading normalized margins in decreasing benefit-to-cost order is minimax among randomized rules. At most one crossing entry needs randomization. Proportional gap pairs may be pooled. | [Crossing formula](RenewalQEC/MethodsCrossing.lean), [all decoders](RenewalQEC/MethodsTradeoff.lean), [grouping](RenewalQEC/MethodsGrouped.lean) |
| G.1, computational identities | Walsh inversion with categorical mechanisms, the logical-zero tie convention, the selector, optimality of the equal mixture for average absolute risk, and the common-denominator risk formulas. | [Walsh transform](RenewalQEC/DistanceWalsh.lean), [policies](RenewalQEC/DistancePolicies.lean), [separate numerical reproduction](../REPRODUCIBILITY.md) |

The S5 proof evaluates the Bayes risk of each nonnegative mixture using the full syndrome record. Three choices of weights give a lower bound for every decoder and a randomized rule with the same limiting risk. [DistancePatterns](RenewalQEC/DistancePatterns.lean) proves the large-distance equivalent of the penalty. [DistancePersistence](RenewalQEC/DistancePersistence.lean) proves that positive-mass records with opposite decisions persist and that taking distance large at fixed rate makes the Markov-to-oracle risk ratio diverge under B.

[DisjointCSS](RenewalQEC/DisjointCSS.lean) derives the observable block statistics and distinct logical classes from a CSS check table for Proposition S3. In the general bound, `Geometry` states the code properties explicitly. The measured blocks are disjoint, their endpoint statistics are observable, and the logical support admits a quiet history and a simultaneous interior pulse with the same observations and different labels. No independence between the support and the selected checks is required. `checkerboard_injective` checks the disjoint square coordinates. [DistanceSlopes](RenewalQEC/DistanceSlopes.lean) proves the first-order coefficient $3w/8$ of $-\log\eta$ at ideal readout. [DistancePatch](RenewalQEC/DistancePatch.lean) proves convergence with $\lfloor(d-1)/2\rfloor^2$ such checks if $dp/\log(1/p)$ diverges as $p$ decreases to zero.

B.2 includes both constructions. The manuscript's equal-prior decoder maximizes the sum of the two class masses. [Class margins](RenewalQEC/DistanceClassPenalty.lean) and the [sum over opposite winning histories](RenewalQEC/DistanceClassCharge.lean) give the [finite inequalities and uniform convergence](RenewalQEC/DistanceClassUniform.lean) for that rule directly. The other construction compares the best individual history supporting each oracle decision at a disagreement. Both proofs use the same endpoint count. Neither establishes a runtime guarantee.

The joint proof evaluates the two risks on the same full experiment. The interior losses cancel exactly. On the endpoint histories, the Markov decision is the XOR of two majorities. Weighting each history by two to the number of last-endpoint faults bounds the simultaneous-majority probability by $2(15/16)^m$ times the leading term whenever $h \ge 16p$. This avoids any fixed-rate approximation inside the joint limit.

The [explicit S9 interval](RenewalQEC/DistanceNumericalGap.lean) holds for every $0 \le q \le 10^{-23000}$ at $K=2$, $p=0.03$. Lean proves the [sampling and oracle inequalities](RenewalQEC/DistanceNumericalTilt.lean), [bounds on all four even shifts](RenewalQEC/DistanceNumericalShifts.lean) and [both readout tests](RenewalQEC/DistanceNumericalRate.lean). It obtains a positive eventual lower bound on the normalized log risk ratio. The separate $10^{-4}$ certificate belongs to S8.

For the odd rotated patch, the [noisy record](RenewalQEC/MethodsPatchRecord.lean) uses independent Bernoulli flips before the exact last readout. The [pulse comparison](RenewalQEC/MethodsPatchBound.lean) proves the finite bound with $m^2$ checks at $d=2m+1$. [The two limits](RenewalQEC/MethodsPatchLimits.lean) give a bound $\exp(-ad^2+bd)$ for some $a>0$ at fixed rates and convergence at ideal readout when $dp/\log(1/p)$ diverges as $p$ falls to zero.

### Limits of coverage

* Proposition S3 uses the stated geometry for an arbitrary CSS family. For the odd rotated patch, the [coordinate construction](RenewalQEC/MethodsPatchChecks.lean) specifies the plaquettes and the weight-two boundary checks. [Column parity](RenewalQEC/MethodsPatchColumns.lean) gives the [exact X distance](RenewalQEC/MethodsPatchDistance.lean). The proof works in the X-error sector with the terminal column parity as the logical label. This construction does not depend on a circuit file.
* Experiment 25 evaluates the circuit instances using Python and Stim. Lean proves the mathematical transform and policy identities without certifying the circuit extraction, the executable implementation or the individual entries of Table S3.

## Architecture

The reusable modules in `RenewalQEC/MathlibExt/` support the original eleven paper modules shown below. The growing-distance modules build on `BayesDecision` and are listed in the Supplement B table.

```text
Mathlib v4.30.0 ──┬──► RenewalQEC/MathlibExt/RenewalProcess.lean      (1,156 lines)
                  │       ├─► ThreeRoundWitness ───────────────────────┐
                  │       ├─► TwoRoundSwitching                        │
                  │       ├─► HorizonNonIdentifiability                ├─► SyndromeIdentification ──┐
                  │       └─► CSSNonIdentifiability ─► CSSRelativeRisk │                            │
                  │                 └─► NoisySyndromeCSS ──────────────┼─► TerminalReadoutCSS       │
                  │                        └─► SpatiallyCorrelatedCSS  │                            │
                  │                              └─► LinearCorrelatedPairsCSS                       │
                  ├──► RenewalQEC/MathlibExt/BayesDecision.lean        │  (603 lines)               ├─► FiniteSampleCertification
                  └──► RenewalQEC/MathlibExt/FiniteHoeffding.lean      │  (268 lines)               │
                          └────────────────────────────────────────────┴────────────────────────────┘
```

### Layer 1 — Reusable Mathematical Machinery (`RenewalQEC/MathlibExt/`)

| Module | Lines | What It Provides | Used By |
| :--- | :---: | :--- | :--- |
| [`MathlibExt/RenewalProcess.lean`](RenewalQEC/MathlibExt/RenewalProcess.lean) | 1,156 | Discrete-time stationary waiting-time laws (`WaitingTimeLaw`), discrete renewal equation (`returnProb`), constructive finite-support dead-time laws (`twoPointPMF`, `deadTimeWaitingLaw`), general finite-set Möbius inversion (`mobiusWord`, `sum_mobiusWord_filter_subset`), exact inclusion–exclusion finite-horizon word laws (`subsetProb`, `wordProb`, `multiWordProb`), and closed forms for `T = 2`, `T = 3`, horizon `T = K`, and `T = K + 1`. | All 11 domain modules |
| [`MathlibExt/BayesDecision.lean`](RenewalQEC/MathlibExt/BayesDecision.lean) | 603 | Randomized and deterministic decoders (`RandomizedDecoder`, `deterministicDecoder`), unconditional risk (`risk`), Bayes-optimal risk (`bayesRisk`), nonnegative & strict-positivity characterization of truncation regret (`truncation_regret_nonneg`, `truncation_regret_pos_iff`, Main Eq. (6)), Bayes-optimal decoder existence (`exists_bayesOptimal_decoder`), **Lemma S1** (`minimax_single_record_two_law`, `lemma_S1_asymptotic_relative_risk`), expected Bayes regret identity (`expected_bayes_regret_identity_nonneg`, SI F.4), **Theorem S14** joint-event paired & marginal risk-matrix inequalities (`theorem_S8_uncertain_risk_paired_event`, `theorem_S8_uncertain_risk_marginal_event`, SI E.5), **Proposition S9** model-free reference-decoder disagreement safety bound (`prop_S4_reference_disagreement_bound`, SI E.6), and compactness of the randomized-decoder simplex (`exists_min_over_randomizedDecoders`). | `ThreeRoundWitness`, `TwoRoundSwitching`, `HorizonNonIdentifiability`, `CSSRelativeRisk`, `SyndromeIdentification`, `NoisySyndromeCSS`, `TerminalReadoutCSS`, `SpatiallyCorrelatedCSS`, `LinearCorrelatedPairsCSS` |
| [`MathlibExt/FiniteHoeffding.lean`](RenewalQEC/MathlibExt/FiniteHoeffding.lean) | 268 | Measure-theoretic sub-Gaussian wrapper around Mathlib's `HasSubgaussianMGF` for independent `[-1, 1]`-valued calibration shots: one-sided and two-sided Hoeffding bounds (`hoeffding_mean_ge_le`, `hoeffding_mean_abs_gt_le`), simultaneous `1 - α` union bound across `J ≥ 1` moments at radius $\varepsilon_N = \sqrt{2\log(2J/\alpha)/N}$ (`hoeffding_simultaneous_moments`), and one-sided midpoint misclassification bounds (`hoeffding_midpoint_misclassification_upper`, `hoeffding_midpoint_misclassification_lower`). | `FiniteSampleCertification` |

### Results by statement

Use [the result inventory](CURRENT.md#numbered-results) for theorems, corollaries, propositions and lemmas, and [the equation inventory](CURRENT.md#equations-and-displays) for calculations within proofs. The labels remain useful when a Lean identifier contains a different number.

### Noisy three-round calibration budget

[The sample-size theorem](RenewalQEC/SequentialNoisyBudget.lean) proves that for either witness law, at $q_L=0.05$ and $q_R=0.10$, every $N \ge 66{,}228{,}968$ yields a probability of at least $19/20$ that the feasible set includes the truth and the interval for the all-zero record certifies the correct decision. It assumes bounded independent shots for each of the five moments with the stated expectations. It uses two Hoeffding radii, one for the sample and one for a candidate, and proves [parameter bounds](RenewalQEC/SequentialBox.lean) by squared inequalities. [Eight word bounds](RenewalQEC/SequentialWordBox.lean) and [both readout channels](RenewalQEC/SequentialSideBox.lean) give outward rational intervals and [kernel-checked signs](RenewalQEC/SequentialBoxSigns.lean). This independent enclosure proves sufficiency without a minimality claim or assumptions about Python rounding.

### Risk matrices and independent validation

[Theorem S14](RenewalQEC/SequentialUncertain.lean) combines the anytime event with a simultaneous matrix event on the same probability space. The bounds allow data-dependent selection of both time and decoder. [The Bernoulli product](RenewalQEC/SequentialCounts.lean) yields the count law from independent indicators. [One-sided Clopper–Pearson limits](RenewalQEC/SequentialIntervals.lean) are defined by inverting exact binomial tail tests. [The allocation proof](RenewalQEC/SequentialMatrix.lean) uses the diagonal zero convention and allows dependent cells. [The resulting certificates](RenewalQEC/SequentialCertificates.lean) prove the sum of the calibration and risk error budgets for either preselected construction. [Proposition S9](RenewalQEC/ReferenceDeployment.lean) bounds the probability of unsafe deployment conditional on frozen rules and fresh independent validation. It covers measurable record and label spaces with measurable label equality. The [finite-table version](RenewalQEC/SequentialValidation.lean) uses the same one-sided confidence limit.

## Supplement F methods

- **Constrained calibration in E.2.** The [positive tangent cone](RenewalQEC/MethodsTangent.lean) for the two five-parameter sources is exactly the half-space of nonnegative lag-one directions. The proof uses actual waiting-time feasibility. The [Fisher projection](RenewalQEC/MethodsProjection.lean) is unique for a coercive symmetric information form with the indicated dual normal. [Stability](RenewalQEC/MethodsFitLimit.lean) bounds the displacement of a local fit from the projected quadratic optimum. The [five-dimensional score CLT and projected limit](RenewalQEC/MethodsScoreCLT.lean) assume centered iid score contributions with finite second moments, a Gaussian target with matching directional variances, and a local quadratic approximation valid at the fit and the projected point with probability tending to one. The [half-mass result](RenewalQEC/MethodsBoundaryLaw.lean) uses a nondegenerate normal coordinate. Convergence of exact boundary-hit frequencies requires a separate active-set argument. The next two steps specialize this argument to the exact likelihood.
- **The exact 64-cell experiment.** [Cell probabilities](RenewalQEC/MethodsCells.lean) are the sum over the two logical classes with both readout boundaries ideal. [Five moments](RenewalQEC/MethodsBoundaryMoments.lean) have a [differentiable inverse](RenewalQEC/MethodsRecover.lean). The first and second left means identify the left readout attenuation and the data rate. Three cross moments then identify the right attenuation and both returns. [Full record support](RenewalQEC/MethodsSupport.lean) and injectivity of the derivative imply [positive-definite Fisher information](RenewalQEC/MethodsFisher.lean). The [weighted score](RenewalQEC/MethodsInfluence.lean) has mean zero and covariance equal to the inverse information. [`three_round_fit`](RenewalQEC/MethodsScores.lean) instantiates the projected-limit theorem for iid shots, given local fit hypotheses.
- **Decoder calculations.** The [trellis identities](RenewalQEC/MethodsTrellis.lean) and [leave-one-out update](RenewalQEC/MethodsCavity.lean) equate the normalized message with a sum over all hidden paths and show independence from the omitted input. The [binary tie rule](RenewalQEC/MethodsTolerance.lean) has an explicit excess-risk bound for exact normalized inputs. These statements exclude floating-point safeguards.
- **Stopping after one shot.** A [two-law example](RenewalQEC/MethodsDelayedValue.lean) has zero one-shot gain and a two-shot gain of 1/16. A zero one-shot value alone cannot certify that further calibration is useless.
- **Value of information.** For a finite calibration action [the expected reduction in regret](RenewalQEC/MethodsValue.lean) is itself the regret across the possible posterior mean tables. It vanishes exactly when every deployment record admits a common optimal class across all positive-probability outcomes. The [risk matrix](RenewalQEC/MethodsLibrary.lean) has the same characterization with a single decoder choice. [Batch and action selection](RenewalQEC/MethodsBatch.lean) includes the zero-gain result for arbitrary independent repetitions of uninformative observations.
- **Global maximum likelihood at the two boundary sources.** [Uniform likelihood expansion](RenewalQEC/MethodsUniformLikelihood.lean), [global localization](RenewalQEC/MethodsLocalize.lean) and [attainment and projection](RenewalQEC/MethodsOptimizer.lean) remove the local fit assumptions. The [empirical fluctuation](RenewalQEC/MethodsTight.lean) is tight. With probability tending to one all 64 cells occur and a global maximizer exists. The [estimator](RenewalQEC/MethodsMLE.lean) depends only on the table and uses a fixed fallback if no maximum exists. [`Shots.boundary_mle`](RenewalQEC/MethodsConstrained.lean) proves weak convergence of the root-N error to the Fisher projection of an [explicit Gaussian](RenewalQEC/MethodsGaussian.lean) with inverse-information covariance. The immediate-return coordinate of that limit has mass 1/2 at zero. A separate [first-order condition](RenewalQEC/MethodsResidual.lean) rules out interior optima for a strictly negative efficient score away from a shrinking interval. [Sign control](RenewalQEC/MethodsActive.lean) and [`Shots.hit_limit`](RenewalQEC/MethodsHits.lean) prove that the probability of an *exact* zero estimate tends to 1/2, a conclusion that weak convergence alone would not imply. Both results concern exact optimization.
- [Capped hazards](RenewalQEC/MethodsAge.lean) give the exact two transition matrices, their normalization, and equality of the hidden-state contraction and the age-based renewal likelihood for every finite word, including its terminal censored gap. This holds for any initial distribution. The comonotone mixture has the two prescribed marginals.
- [Stationary projection](RenewalQEC/MethodsMarkov.lean) proves that conditioning the block law on a context and shifting it preserves every stationary block probability at every step. Zero-mass contexts may use a deterministic fallback. The proof uses exact reals.
- [Binary linear program](RenewalQEC/MethodsLP.lean) proves equivalence with randomized relative minimax decoding when both oracle risks are positive. Restricting the sum to records gives a lower bound. An explicit example gives two individual optima of $3/8$ and a joint optimum of $1/2$.

- [Posterior acquisition](RenewalQEC/MethodsAcquisition.lean) characterizes zero regret by the existence of a common maximizing class at each record. It proves the exact disagreement filter and zero expected gain from observations with the same likelihood for all supported candidates.

### Validation scores and fitted curves


[Order selection](RenewalQEC/OrderSelection.lean) specifies the rule in H.2 and checks each branch, including the threshold ties. The gain is measured in nats. No inference about logical risk follows from the selected order alone.
[MethodsEmpirical](RenewalQEC/MethodsEmpirical.lean) proves that the absolute change in validation error from a single edit is bounded by the fraction of predictions it changes. Two additions can have zero individual scores and jointly change every prediction. Separate algebraic results give the fitted crossover, suppression ratio, round recurrence and reset contrast. These identities do not establish that an empirical curve fits the data.

## Scope Notes

Three risk lemmas return an assumed positive margin as one of five conclusions. Their other conclusions include substantive risk bounds. For Theorem S2 and the distance-preserving case of Proposition S2, [`PaperResults.readoutMargin`](RenewalQEC/PaperResults.lean) derives the positive interval from the crossing. For Theorem S3 use [`term_boundary_signs`](RenewalQEC/TerminalReadoutCSS.lean). See [the statement checks](#statement-checks) for the screening procedure.


- The [source inventory](CURRENT.md) pairs the mathematical claims with Lean statements and gives their scope. Theorem S12 uses observation masses. Theorem S13 also has a proof for measurable observation spaces. Proofs about idealized models do not certify circuit extraction, floating-point routines, or measured outcomes.
- For S3(i), [the per-round barrier](RenewalQEC/TerminalReadoutCSS.lean) applies to every admissible history of cost at most $m$ with the required terminal syndrome. [The summed bound](RenewalQEC/MethodsTerminalOrder.lean) is uniform in recurrence and includes destructive readout. Dividing by $p^{m+1}$ gives a vanishing contribution if $q^K/p$ tends to zero.
- In Proposition S2(i), [the finite estimate](RenewalQEC/LinearCorrelatedPairsCSS.lean) bounds the mass of a nonempty net pair history by $B p^2(p+q)$. [Subtracting the probability of no firings](RenewalQEC/MethodsPreserving.lean) also accounts for pair faults that cancel within a round. Their total contribution, including all other histories with a pair firing, is $o(p^2)$ for finite readout scaling. The [unique finite-rate switch](RenewalQEC/MethodsPreservingCrossing.lean) on each interior interval straddling the subcritical root converges to the same threshold as without pairs.
- For Proposition S2(ii), `linearPairs_collapse_rate` gives two-sided linear bounds for both oracle risks, a witness mass bound of order $p^2+p q^K$, and a relative excess bound of order $p+q^K$ for every randomized decoder. It permits any sequence of recurrence probabilities eventually bounded away from one, including $v_A=p$. The proof checks every intermediate round separately for a sole pair fault.
- **A.4, compact interval in Theorem 2.** For $A=N_0$, $B=N_{\ell(\bar L)}$, the leading maximum is $(1-v)^m\max(A(1-v),Bv)$. On $[\varepsilon,1-\varepsilon]$ this is at least $\varepsilon^m AB/(A+B)$. The [uniform error estimate](RenewalQEC/MethodsCompact.lean) subtracts at most $Mp$ after rescaling. The [distance-five counterexample](RenewalQEC/MethodsRep5.lean) disproves the larger constant in the earlier draft. The unique crossing and the theorem remain valid.
- **Two boundary records in Proposition S2(iii).** [Time reversal](RenewalQEC/MethodsReversal.lean) preserves the exact class masses on the two records for any identical independent background step law. The reversed prefix is the terminal error XOR the complementary prefix. Thus the intermediate mismatches are permuted, the terminal correction is unchanged, and the two records have the [same leading coefficients](RenewalQEC/MethodsBoundary.lean) uniformly in recurrence. The weighted excess inequalities add before taking the worst law. Under the same hypotheses, [`linearPairs_two_record_bound`](RenewalQEC/LinearCorrelatedPairsCSS.lean) proves the stronger relative lower bound $2ab/((a+b)B_{\rm lin})$ in the limit inferior. This factor of two concerns the bound only. The exact three-site limit is unchanged.
- The linear-pair emergence theorem (`prop_S4_distance_reducing_order_p_counterexample`) explicitly assumes a common logical coset for matching pairs (`e ⊕ e₀ ∈ S_X`, [automatic](RenewalQEC/MethodsPairCosets.lean) for $k = 1$ with even-weight $X$-stabilizers). For the three-qubit example the [finite model](RenewalQEC/DistancePairModel.lean) adds an independent pair at rate $p/2$ on sites 0 and 1 in every round. Its site law is proved equal to the renewal source. [First-order expansion](RenewalQEC/DistancePairLeading.lean), [record classification](RenewalQEC/DistancePairSupport.lean), and [mixture risks](RenewalQEC/DistancePairRisk.lean) yield [both oracle coefficients and the exact minimax limit](RenewalQEC/DistancePairLimit.lean) for arbitrary $K \ge 2$ and vanishing nonnegative readout rates. The table uses two adjacent checks and the first terminal bit as label. [Uniform lower bounds](RenewalQEC/MethodsPairFloors.lean) hold for every randomized recovery up to any fixed slack in the coefficients. [The restricted minimax limits](RenewalQEC/MethodsBoundaryExcess.lean) give $1/6$ for one boundary record and $1/3$ for both. The upper bound uses the same randomized rule on both records. For $K=2$ and $q=\sqrt{p}$ the [first correction](RenewalQEC/MethodsPairDerivative.lean) to each normalized winning margin is $-3q/2$. The [strict counterexample](RenewalQEC/MethodsPairStrict.lean) chooses the pair class with probability $1/3$ on each boundary record. Both laws then incur strictly less than $p/6$ on each record for all sufficiently small positive $p$.
- **Absolute minimax excess for the full experiment.** For every fixed $K\ge 2$ the [exact leading term](RenewalQEC/MethodsPairAbsolute.lean) is $p/3+o(p)$ along every positive data-rate and nonnegative readout-rate sequence tending to zero. For $K=2$, $q=\sqrt p$, the [full-table excess](RenewalQEC/MethodsPairGlobal.lean) is strictly below $p/3$ for both laws with a [common randomized rule](RenewalQEC/MethodsPairPolicy.lean). The proof retains the exact readout channel in a [one-event approximation](RenewalQEC/MethodsPairApprox.lean), sums [the ambiguous terminal sector](RenewalQEC/MethodsPairSector.lean), and bounds the change in the decision and oracle risks over all 64 records.
- For the proportional plateau, [the path model](RenewalQEC/DistancePlateauModel.lean) uses the original `experiment` with $v_A=p$, $v_B=3/4$ and $q=cp$. [Kernel evaluation](RenewalQEC/DistancePlateauGrid.lean) checks all 64 records, both labels and all paths. [Per-path bounds](RenewalQEC/DistancePlateauBounds.lean) and [class limits](RenewalQEC/DistancePlateauLimits.lean) give [mixture limits](RenewalQEC/DistancePlateauRows.lean) for every fixed $c \ge 1$, including ties at one. The [collision partition](RenewalQEC/DistanceCollisionGrid.lean) gives four records per family. The [six cellwise limits](RenewalQEC/DistanceCollisionTable.lean) include all three minima for each law even for $0 \le c < 1$. On the plateau the oracle coefficients are $21$ and $27/4$. [The dual argument](RenewalQEC/DistancePlateau.lean) yields the exact $10/71$ relative minimax limit. In the same experiment, [equal-prior decoding](RenewalQEC/DistanceAverageGap.lean) has limiting worst-case relative excess $5/18$. This proves a strict separation even though that decoder minimizes average absolute risk.
- Theorem S12 allows countably many observation values and a predictable action chosen from the full observed history. A direct bound on the probability of the first failed likelihood test proves the confidence guarantee simultaneously over every finite time. A zero numerator and denominator triggers abstention. The proof allows arbitrary data-dependent selection of the time and the randomized decoder. Its guarantee is on the joint event of certification and excessive risk.
- The recursive proof of Theorem S13 uses discrete observation kernels, a finite nonempty action set, positive costs, and positive error allowance in the finite formula. At [zero error](RenewalQEC/SequentialZeroError.lean), any acceptance event impossible under B must also have zero probability under A at finite expected counts. The common policy may use a private random tape on an arbitrary probability space. Expected counts and stopped event probabilities are defined through their finite-horizon limits. A variational binary test proves the information inequality by induction on the horizon, followed by integration over the tape and passage to the limit. It requires termination under A, finite expected counts under A, and the stated error and abstention bounds. The second proof below handles general densities. The Python code checks numerical instances. Circuit evaluations, approximate decoding benchmarks, and hardware results are empirical claims.

- **Theorem S13 for measurable observations.** [`Transcript.Plan` and `Draws`](RenewalQEC/GActions.lean) describe stopped histories including private randomness. The transcript space consists of finite histories, as both laws terminate almost surely. No deterministic bound on duration is imposed. A prefix retains the tape, freezes after completion, and updates by the common plan from the current prefix, predictable action and observed value. `Draws` specifies the conditional observation law by integration of nonnegative tests. [`prefixes`](RenewalQEC/GPrefixLaw.lean) and [`density`](RenewalQEC/GStoppedLaw.lean) derive the likelihood ratio, assuming only the forward direction of absolute continuity. [Nonnegative](RenewalQEC/GRewards.lean) and [signed rewards](RenewalQEC/GRewardMean.lean) prove the expectation identity from finite expected visit counts and integrable action log densities. [`identity`](RenewalQEC/GTranscriptKL.lean) proves the stopped log-density formula almost surely and equality of its expectation to both transcript KL and the count-weighted sum of action KLs. [Binary testing](RenewalQEC/GBinaryEvent.lean), [price conversion](RenewalQEC/GAcquisition.lean) and [`S11`](RenewalQEC/GDecisionCost.lean) give the bound for disjoint acceptable output sets, including randomized recovery rules. The finite formula forces strictly positive best information per cost. [`zero_error`](RenewalQEC/GDecisionCost.lean) needs neither the finite-count nor the integrable-log condition.

---

## Directory Layout

```text
lean/
├── RenewalQEC.lean                          # Public umbrella import
├── RenewalQEC/
│   ├── MathlibExt/                          # Reusable Mathlib-style foundations (3 files, 2,027 lines)
│   │   ├── RenewalProcess.lean              #   Waiting-time laws, renewal equation, Möbius word laws
│   │   ├── BayesDecision.lean               #   Lemma S1, Thm. S14, Prop. S9, truncation & Bayes regret
│   │   └── FiniteHoeffding.lean             #   Sub-Gaussian Hoeffding bounds & simultaneous union bound
│   ├── ThreeRoundWitness.lean               # Main Eq. (2), Witness Laws A & B, Corollary S1 (SI A.2)
│   ├── TwoRoundSwitching.lean               # Theorem S1 (thm:switch), split-syndrome reversal (SI A.2)
│   ├── HorizonNonIdentifiability.lean       # Main Theorem 1 (thm:general_d), exact limit 10/(21K - 7) (SI A.3)
│   ├── CSSNonIdentifiability.lean           # Main Theorem 2 (thm:css_universal), arbitrary-rate CSS (SI A.4)
│   ├── CSSRelativeRisk.lean                 # Corollary S2 (cor:css_relative_risk), spatial union bound (SI A.4)
│   ├── NoisySyndromeCSS.lean                # Theorem S2, Corollary S3 (3-level), 10/71 plateau (SI A.5.1)
│   ├── TerminalReadoutCSS.lean              # Theorem S3 (destructive terminal data-qubit readout, SI A.5.2)
│   ├── SpatiallyCorrelatedCSS.lean          # Theorem S4 (correlated background + combined, [[5,1,5]], SI A.5.3)
│   ├── LinearCorrelatedPairsCSS.lean        # Proposition S2 (linear-pair trichotomy, [[3,1,3]] Θ(p), SI A.5.3)
│   ├── SyndromeIdentification.lean          # Propositions S7–S8 (SI E.1), SI E.2 cone, SI H.1 Spitz
│   ├── Methods*.lean                       # A.1–6, E.2, E.4, F.1–4 and B
│   ├── Burst.lean                          # A.6.2, matched adjacent law and first-order word limits
│   ├── DisjointCSS.lean                    # Proposition S3, disjoint check geometry
│   ├── StripExterior.lean                  # Proposition S6, known exterior laws
│   ├── PaperResults.lean                   # Joint statements and concrete witnesses
│   ├── Sequential*.lean                    # S11–S14, Proposition S9, calibration and validation
│   ├── Rate*.lean                          # B.5, finite bounds and asymptotic rates
│   ├── Interval*.lean                      # Theorem 3, including both directions of the interval cutoff
│   ├── Distance*.lean                      # 73 distance modules and 15 for Supplement A
│   └── FiniteSampleCertification.lean       # Theorem S11 (thm:supp_interval, SI E.3), N = 22,112 (SI E.2)
├── Audit/
│   ├── StatementChecks.lean                # Structural screen and controls
│   └── RenewalQECAxiomAudit.lean            # #print axioms audit for 3862 audited declarations
├── scripts/
│   ├── check_statements.py                  # Inspect public and private theorem types
│   ├── check_axioms.py                      # Checks the audit against the allowed axioms
│   ├── check_manuscript.py                  # Map source labels to audited Lean results
│   └── check_lean_placeholders.py           # Scans all 762 files for sorry/admit/custom axioms
├── lakefile.lean                            # Pinned Lean 4 / Mathlib v4.30.0 package config
├── lake-manifest.json                       # Exact dependency lockfile
├── lean-toolchain                           # leanprover/lean4:v4.30.0
└── README.md                                # This guide
```
