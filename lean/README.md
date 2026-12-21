# Lean 4 Formalization — Temporal Fault Memory & Local Noise Calibration in QEC

Self-contained Lean **4.30.0** / Mathlib **`v4.30.0`** formalization accompanying:

> ***Temporal fault memory and the limits of local noise calibration in quantum error correction*** — Aurélien Pélissier (2026)

The original proofs cover the main theorems and selected supplementary results on identifiability, noisy checks, calibration and logical risk. The [Supplement F extension](#supplement-f) covers the five numbered results on growing distance and noisy readout. Its proof map records additional asymptotic statements and the boundary with the numerical work. The theorem ledger below preserves the original Lean names.

---

## Quick Verification

Install [Elan](https://github.com/leanprover/elan), then run from this directory (`lean/`):

```bash
# 1. Fetch prebuilt Mathlib v4.30.0 oleans (fast; avoids building Mathlib from source)
lake exe cache get

# 2. Build the entire library with warnings treated as errors
lake build --wfail

# 3. Run the ledger and reject missing results or unexpected dependencies
python3 scripts/check_axioms.py

# 4. Scan all 101 owned Lean sources for proof placeholders and custom axioms
python3 scripts/check_lean_placeholders.py
```

---

The audit covers 703 declarations. Run `lake env lean Audit/RenewalQECAxiomAudit.lean` to print individual dependencies. The allowed set is `propext`, `Classical.choice` and `Quot.sound`.

## Supplement F

The 63 Supplement F modules contain 431 audited declarations in `RenewalQEC.Distance`. Supplement A reuses this framework in six plateau modules and five linear-pair modules. Start with [S9](RenewalQEC/DistanceReduction.lean) and [Proposition S5 and Theorems S10–S12](RenewalQEC/DistanceTheorems.lean). The five numbered results use the physical parameters and finite experiments. None requires a user-supplied risk estimate, count of ambiguous records, likelihood-ratio moment bound or spectral inequality.

### Model and conventions

[DistanceWaiting](RenewalQEC/DistanceWaiting.lean) proves that prefix parities and the terminal bit are bijective coordinates on the original fault words. `waiting_source` derives their masses from the constructive dead-time waiting law. [DistanceEndpoints](RenewalQEC/DistanceEndpoints.lean) proves normalization of the source and the full readout experiment.

[DistanceChain](RenewalQEC/DistanceChain.lean) uses $n$ edges and $d=n+1$ sites. Each intermediate parity check compares neighbors. The terminal record stores exact parity differences to site zero, and the hidden label is that site's terminal bit. [DistanceDecoder](RenewalQEC/DistanceDecoder.lean) defines the likelihood decision and its risk under a possibly different law. A tie selects logical zero. The common-risk objective takes the infimum over randomized rules. `minimax_attained` proves existence of an optimizer.

### Proof map

| Result | What the Lean statement establishes | Where to follow the proof |
| --- | --- | --- |
| F.1, S9 | At $d=2m+1$, the limit of the full relative minimax risk is $10/(21K-7)$ for $m=1$ and $4r/[(K-1)4^r+2r+2K+4]$ for $r=m+1$ otherwise. | [Classification](RenewalQEC/DistanceConflict.lean), [counting](RenewalQEC/DistanceIndex.lean), [split coefficients](RenewalQEC/DistanceSplitLimit.lean), [negligible tails](RenewalQEC/DistanceSmall.lean), [uniform singleton records](RenewalQEC/DistanceUniformRows.lean), [mixture risks](RenewalQEC/DistanceMixture.lean), [minimax bounds](RenewalQEC/DistanceDual.lean), [S9](RenewalQEC/DistanceReduction.lean) |
| F.2, Proposition S5 | For disjoint checks, the full-table excess is at most $\eta^M/s^d$ and tends to zero when $M/d$ diverges. | [Endpoint law](RenewalQEC/DistanceEndpoints.lean), [logical support pairing](RenewalQEC/DistanceReadoutTable.lean), [block distribution](RenewalQEC/DistanceDisjoint.lean), [finite bound](RenewalQEC/DistanceSpatial.lean), [family limit](RenewalQEC/DistanceTheorems.lean) |
| F.2, uniform ideal bound | `uniform_bound` gives both displayed inequalities for the full minimax risk. `uniform_convergence` quantifies over every $0<p\le 1/(K+17)$ after a single distance cutoff. `joint_penalty` permits any sequence tending to zero from above. | [Orbit classification](RenewalQEC/DistanceOrbit.lean), [common decoder](RenewalQEC/DistanceShared.lean), [marked sum](RenewalQEC/DistanceMarked.lean), [exact partition](RenewalQEC/DistancePartition.lean), [interior loss](RenewalQEC/DistanceInterior.lean), [binomial tails](RenewalQEC/DistanceMaj.lean), [normalization](RenewalQEC/DistanceEnvelope.lean), [uniform bound](RenewalQEC/DistanceUniform.lean) |
| F.3, S10 | The exact oracle and matched Markov risk roots converge to $H(P)$ and $2\sqrt{hp}$. The strict gap is equivalent to $v\ne p/(h+p)$. `exact_B_log_ratio` proves the logarithmic ratio under B. | [Overlap](RenewalQEC/DistanceOverlap.lean), [one-site maximum](RenewalQEC/DistanceSiteLaw.lean), [ideal likelihood](RenewalQEC/DistanceIdeal.lean), [fractional moments](RenewalQEC/DistanceScore.lean), [root limits](RenewalQEC/DistanceTiltedSite.lean) |
| F.3, joint limit | For every positive sequence $p_m$ tending to zero, `joint_equivalent` proves that $(R_{\rm M}/R^*-1)/[2(h/a)^m/(K-1)]$ tends to one. `joint_crossover` gives the exponential crossover when $(2m+1)p_m$ has a finite limit. | [Endpoint majorities](RenewalQEC/DistanceMajorities.lean), [two-majority probability](RenewalQEC/DistanceEndpointLoss.lean), [oracle endpoint bound](RenewalQEC/DistanceAxisBound.lean), [finite estimates](RenewalQEC/DistanceRateBounds.lean), [exact risks](RenewalQEC/DistanceExactRisks.lean), [normalized limits](RenewalQEC/DistanceVanishing.lean), [joint theorem](RenewalQEC/DistanceJoint.lean) |
| F.3, order of limits | `fixed_ratio` gives the exact small-rate coefficient for every $m \ge 1$, including the exceptional $d=3$ denominator. `low_first` proves the iterated limit $(K+1)/(K-1)$ and `odd_distance_first` proves divergence in reverse order. | [Coincident supports](RenewalQEC/DistanceCoincidence.lean), [iterated limits](RenewalQEC/DistanceOrders.lean) |
| F.4, S11 | Two limsup bounds use the complex spectral radius of the transfer matrix. A strict cross-law gap implies convergence of the common excess. At $K=2,p=0.03$, `four_state_convergence` proves this for every $0\le q\le10^{-4}$. | [Path sum](RenewalQEC/DistancePairing.lean), [oracle floor](RenewalQEC/DistanceChainFloor.lean), [Gelfand formula](RenewalQEC/DistanceSpectral.lean), [rational certificate](RenewalQEC/DistanceCertificate.lean), [four states](RenewalQEC/DistanceFourState.lean) |
| F.4, S12 | For B and the matched Markov prior, there exists a positive readout interval on which the normalized log risk ratio has an eventual positive lower bound. The readout channel is the same for both decoders. | [Clean competitors](RenewalQEC/DistanceDecoder.lean), [boundary sampling](RenewalQEC/DistanceBoundary.lean), [moment test](RenewalQEC/DistanceTilt.lean), [shift classification and gap](RenewalQEC/DistanceMarkov.lean) |
| F.5, computational identities | Walsh inversion with categorical mechanisms, the logical-zero tie convention, the selector, optimality of the equal mixture for average absolute risk, and the common-denominator risk formulas. | [Walsh transform](RenewalQEC/DistanceWalsh.lean), [policies](RenewalQEC/DistancePolicies.lean), [separate numerical reproduction](../REPRODUCIBILITY.md) |

The S9 proof evaluates the Bayes risk of each nonnegative mixture using the full syndrome record. Three choices of weights give a lower bound for every decoder and a randomized rule with the same limiting risk. [DistancePatterns](RenewalQEC/DistancePatterns.lean) proves the large-distance equivalent of the penalty. [DistancePersistence](RenewalQEC/DistancePersistence.lean) proves that positive-mass records with opposite decisions persist and that taking distance large at fixed rate makes the Markov-to-oracle risk ratio diverge under B.

For S5, `Geometry` states the code properties explicitly. The measured blocks are disjoint, their endpoint statistics are observable, and the logical support admits a quiet history and a simultaneous interior pulse with the same observations and different labels. No independence between the support and the selected checks is required. `checkerboard_injective` checks the disjoint square coordinates. [DistanceSlopes](RenewalQEC/DistanceSlopes.lean) proves the first-order coefficient $3w/8$ of $-\log\eta$ at ideal readout. [DistancePatch](RenewalQEC/DistancePatch.lean) proves convergence with $\lfloor(d-1)/2\rfloor^2$ such checks if $dp/\log(1/p)$ diverges as $p$ decreases to zero.

The F.2 proof uses a different common rule at disagreements. It compares the best individual history supporting each law's optimal decision. Each additional mistake then has an opposite-class witness of at least equal mass. Both rules agree on interior pairs and on histories with a quiet endpoint, so only pairs involving a double fault enter the marked sum. The bound concerns existence of a common decoder. It gives no runtime guarantee.

The joint proof evaluates the two risks on the same full experiment. The interior losses cancel exactly. On the endpoint histories, the Markov decision is the XOR of two majorities. Weighting each history by two to the number of last-endpoint faults bounds the simultaneous-majority probability by $2(15/16)^m$ times the leading term whenever $h \ge 16p$. This avoids any fixed-rate approximation inside the joint limit.

### Limits of coverage

* S5 uses the stated geometry. The library does not extract a CSS code from a Stim circuit or verify its check coloring. The asymptotic slope calculation gives the leading coefficient without an explicit remainder constant.
* The illustrative $10^{-23000}$ interval for S12 is a numerical substitution. The separate $10^{-4}$ certificate applies to S11. Experiment 25 evaluates the circuit instances using Python and Stim. Lean proves the mathematical transform and policy identities without certifying the circuit extraction, the executable implementation or the individual entries of Table S15.

## Architecture

The three reusable modules in `RenewalQEC/MathlibExt/` support the original eleven paper modules shown below. The growing-distance modules build on `BayesDecision` and are listed in the Supplement F table.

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
| [`MathlibExt/BayesDecision.lean`](RenewalQEC/MathlibExt/BayesDecision.lean) | 603 | Randomized and deterministic decoders (`RandomizedDecoder`, `deterministicDecoder`), unconditional risk (`risk`), Bayes-optimal risk (`bayesRisk`), nonnegative & strict-positivity characterization of truncation regret (`truncation_regret_nonneg`, `truncation_regret_pos_iff`, Main Eq. (7)), Bayes-optimal decoder existence (`exists_bayesOptimal_decoder`), **Lemma S1** (`minimax_single_record_two_law`, `lemma_S1_asymptotic_relative_risk`), expected Bayes regret identity (`expected_bayes_regret_identity_nonneg`, SI C.4), **Theorem S8** joint-event paired & marginal risk-matrix inequalities (`theorem_S8_uncertain_risk_paired_event`, `theorem_S8_uncertain_risk_marginal_event`, SI B.5), **Proposition S4** model-free reference-decoder disagreement safety bound (`prop_S4_reference_disagreement_bound`, SI B.6), and compactness of the randomized-decoder simplex (`exists_min_over_randomizedDecoders`). | `ThreeRoundWitness`, `TwoRoundSwitching`, `HorizonNonIdentifiability`, `CSSRelativeRisk`, `SyndromeIdentification`, `NoisySyndromeCSS`, `TerminalReadoutCSS`, `SpatiallyCorrelatedCSS`, `LinearCorrelatedPairsCSS` |
| [`MathlibExt/FiniteHoeffding.lean`](RenewalQEC/MathlibExt/FiniteHoeffding.lean) | 268 | Measure-theoretic sub-Gaussian wrapper around Mathlib's `HasSubgaussianMGF` for independent `[-1, 1]`-valued calibration shots: one-sided and two-sided Hoeffding bounds (`hoeffding_mean_ge_le`, `hoeffding_mean_abs_gt_le`), simultaneous `1 - α` union bound across `J ≥ 1` moments at radius $\varepsilon_N = \sqrt{2\log(2J/\alpha)/N}$ (`hoeffding_simultaneous_moments`), and one-sided midpoint misclassification bounds (`hoeffding_midpoint_misclassification_upper`, `hoeffding_midpoint_misclassification_lower`). | `FiniteSampleCertification` |

### Layer 2 — Finalized Manuscript Theorem Ledger (`RenewalQEC/`)

| Finalized Paper Reference | Statement | Module | Key Proved Declarations *(original identifiers preserved)* | Status |
| :--- | :--- | :--- | :--- | :---: |
| **Lemma S1** (`lem:common_minimax`, SI A.1) | Single-record two-law minimax tradeoff $\max_h(R_h(\delta)-R_h^*)\ge \frac{g_A g_B}{g_A+g_B}$ and low-rate asymptotic relative minimax lower bound $\frac{ab}{B(a+b)}>0$ | [`MathlibExt/BayesDecision.lean`](RenewalQEC/MathlibExt/BayesDecision.lean) | `minimax_single_record_two_law`, `lemma_S1_asymptotic_relative_risk` | Proved |
| **Main Eq. (1)** & **Corollary S1** (`cor:minimax_regret`, SI A.1) | Three-round all-zero weights $W_I(v) = 2p^3 v^3$ and $W_X(v) = p^3[1 + 2(1-v)^3]$ crossing between $r_2 = 2/3$ and $r_2 = 8/9$; Witness Laws A & B identical on all 27 supported 2-round histories; exact minimax floor $3809/469476 > 8.113 \times 10^{-3}$ | [`ThreeRoundWitness.lean`](RenewalQEC/ThreeRoundWitness.lean) | `three_round_allZero_weights`, `witnessLaws_two_round_identical`, `witnessLaws_allZero_exact_values`, `three_round_minimax_regret_floor` | Proved |
| **Theorem S1** (`thm:switch`, SI A.1) | Constructive `WaitingTimeLaw` realizations; odd-$d$ repeated-syndrome weights, i.i.d. identity dominance, unique switching threshold $u_*(p; d, w) = 2^{1/w} p^{(d-w)/w}[1 + O(p)]$, half-distance limit $u_*(p; 2m+1, m) \to p$ from below; full trajectory-summed split-syndrome reversal with unique burst thresholds $u_{\mathrm{burst}}, v_{\mathrm{burst}} \to 1/3$ ($d = 3$) and $1/2$ ($d \ge 5$); exact two-round rational examples ($5/12$ vs. $3/8$, gain $1/24$; $90:54 \to 14:66$) | [`TwoRoundSwitching.lean`](RenewalQEC/TwoRoundSwitching.lean) | `exists_waitingTimeLaw_rate_r1`, `repeated_syndrome_exact_weights`, `switch_iid_identity`, `existsUnique_two_round_switch_threshold`, `switchThreshold_small_p_asymptotic`, `switchThreshold_small_p_corollaries`, `switchThreshold_half_distance_tendsto`, `theorem_S1_waitingTimeLaw_realization`, `split_syndrome_three_round_deadTime`, `existsUnique_split_burst_threshold`, `splitBurstThreshold_tendsto`, `table_S1_exact_rational_examples` | Proved |
| **Main Theorem 1** (`thm:general_d`, Main Eq. (2), SI A.2) | Arbitrary calibration horizon $K \ge 2$: exact $K$-round indistinguishability of dead-time `WaitingTimeLaw`s ($v_A = p$, $v_B = 3/4$), $(K+1)$-round Bayes risk asymptotics $R_A^* / p^2 \to 3K + 3$ and $R_B^* / p^2 \to (12K - 9)/4$, exact $\min_\delta$ attainment, and exact minimax relative excess risk limit $10 / (21K - 7)$ ($K = 2,\dots,6$) | [`HorizonNonIdentifiability.lean`](RenewalQEC/HorizonNonIdentifiability.lean) | `horizon_k_indistinguishable`, `horizon_k_subleading_classification`, `singleRecord_masses`, `splitRecord_masses`, `horizon_bayesRisk_asymptotics`, `horizon_k_minimax_relative_risk`, `horizon_k_minimax_concrete_values`, `horizon_exists_minimax_decoder`, `horizon_k_theorem1_waitingTimeLaws` | Proved |
| **Main Theorem 2** (`thm:css_universal`, Main Eq. (3), SI A.3) | Universal horizon-dependent reversal for arbitrary-rate degenerate CSS codes ($d_X = 2m+1 \ge 3$, no weight-1 $X$-stabilizers): partition $\bar L = S_1 \sqcup S_2 \sqcup R$, Stages 1–3 trajectory classification, uniform $O(p^{m+2})$ expansion across all $2^k$ logical cosets, unique crossing $v_{\mathrm{burst}}(p) \to v_* = N_0/(N_0 + N_{\ell(\bar L)}) \in (0, 1)$, $K$-round fault & CSS syndrome indistinguishability, and non-vacuity instances ($k = 1$ and $k = 2$) | [`CSSNonIdentifiability.lean`](RenewalQEC/CSSNonIdentifiability.lean) | `CSSCode.exists_witnessPartition`, `css_stage1_interior_subleading`, `css_stage2_stage3_classification`, `cssMult_zero_pos`, `cssMult_barL_pos`, `cssMult_other_eq_zero`, `cssWitnessMass_uniform_expansion`, `css_universal_crossing`, `css_universal_crossing_compact`, `css_universal_endpoint_separation`, `css_universal_reversal`, `twoBlockRep3CSSCode_card_logicalClass` | Proved |
| **Corollary S2** (`cor:css_relative_risk`, Main Eq. (4), SI A.3) | Per-round minimum-weight decoder spatial Bernoulli union bound $R^* \le (K+1)\binom{n}{m+1}p^{m+1}$, strict Bayes risk positivity, exact $\min_\delta$ attainment, and strictly positive fixed-code relative minimax excess risk lower bound $\liminf_{p \to 0^+} \min_\delta \max_h (R_h(\delta) - R_h^*)/R_h^* \ge \frac{ab}{(a+b)B} > 0$ | [`CSSRelativeRisk.lean`](RenewalQEC/CSSRelativeRisk.lean) | `css_risk_mwDecoder_le_union`, `css_bayesRisk_le_union`, `css_bayesRisk_pos`, `css_exists_minimax_decoders`, `css_relative_risk_corollary`, `css_relative_risk_waitingTimeLaws` | Proved |
| **Theorem S2** (`thm:supp_noisy_css`), **Corollary S3**, & **10/71 Plateau** (SI A.4) | Phenomenological noisy intermediate syndrome extraction: $K$-round indistinguishability, mandatory discrepancy barrier $\mu_{\min} \ge 1$, readout-assisted polynomial $Q_{\mathrm{ro}}(v)$ and unique crossing $v_*(\kappa)$ for $\kappa < \kappa_c = N_0/Q_{\mathrm{ro}}(0)$, uniform terminal Bayes-risk upper bound, positive relative minimax excess risk; three-level scaling hierarchy (subcritical global lower bound including $q^K = o(p)$ and $q = cp$, supercritical witness disappearance, fixed-$q$ global disappearance on even-stabilizer single-logical codes); full `[[3,1,3]]` proportional plateau `10/71` ($t^* = 35/71$) | [`NoisySyndromeCSS.lean`](RenewalQEC/NoisySyndromeCSS.lean) | `noisy_k_round_indistinguishability`, `muMin_ge_one`, `Q_ro_zero_pos`, `existsUnique_noisy_crossing`, `noisy_witness_leading_limit`, `noisy_terminal_bayesRisk_le_union`, `theorem_S6_noisy_relative_minimax`, `corollary_S3_universal_scaling`, `corollary_S3_supercritical_witness_disappearance`, `corollary_S3_fixed_q_global_disappearance`, `rep3_K2_proportional_plateau_10_over_71`, [Plateau.proportional_plateau](RenewalQEC/DistancePlateau.lean) | Proved |
| **Theorem S3** (`thm:supp_terminal_readout`, SI A.5) | Destructive terminal data-qubit readout noise ($q_{\mathrm{data}} = c_{\mathrm{data}} p$, $c_{\mathrm{data}} > 0$) combined with intermediate check readout noise ($q^K = o(p)$): $K$-round indistinguishability, alternate witness $\tilde\sigma_{\mathrm{term}}^*$, mandatory barrier, zero interior faults at order $p^{m+1}$, complete class separation, boundary-sign reversal $F^{\mathrm{term}}(0) \le -c_{\mathrm{data}}^m < 0 < c_{\mathrm{data}}^m \le F^{\mathrm{term}}(1)$, uniform Bayes-risk upper bound, and positive relative minimax excess risk | [`TerminalReadoutCSS.lean`](RenewalQEC/TerminalReadoutCSS.lean) | `noisyTerm_k_round_indistinguishability`, `term_muMin_barrier`, `term_no_interior_at_lead`, `term_lead_class_separation`, `term_boundary_signs`, `term_witness_leading_limit`, `term_bayesRisk_le_union`, `theorem_S7_terminal_readout_relative_minimax` | Proved |
| **Theorem S4** (`thm:supp_spatial_corr`, SI A.6) & **`[[5,1,5]]` Invariance** | Common spatially correlated multi-qubit background faults combined with noisy readout: $K$-round indistinguishability, exact dead-time exclusivity bound, invariance under weak correlations and all $d_X = 3$ codes, general combined leading-order limits and relative minimax survival, $d_X = 5$ arbitrarily large pair-rate survival ($\kappa = 0, \lambda_R > 0$), and exact `[[5,1,5]]` quadratic-pair invariance $v_* = 1/2$ | [`SpatiallyCorrelatedCSS.lean`](RenewalQEC/SpatiallyCorrelatedCSS.lean) | `combined_k_round_indistinguishability`, `deadtime_exclusivity_ineq`, `theorem_S8_weak_or_d3_invariance`, `theorem_S8_d5_lambdaR_survival`, `combined_bayesRisk_le_union`, `combined_witness_leading_limit`, `theorem_S8_combined_relative_minimax`, `rep5_quadratic_exact_invariance` | Proved |
| **Proposition S1** (`prop:supp_linear_pairs`, SI A.6) | Geometric trichotomy under linear-rate $O(p)$ correlated pairs: (i) $d_{\mathrm{eff}} = 3$ full $O(p^2)$ invariance; (ii) $d_{\mathrm{eff}} = 2$ collapse of the original $O(p^2)$ witness as $(p,q)\to(0^+,0^+)$; (iii) $d_{\mathrm{eff}} = 2$ emergence of an order-$\Theta(p)$ global obstruction under the common pair-coset assumption whenever $M_{\mathrm{single}}(1 - v_{\mathrm{B}}) < C_{\mathrm{pair}} < M_{\mathrm{single}}$, with the full `[[3,1,3]]` limit $2/(3K+1)$ | [`LinearCorrelatedPairsCSS.lean`](RenewalQEC/LinearCorrelatedPairsCSS.lean) | `prop_S4_pair_syndrome_ne_single`, `prop_S4_d_eff3_bayesRisk_le`, `prop_S4_distance_preserving_pairs`, `prop_S4_distance_reducing_witness_collapse`, `prop_S4_distance_reducing_order_p_counterexample`, `rep3_linear_pair_counterexample_exact`, [LinearPair.pair_limit](RenewalQEC/DistancePairLimit.lean) | Proved |
| **Propositions S2 & S3** (`prop:identification`, `prop:noisy_readout`, SI B.1), **SI B.2**, & **SI E.1** | Exact overlapping-check parity moment inversion & Bayes-risk uniqueness (noiseless & noisy with exact readout-error cancellation), exact lag-2 moments for Laws A & B ($5/81$, $23/243$, $\Delta = 8/243$), exact three-round waiting-time extendibility cone + non-admissible counterexample $(0.1, 0, 1)$, and microscopic 3-Bernoulli XOR Spitz parity-inversion identity | [`SyndromeIdentification.lean`](RenewalQEC/SyndromeIdentification.lean) | `prop_identification`, `prop_identification_unique`, `witnessLaws_lag2_moments`, `prop_noisy_readout_cancellation`, `prop_noisy_readout_unique`, `admissible_three_round_iff`, `admissible_three_round_cone_iff`, `non_admissible_counterexample`, `spitz_parity_inversion` | Proved |
| **Theorem S5** (`thm:supp_interval`, SI B.3) & **SI B.2 Budget** | Compact moment-and-nonnegativity feasible set $\mathcal C$, exact attainment of $[L_y, H_y]$, simultaneous $1 - \alpha$ measurable certified decision-interval event for arbitrary continuous margins and `WaitingTimeLaw`s, ideal-boundary noisy readout model with terminal-parity observability (`rep3NoisySyndrome_terminal_parity`) and exact Table S2 margins (`-494141/29160000`, `+8124157/787320000`), general finite-horizon word positivity for every `WaitingTimeLaw`, and sharp integer Hoeffding threshold $N \ge 22{,}112$ at 5% error | [`FiniteSampleCertification.lean`](RenewalQEC/FiniteSampleCertification.lean) | `forwardMoments_eq_noisyMoments`, `wordProb_eq_exactRenewalSetPMF`, `wordProb_nonneg_of_waitingTimeLaw`, `mkCertParam_of_waitingTimeLaw_valid`, `isCompact_feasibleSet`, `certBounds_attained`, `finite_sample_certified_decision_interval`, `finite_sample_certified_waitingTimeLaw`, `rep3NoisySyndrome_terminal_parity`, `witnessLaws_noisy_margins_exact`, `hoeffding_threshold_22112`, `noiseless_hoeffding_budget_22112` | Proved |
| **Theorem S6** (`thm:supp_sequential_cert`, SI B.3) | Time-uniform coverage and the joint probability of certification with excessive risk for adaptive observations. The hypothesis gives the conditional observation probabilities on past-history cylinders. | [History](RenewalQEC/SequentialHistory.lean), [coverage and stopping](RenewalQEC/SequentialCoverage.lean) | `Run.test_ratio`, `Run.S6_coverage`, `Run.S6_stopping` | Proved for countable observations |
| **Theorem S7** (`thm:supp_cost_lb`, SI B.4) | Adaptive information and acquisition-cost bounds under disjoint sets of acceptable randomized rules, including the zero-information impossibility. | [Information](RenewalQEC/SequentialInformation.lean), [policy recursion](RenewalQEC/SequentialPolicy.lean), [binary testing](RenewalQEC/SequentialTesting.lean), [randomization](RenewalQEC/SequentialStopping.lean), [cost](RenewalQEC/SequentialCost.lean), [application](RenewalQEC/SequentialCalibration.lean) | `Sequential.S7`, `impossible_zero` | Proved for discrete observation kernels |
| **Theorem S8** (`thm:supp_uncertain_risk`, SI B.5), **Proposition S4** (`prop:supp_ref_guard`, SI B.6), **Main Eq. (7)**, & **SI C.4** | Joint-event paired and marginal cross-decoding risk-matrix certification inequalities; model-free reference-decoder disagreement safety bound $R(\delta_1)-R(\delta_0)\le\Pr(\delta_1(Y)\ne\delta_0(Y))$; nonnegative & strict-positivity characterization of truncation regret; exact expected Bayes regret Jensen-gap identity | [`MathlibExt/BayesDecision.lean`](RenewalQEC/MathlibExt/BayesDecision.lean) | `theorem_S8_uncertain_risk_paired_event`, `theorem_S8_uncertain_risk_marginal_event`, `prop_S4_reference_disagreement_bound`, `truncation_regret_nonneg`, `truncation_regret_pos_iff`, `expected_bayes_regret_identity_nonneg` | Proved |

---

## Supplement C methods

- [Capped hazards](RenewalQEC/MethodsAge.lean) give the exact two transition matrices, their normalization, and equality of the hidden-state contraction and the age-based renewal likelihood for every finite word, including its terminal censored gap. This holds for any initial distribution. The comonotone mixture has the two prescribed marginals.
- [Stationary projection](RenewalQEC/MethodsMarkov.lean) proves that conditioning the block law on a context and shifting it preserves every stationary block probability at every step. Zero-mass contexts may use a deterministic fallback. The proof uses exact reals.
- [Binary linear program](RenewalQEC/MethodsLP.lean) proves equivalence with randomized relative minimax decoding when both oracle risks are positive. Restricting the sum to records gives a lower bound. An explicit example gives two individual optima of $3/8$ and a joint optimum of $1/2$.

## Scope Notes

- All core non-identifiability, fixed-sample identification, noisy-readout, terminal-readout, and spatially correlated theorems, propositions, and corollaries in the main text and Supplementary Sections A–B are proved end-to-end without `sorry`, custom axioms, or abstract interface assumptions — including full finite-state trajectory enumeration, arbitrary-rate degenerate CSS quotient arithmetic (`ker H_Z / S_X`), phenomenological & destructive terminal readout channels, spatially correlated multi-qubit background faults, and measure-theoretic Hoeffding concentration (`MeasureTheory` / `ProbabilityTheory`).
- As noted in Supplementary Section C.5 of the manuscript, the linear-pair emergence theorem (`prop_S4_distance_reducing_order_p_counterexample`) explicitly assumes a common logical coset for matching pairs (`e ⊕ e₀ ∈ S_X`, automatic for $k = 1$ with even-weight $X$-stabilizers). For the three-qubit example the [finite model](RenewalQEC/DistancePairModel.lean) adds an independent pair at rate $p/2$ on sites 0 and 1 in every round. Its site law is proved equal to the renewal source. [First-order expansion](RenewalQEC/DistancePairLeading.lean), [record classification](RenewalQEC/DistancePairSupport.lean), and [mixture risks](RenewalQEC/DistancePairRisk.lean) yield [both oracle coefficients and the exact minimax limit](RenewalQEC/DistancePairLimit.lean) for arbitrary $K \ge 2$ and vanishing nonnegative readout rates. The table uses two adjacent checks and the first terminal bit as label.
- For the proportional plateau, [the path model](RenewalQEC/DistancePlateauModel.lean) uses the original `experiment` with $v_A=p$, $v_B=3/4$ and $q=cp$. [Kernel evaluation](RenewalQEC/DistancePlateauGrid.lean) checks all 64 records, both labels and all paths. [Per-path bounds](RenewalQEC/DistancePlateauBounds.lean) and [class limits](RenewalQEC/DistancePlateauLimits.lean) give [mixture limits](RenewalQEC/DistancePlateauRows.lean) for every fixed $c \ge 1$, including ties at one. The oracle coefficients are $21$ and $27/4$. [The dual argument](RenewalQEC/DistancePlateau.lean) yields the exact $10/71$ relative minimax limit.
- Theorem S6 allows countably many observation values and a predictable action chosen from the full observed history. A direct bound on the probability of the first failed likelihood test proves the confidence guarantee simultaneously over every finite time. A zero numerator and denominator triggers abstention. The proof allows arbitrary data-dependent selection of the time and the randomized decoder. Its guarantee is on the joint event of certification and excessive risk.
- Theorem S7 uses discrete observation kernels, a finite nonempty action set, positive costs, and positive error allowance. The common policy may use a private random tape on an arbitrary probability space. Expected counts and stopped event probabilities are defined through their finite-horizon limits. A variational binary test proves the information inequality by induction on the horizon, followed by integration over the tape and passage to the limit. It requires termination under A, finite expected counts under A, and the stated error and abstention bounds. It does not assert a general density-kernel result. The Python code checks numerical instances. Circuit evaluations, approximate decoding benchmarks, and hardware results are empirical claims.

---

## Directory Layout

```text
lean/
├── RenewalQEC.lean                          # Public umbrella import
├── RenewalQEC/
│   ├── MathlibExt/                          # Reusable Mathlib-style foundations (3 files, 2,027 lines)
│   │   ├── RenewalProcess.lean              #   Waiting-time laws, renewal equation, Möbius word laws
│   │   ├── BayesDecision.lean               #   Lemma S1, Thm. S8, Prop. S4, truncation & Bayes regret
│   │   └── FiniteHoeffding.lean             #   Sub-Gaussian Hoeffding bounds & simultaneous union bound
│   ├── ThreeRoundWitness.lean               # Main Eq. (1), Witness Laws A & B, Corollary S1 (SI A.1)
│   ├── TwoRoundSwitching.lean               # Theorem S1 (thm:switch), split-syndrome reversal (SI A.1)
│   ├── HorizonNonIdentifiability.lean       # Main Theorem 1 (thm:general_d), exact limit 10/(21K - 7) (SI A.2)
│   ├── CSSNonIdentifiability.lean           # Main Theorem 2 (thm:css_universal), arbitrary-rate CSS (SI A.3)
│   ├── CSSRelativeRisk.lean                 # Corollary S2 (cor:css_relative_risk), spatial union bound (SI A.3)
│   ├── NoisySyndromeCSS.lean                # Theorem S2, Corollary S3 (3-level), 10/71 plateau (SI A.4)
│   ├── TerminalReadoutCSS.lean              # Theorem S3 (destructive terminal data-qubit readout, SI A.5)
│   ├── SpatiallyCorrelatedCSS.lean          # Theorem S4 (correlated background + combined, [[5,1,5]], SI A.6)
│   ├── LinearCorrelatedPairsCSS.lean        # Proposition S1 (linear-pair trichotomy, [[3,1,3]] Θ(p), SI A.6)
│   ├── SyndromeIdentification.lean          # Propositions S2 & S3 (SI B.1), SI B.2 cone, SI E.1 Spitz
│   ├── Methods*.lean                       # C.1–2, hidden states, projection and minimax
│   ├── Sequential*.lean                    # S6–S7, adaptive calibration and cost
│   ├── Distance*.lean                      # 63 Supplement F modules and 11 for Supplement A
│   └── FiniteSampleCertification.lean       # Theorem S5 (thm:supp_interval, SI B.3), N = 22,112 (SI B.2)
├── Audit/
│   └── RenewalQECAxiomAudit.lean            # #print axioms audit for 703 audited declarations
├── scripts/
│   ├── check_axioms.py                      # Checks the audit against the allowed axioms
│   └── check_lean_placeholders.py           # Scans all 101 files for sorry/admit/custom axioms
├── lakefile.lean                            # Pinned Lean 4 / Mathlib v4.30.0 package config
├── lake-manifest.json                       # Exact dependency lockfile
├── lean-toolchain                           # leanprover/lean4:v4.30.0
└── README.md                                # This guide
```
