# Lean 4 Formalization — Temporal Fault Memory & Local Noise Calibration in QEC

Self-contained Lean **4.30.0** / Mathlib **`v4.30.0`** formalization accompanying:

> ***Temporal fault memory and the limits of local noise calibration in quantum error correction*** — Aurélien Pélissier (2026)

Every foundational non-identifiability, fixed-sample identification, noisy-readout, and spatially correlated robustness theorem in the finalized 92-page manuscript (**Main Theorems 1–2, Supplementary Lemma S1, Corollaries S1–S3, Theorems S1–S5, Propositions S1–S3, plus the joint-event risk-matrix certification inequalities of Theorem S8, the model-free reference-decoder disagreement safety bound of Proposition S4, and the expected Bayes regret identity of SI Section C.4**) together with **all analytical derivations and counterexamples** (Main Eqs. (1)–(7), SI Section A.1 split-syndrome reversal and exact rational thresholds, SI Section A.4 exact `10/71` proportional-readout plateau, SI Section A.6 exact `[[5,1,5]]` quadratic-pair invariance and order-$\Theta(p)$ linear-pair `[[3,1,3]]` counterexample, SI Section B.2 sharp `N = 22,112` Hoeffding budget and three-round renewal admissibility cone, and SI Section E.1 Spitz parity-inversion identity) is formalized and proved with **0 `sorry`**, **0 `admit`**, **0 custom axioms**, and **0 warnings** (`lake build --wfail`). Source Lean declaration identifiers retain their original names for stability across manuscript revisions, while docstrings and the ledger below match the finalized manuscript numbering. The sequential martingale and KL-cost results (Supplementary Theorems S6–S7) are additionally validated in the companion Python test suite (`../tests/`).

---

## Quick Verification

Install [Elan](https://github.com/leanprover/elan), then run from this directory (`lean/`):

```bash
# 1. Fetch prebuilt Mathlib v4.30.0 oleans (fast; avoids building Mathlib from source)
lake exe cache get

# 2. Build the entire library with warnings treated as errors
lake build --wfail

# 3. Verify all 145 audited theorems depend strictly on Lean's standard logical axioms
#    [propext, Classical.choice, Quot.sound] — zero sorryAx, zero custom axioms
lake env lean Audit/RenewalQECAxiomAudit.lean

# 4. Scan all 16 owned Lean source files for sorry/admit/custom axiom declarations
python3 scripts/check_lean_placeholders.py
```

---

## Architecture: Reusable Mathlib Infrastructure vs. Paper Theorems

General-purpose mathematical machinery not yet in Mathlib `v4.30.0` is separated into **`RenewalQEC/MathlibExt/`** (`3` files, `2,027` lines, `101` declarations), and the paper's `11` domain theorem modules under **`RenewalQEC/`** (`23,706` lines, `546` declarations) build cleanly on top of it (`15` library files, `25,817` lines total):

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
| **Theorem S2** (`thm:supp_noisy_css`), **Corollary S3**, & **10/71 Plateau** (SI A.4) | Phenomenological noisy intermediate syndrome extraction: $K$-round indistinguishability, mandatory discrepancy barrier $\mu_{\min} \ge 1$, readout-assisted polynomial $Q_{\mathrm{ro}}(v)$ and unique crossing $v_*(\kappa)$ for $\kappa < \kappa_c = N_0/Q_{\mathrm{ro}}(0)$, uniform terminal Bayes-risk upper bound, positive relative minimax excess risk; three-level scaling hierarchy (subcritical global lower bound including $q^K = o(p)$ and $q = cp$, supercritical witness disappearance, fixed-$q$ global disappearance on even-stabilizer single-logical codes); algebraic check of the reduced `[[3,1,3]]` proportional plateau `10/71` ($t^* = 35/71$) | [`NoisySyndromeCSS.lean`](RenewalQEC/NoisySyndromeCSS.lean) | `noisy_k_round_indistinguishability`, `muMin_ge_one`, `Q_ro_zero_pos`, `existsUnique_noisy_crossing`, `noisy_witness_leading_limit`, `noisy_terminal_bayesRisk_le_union`, `theorem_S6_noisy_relative_minimax`, `corollary_S3_universal_scaling`, `corollary_S3_supercritical_witness_disappearance`, `corollary_S3_fixed_q_global_disappearance`, `rep3_K2_proportional_plateau_10_over_71` | Proved |
| **Theorem S3** (`thm:supp_terminal_readout`, SI A.5) | Destructive terminal data-qubit readout noise ($q_{\mathrm{data}} = c_{\mathrm{data}} p$, $c_{\mathrm{data}} > 0$) combined with intermediate check readout noise ($q^K = o(p)$): $K$-round indistinguishability, alternate witness $\tilde\sigma_{\mathrm{term}}^*$, mandatory barrier, zero interior faults at order $p^{m+1}$, complete class separation, boundary-sign reversal $F^{\mathrm{term}}(0) \le -c_{\mathrm{data}}^m < 0 < c_{\mathrm{data}}^m \le F^{\mathrm{term}}(1)$, uniform Bayes-risk upper bound, and positive relative minimax excess risk | [`TerminalReadoutCSS.lean`](RenewalQEC/TerminalReadoutCSS.lean) | `noisyTerm_k_round_indistinguishability`, `term_muMin_barrier`, `term_no_interior_at_lead`, `term_lead_class_separation`, `term_boundary_signs`, `term_witness_leading_limit`, `term_bayesRisk_le_union`, `theorem_S7_terminal_readout_relative_minimax` | Proved |
| **Theorem S4** (`thm:supp_spatial_corr`, SI A.6) & **`[[5,1,5]]` Invariance** | Common spatially correlated multi-qubit background faults combined with noisy readout: $K$-round indistinguishability, exact dead-time exclusivity bound, invariance under weak correlations and all $d_X = 3$ codes, general combined leading-order limits and relative minimax survival, $d_X = 5$ arbitrarily large pair-rate survival ($\kappa = 0, \lambda_R > 0$), and exact `[[5,1,5]]` quadratic-pair invariance $v_* = 1/2$ | [`SpatiallyCorrelatedCSS.lean`](RenewalQEC/SpatiallyCorrelatedCSS.lean) | `combined_k_round_indistinguishability`, `deadtime_exclusivity_ineq`, `theorem_S8_weak_or_d3_invariance`, `theorem_S8_d5_lambdaR_survival`, `combined_bayesRisk_le_union`, `combined_witness_leading_limit`, `theorem_S8_combined_relative_minimax`, `rep5_quadratic_exact_invariance` | Proved |
| **Proposition S1** (`prop:supp_linear_pairs`, SI A.6) | Geometric trichotomy under linear-rate $O(p)$ correlated pairs: (i) $d_{\mathrm{eff}} = 3$ full $O(p^2)$ invariance; (ii) $d_{\mathrm{eff}} = 2$ collapse of the original $O(p^2)$ witness as $(p,q)\to(0^+,0^+)$; (iii) $d_{\mathrm{eff}} = 2$ emergence of an order-$\Theta(p)$ global obstruction under the common pair-coset assumption whenever $M_{\mathrm{single}}(1 - v_{\mathrm{B}}) < C_{\mathrm{pair}} < M_{\mathrm{single}}$, with algebraic check of the `[[3,1,3]]` constant $2/(3K+1)$ | [`LinearCorrelatedPairsCSS.lean`](RenewalQEC/LinearCorrelatedPairsCSS.lean) | `prop_S4_pair_syndrome_ne_single`, `prop_S4_d_eff3_bayesRisk_le`, `prop_S4_distance_preserving_pairs`, `prop_S4_distance_reducing_witness_collapse`, `prop_S4_distance_reducing_order_p_counterexample`, `rep3_linear_pair_counterexample_exact` | Proved |
| **Propositions S2 & S3** (`prop:identification`, `prop:noisy_readout`, SI B.1), **SI B.2**, & **SI E.1** | Exact overlapping-check parity moment inversion & Bayes-risk uniqueness (noiseless & noisy with exact readout-error cancellation), exact lag-2 moments for Laws A & B ($5/81$, $23/243$, $\Delta = 8/243$), exact three-round waiting-time extendibility cone + non-admissible counterexample $(0.1, 0, 1)$, and microscopic 3-Bernoulli XOR Spitz parity-inversion identity | [`SyndromeIdentification.lean`](RenewalQEC/SyndromeIdentification.lean) | `prop_identification`, `prop_identification_unique`, `witnessLaws_lag2_moments`, `prop_noisy_readout_cancellation`, `prop_noisy_readout_unique`, `admissible_three_round_iff`, `admissible_three_round_cone_iff`, `non_admissible_counterexample`, `spitz_parity_inversion` | Proved |
| **Theorem S5** (`thm:supp_interval`, SI B.3) & **SI B.2 Budget** | Compact moment-and-nonnegativity feasible set $\mathcal C$, exact attainment of $[L_y, H_y]$, simultaneous $1 - \alpha$ measurable certified decision-interval event for arbitrary continuous margins and `WaitingTimeLaw`s, ideal-boundary noisy readout model with terminal-parity observability (`rep3NoisySyndrome_terminal_parity`) and exact Table S2 margins (`-494141/29160000`, `+8124157/787320000`), general finite-horizon word positivity for every `WaitingTimeLaw`, and sharp integer Hoeffding threshold $N \ge 22{,}112$ at 5% error | [`FiniteSampleCertification.lean`](RenewalQEC/FiniteSampleCertification.lean) | `forwardMoments_eq_noisyMoments`, `wordProb_eq_exactRenewalSetPMF`, `wordProb_nonneg_of_waitingTimeLaw`, `mkCertParam_of_waitingTimeLaw_valid`, `isCompact_feasibleSet`, `certBounds_attained`, `finite_sample_certified_decision_interval`, `finite_sample_certified_waitingTimeLaw`, `rep3NoisySyndrome_terminal_parity`, `witnessLaws_noisy_margins_exact`, `hoeffding_threshold_22112`, `noiseless_hoeffding_budget_22112` | Proved |
| **Theorem S8** (`thm:supp_uncertain_risk`, SI B.5), **Proposition S4** (`prop:supp_ref_guard`, SI B.6), **Main Eq. (7)**, & **SI C.4** | Joint-event paired and marginal cross-decoding risk-matrix certification inequalities; model-free reference-decoder disagreement safety bound $R(\delta_1)-R(\delta_0)\le\Pr(\delta_1(Y)\ne\delta_0(Y))$; nonnegative & strict-positivity characterization of truncation regret; exact expected Bayes regret Jensen-gap identity | [`MathlibExt/BayesDecision.lean`](RenewalQEC/MathlibExt/BayesDecision.lean) | `theorem_S8_uncertain_risk_paired_event`, `theorem_S8_uncertain_risk_marginal_event`, `prop_S4_reference_disagreement_bound`, `truncation_regret_nonneg`, `truncation_regret_pos_iff`, `expected_bayes_regret_identity_nonneg` | Proved |

---

## Scope Notes

- All core non-identifiability, fixed-sample identification, noisy-readout, terminal-readout, and spatially correlated theorems, propositions, and corollaries in the main text and Supplementary Sections A–B are proved end-to-end without `sorry`, custom axioms, or abstract interface assumptions — including full finite-state trajectory enumeration, arbitrary-rate degenerate CSS quotient arithmetic (`ker H_Z / S_X`), phenomenological & destructive terminal readout channels, spatially correlated multi-qubit background faults, and measure-theoretic Hoeffding concentration (`MeasureTheory` / `ProbabilityTheory`).
- As noted in Supplementary Section C.5 of the manuscript, the linear-pair emergence theorem (`prop_S4_distance_reducing_order_p_counterexample`) explicitly assumes a common logical coset for matching pairs (`e ⊕ e₀ ∈ S_X`, automatic for $k = 1$ with even-weight $X$-stabilizers), and the reduced constants `10/71` (`rep3_K2_proportional_plateau_10_over_71`) and `2/(3K+1)` (`rep3_linear_pair_counterexample_exact`) are algebraic checks distinct from formalizing the full multi-record probability-model summation.
- Sequential martingale certification (Theorem S6) and adaptive KL calibration-cost lower bounds (Theorem S7), together with all numerical code-family verifications, exact FWHT / Stim circuit-level evaluations, approximate decoding benchmarks, and hardware analyses, are verified in the companion Python codebase (`../src/`, `../experiments/`, `../tests/`).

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
│   └── FiniteSampleCertification.lean       # Theorem S5 (thm:supp_interval, SI B.3), N = 22,112 (SI B.2)
├── Audit/
│   └── RenewalQECAxiomAudit.lean            # #print axioms audit for all 145 audited declarations
├── scripts/
│   └── check_lean_placeholders.py           # Scans all 16 files for sorry/admit/custom axioms
├── lakefile.lean                            # Pinned Lean 4 / Mathlib v4.30.0 package config
├── lake-manifest.json                       # Exact dependency lockfile
├── lean-toolchain                           # leanprover/lean4:v4.30.0
└── README.md                                # This guide
```
