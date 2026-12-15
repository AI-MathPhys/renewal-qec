-- Reusable Mathlib-style foundations
import RenewalQEC.MathlibExt.RenewalProcess
import RenewalQEC.MathlibExt.BayesDecision
import RenewalQEC.MathlibExt.FiniteHoeffding

-- Paper theorem modules
import RenewalQEC.ThreeRoundWitness
import RenewalQEC.TwoRoundSwitching
import RenewalQEC.HorizonNonIdentifiability
import RenewalQEC.CSSNonIdentifiability
import RenewalQEC.CSSRelativeRisk
import RenewalQEC.SyndromeIdentification
import RenewalQEC.FiniteSampleCertification
import RenewalQEC.NoisySyndromeCSS
import RenewalQEC.TerminalReadoutCSS
import RenewalQEC.SpatiallyCorrelatedCSS
import RenewalQEC.LinearCorrelatedPairsCSS

/-!
# Temporal Fault Memory & Local Noise Calibration in QEC — Complete Lean 4 Formalization

Root umbrella module importing the complete formalization of *"Temporal fault memory and the
limits of local noise calibration in quantum error correction"* (Aurélien Pélissier, 2026):

### Reusable Mathematical Infrastructure (`RenewalQEC.MathlibExt.*`)
* `RenewalQEC.MathlibExt.RenewalProcess`: discrete-time stationary waiting-time laws, discrete
  renewal equation, constructive dead-time waiting-time distributions, finite-set Möbius inversion,
  and exact inclusion–exclusion finite-horizon word laws.
* `RenewalQEC.MathlibExt.BayesDecision`: randomized and deterministic decoders, Bayes risk,
  nonnegative truncation regret (Main Eq. (7)), Bayes-optimal decoder existence, and exact
  minimax single-record two-law tradeoff bounds.
* `RenewalQEC.MathlibExt.FiniteHoeffding`: measure-theoretic one-sided and two-sided Hoeffding
  concentration for `[-1, 1]`-valued independent shots, simultaneous multi-moment union bounds,
  and midpoint misclassification inequalities.

### Manuscript Theorems (`RenewalQEC.*`)
* `RenewalQEC.ThreeRoundWitness` — Main Eq. (1), Witness Laws A & B, and Supplementary
  Corollary S1 (`three_round_minimax_regret_floor`, exact floor `3809 / 469476`).
* `RenewalQEC.TwoRoundSwitching` — Supplementary Theorem S1 (`thm:switch`, SI Section A.2),
  SI Section A.3 split-syndrome reversal under persistent recurrence, and Table S1 exact checks.
* `RenewalQEC.HorizonNonIdentifiability` — Main Theorem 1 (`thm:general_d`, Main Eq. (2),
  SI Section A.4): exact `K`-round indistinguishability, `(K + 1)`-round Bayes risk asymptotics,
  and exact minimax relative excess risk limit `10 / (21K - 7)`.
* `RenewalQEC.CSSNonIdentifiability` — Main Theorem 2 (`thm:css_universal`, Main Eq. (3),
  SI Section A.5): universal horizon-dependent logical decision reversal for arbitrary-rate
  degenerate CSS codes with odd `X`-distance `d_X = 2m + 1 ≥ 3` and no weight-1 `X`-stabilizers.
* `RenewalQEC.CSSRelativeRisk` — Supplementary Corollary S2 (`cor:css_relative_risk`, Main Eq. (4),
  SI Section A.6): spatial Bernoulli union bound and strictly positive `p → 0⁺` fixed-code
  relative minimax excess risk lower bound.
* `RenewalQEC.SyndromeIdentification` — Supplementary Propositions S1 & S2
  (`prop:identification`, `prop:noisy_readout`, Main Eqs. (5)–(6), Eq. (S29)), SI Section B.3
  exact three-round renewal admissibility cone (Eq. (S30)) & counterexample, and SI Section E.3
  Spitz parity inversion identity.
* `RenewalQEC.FiniteSampleCertification` — Supplementary Theorem S3 (`thm:supp_interval`,
  SI Section B.4; original Lean label `Theorem S2`), general finite-horizon renewal word positivity
  for arbitrary `WaitingTimeLaw`, and SI Section B.1 sharp noiseless Hoeffding budget `N ≥ 22,112`.
* `RenewalQEC.NoisySyndromeCSS` — Supplementary Section F.1: Theorem S6 (`thm:supp_noisy_css`),
  three-level Corollary S3 (`cor:supp_joint_scaling_dichotomy`: subcritical global survival
  `q^(K μ_min)/p → κ < κ_c`, supercritical witness disappearance `κ > κ_c`, fixed-`q` global
  disappearance), and exact `[[3,1,3]]` proportional-readout plateau `10 / 71`.
* `RenewalQEC.TerminalReadoutCSS` — Supplementary Section F.1: Theorem S7
  (`thm:supp_terminal_readout`), complete leading-order enumeration, boundary-sign reversal, and
  nonvanishing relative minimax excess risk under proportional destructive terminal data-qubit
  readout noise `q_data = c_data p` for every `c_data > 0`.
* `RenewalQEC.SpatiallyCorrelatedCSS` — Supplementary Section F.2: Theorem S8
  (`thm:supp_spatial_corr`), exact dead-time exclusivity bound under arbitrary common spatially
  correlated background faults combined with noisy readout, invariance for weak correlations and
  all `d_X = 3` codes, `d_X = 5` pair-rate survival, and exact `[[5,1,5]]` invariance `v_* = 1/2`.
* `RenewalQEC.LinearCorrelatedPairsCSS` — Supplementary Section F.2: Proposition S4
  (`prop:supp_linear_pairs`) geometric trichotomy under linear-rate `O(p)` correlated pairs:
  (i) `d_eff = 3` full `O(p²)` invariance, (ii) `d_eff = 2` collapse of the original `O(p²)`
  witness, and (iii) `d_eff = 2` emergence of an order-`Θ(p)` global obstruction with the exact
  `[[3,1,3]]` counterexample (`1/6`, `1/3`, `2 / (3K + 1)`).
-/
