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

-- Growing distance and noisy checks (Supplement B)
import RenewalQEC.DistanceDecision
import RenewalQEC.DistanceCounts
import RenewalQEC.DistanceExponents
import RenewalQEC.DistanceTransfer
import RenewalQEC.DistanceCertificate
import RenewalQEC.DistanceMoments
import RenewalQEC.DistanceTilt
import RenewalQEC.DistanceGap
import RenewalQEC.DistanceBoundary
import RenewalQEC.DistanceHistories
import RenewalQEC.DistanceOverlap

import RenewalQEC.DistanceChain
import RenewalQEC.DistancePairing
import RenewalQEC.DistanceChainFloor
import RenewalQEC.DistanceSiteLaw
import RenewalQEC.DistanceDecoder
import RenewalQEC.DistanceMarkov
import RenewalQEC.DistanceFourState
import RenewalQEC.DistanceSpectral
import RenewalQEC.DistanceIdeal
import RenewalQEC.DistanceScore
import RenewalQEC.DistanceTiltedSite
import RenewalQEC.DistanceEndpoints
import RenewalQEC.DistanceReadoutTable
import RenewalQEC.DistanceDisjoint
import RenewalQEC.DistanceSpatial

import RenewalQEC.DistancePatterns
import RenewalQEC.DistanceSplitLimit
import RenewalQEC.DistanceIndex
import RenewalQEC.DistanceConflict
import RenewalQEC.DistanceSmall
import RenewalQEC.DistanceUniformRows
import RenewalQEC.DistanceGroups
import RenewalQEC.DistanceMixture
import RenewalQEC.DistanceDual
import RenewalQEC.DistanceReduction

import RenewalQEC.DistanceWaiting
import RenewalQEC.DistanceTheorems

import RenewalQEC.DistanceWalsh
import RenewalQEC.DistancePolicies

import RenewalQEC.DistancePersistence
import RenewalQEC.DistanceSlopes
import RenewalQEC.DistancePatch

import RenewalQEC.DistanceOrbit
import RenewalQEC.DistanceSpoke
import RenewalQEC.DistanceEdgeRows
import RenewalQEC.DistanceFree
import RenewalQEC.DistanceShared
import RenewalQEC.DistanceMarked
import RenewalQEC.DistanceMaj
import RenewalQEC.DistancePartition
import RenewalQEC.DistanceInterior
import RenewalQEC.DistanceEnvelope
import RenewalQEC.DistanceUniform
import RenewalQEC.DistanceSeparation
import RenewalQEC.Transition
import RenewalQEC.IntervalTheorem
import RenewalQEC.RateTheorem
import RenewalQEC.RateInterior
import RenewalQEC.CutoffExpansion
import RenewalQEC.ConflictDual

-- Supplement G, finite lists, calibration and noisy experiments
import RenewalQEC.GListFloor
import RenewalQEC.GRecordBudget
import RenewalQEC.GThree
import RenewalQEC.GRiskRate
import RenewalQEC.GConvolution
import RenewalQEC.GPaths
import RenewalQEC.GPosterior
import RenewalQEC.GVariational
import RenewalQEC.GCorrection
import RenewalQEC.GTwoBudget
import RenewalQEC.GOneBudget
import RenewalQEC.GRecordExponent
import RenewalQEC.GCoupled
import RenewalQEC.GTransfer
import RenewalQEC.GConstant
import RenewalQEC.GCutScale
import RenewalQEC.GPhysicalP7
import RenewalQEC.GLipschitzQ
import RenewalQEC.GUp
import RenewalQEC.GPadTop
import RenewalQEC.GRepeat
import RenewalQEC.GFiller
import RenewalQEC.GPlanProof
import RenewalQEC.GPhysicalP5
import RenewalQEC.GZLimit
import RenewalQEC.GNegative
import RenewalQEC.GSelectMenu
import RenewalQEC.GJoinRuns
import RenewalQEC.GPhysicalP3
import RenewalQEC.GPhysicalRates
import RenewalQEC.GPhysicalCrossing
import RenewalQEC.GLineOverlap
import RenewalQEC.GLineRate
import RenewalQEC.GLineGrowth
import RenewalQEC.GPhysicalP9
import RenewalQEC.GIntervalP10
import RenewalQEC.GSignInputs
import RenewalQEC.GContactTotal
import RenewalQEC.GAssigned
import RenewalQEC.GShiftCover
import RenewalQEC.GSquareTransition
import RenewalQEC.GWidening
import RenewalQEC.GGridCrossings
import RenewalQEC.GNarrowInterval
import RenewalQEC.GPairedLower
import RenewalQEC.GEntropyBoth
import RenewalQEC.GOutsideSlab
import RenewalQEC.GIntegerScale
import RenewalQEC.GPairHalf
import RenewalQEC.GGridSupport
import RenewalQEC.GLatticeCrossings
import RenewalQEC.GCheckDemo
import RenewalQEC.GFactorLimit
import RenewalQEC.GTenResult
import RenewalQEC.GReadResult
import RenewalQEC.GTiltResult
import RenewalQEC.GRectP5
import RenewalQEC.GDecisionCost
import RenewalQEC.GVille
import RenewalQEC.GSharpSlope
import RenewalQEC.GUpperRate
import RenewalQEC.GExactTesting
import RenewalQEC.GFourierKernel
import RenewalQEC.GPatchCorrection
import RenewalQEC.GThresholdIff
import RenewalQEC.GBoxCompact
import RenewalQEC.ReferenceDeployment
import RenewalQEC.OrderSelection

import RenewalQEC.DistanceAxisBound

import RenewalQEC.DistanceMajorities
import RenewalQEC.DistanceEndpointLoss
import RenewalQEC.DistanceRateBounds
import RenewalQEC.DistanceExactRisks
import RenewalQEC.DistanceVanishing
import RenewalQEC.DistanceJoint

import RenewalQEC.DistanceCoincidence
import RenewalQEC.DistanceOrders

import RenewalQEC.SequentialHistory
import RenewalQEC.SequentialCoverage

import RenewalQEC.SequentialInformation
import RenewalQEC.SequentialPolicy
import RenewalQEC.SequentialTesting
import RenewalQEC.SequentialStopping
import RenewalQEC.SequentialCost
import RenewalQEC.SequentialCalibration

import RenewalQEC.DistancePlateauModel
import RenewalQEC.DistancePlateauBounds
import RenewalQEC.DistancePlateauGrid
import RenewalQEC.DistancePlateauLimits
import RenewalQEC.DistancePlateauRows
import RenewalQEC.DistancePlateau

import RenewalQEC.DistancePairModel
import RenewalQEC.DistancePairLeading
import RenewalQEC.DistancePairSupport
import RenewalQEC.DistancePairRisk
import RenewalQEC.DistancePairLimit

import RenewalQEC.MethodsAge
import RenewalQEC.MethodsMarkov
import RenewalQEC.MethodsLP

import RenewalQEC.SequentialUncertain
import RenewalQEC.SequentialCounts
import RenewalQEC.SequentialIntervals
import RenewalQEC.SequentialValidation
import RenewalQEC.SequentialMatrix
import RenewalQEC.SequentialCertificates

import RenewalQEC.DistanceNumericalTilt
import RenewalQEC.DistanceNumericalRate
import RenewalQEC.DistanceNumericalShifts
import RenewalQEC.DistanceNumericalGap

import RenewalQEC.SequentialBox
import RenewalQEC.SequentialWordBox
import RenewalQEC.SequentialSideBox
import RenewalQEC.SequentialBoxSigns
import RenewalQEC.SequentialNoisyBudget

import RenewalQEC.MethodsAcquisition
import RenewalQEC.MethodsPairFloors

import RenewalQEC.DistanceExpansion
import RenewalQEC.DistanceRemainder

import RenewalQEC.MethodsReversal
import RenewalQEC.MethodsBoundary

import RenewalQEC.MethodsPairSlope
import RenewalQEC.MethodsPairDerivative
import RenewalQEC.MethodsPairStrict

import RenewalQEC.MethodsPairApprox
import RenewalQEC.MethodsPairPolicy
import RenewalQEC.MethodsPairSector
import RenewalQEC.MethodsPairGlobal
import RenewalQEC.MethodsPairAbsolute
import RenewalQEC.MethodsBoundaryExcess

import RenewalQEC.MethodsTangent
import RenewalQEC.MethodsProjection
import RenewalQEC.MethodsBoundaryLaw
import RenewalQEC.MethodsFitLimit
import RenewalQEC.MethodsScoreCLT

import RenewalQEC.MethodsCells
import RenewalQEC.MethodsBoundaryMoments
import RenewalQEC.MethodsRecover
import RenewalQEC.MethodsSupport
import RenewalQEC.MethodsFisher
import RenewalQEC.MethodsInfluence
import RenewalQEC.MethodsScores

import RenewalQEC.MethodsLocalExpansion
import RenewalQEC.MethodsLikelihood
import RenewalQEC.MethodsUniformLikelihood
import RenewalQEC.MethodsDeviance
import RenewalQEC.MethodsTableBound
import RenewalQEC.MethodsLocalize
import RenewalQEC.MethodsOptimizer
import RenewalQEC.MethodsFrequencies
import RenewalQEC.MethodsTight
import RenewalQEC.MethodsMLE
import RenewalQEC.MethodsGaussian
import RenewalQEC.MethodsConstrained

import RenewalQEC.MethodsResidual
import RenewalQEC.MethodsActive
import RenewalQEC.MethodsHits

import RenewalQEC.DistanceCollision
import RenewalQEC.DistanceCollisionGrid
import RenewalQEC.DistanceCollisionTable

import RenewalQEC.SequentialZeroError

import RenewalQEC.DistanceAverageGap

import RenewalQEC.DistanceClassPenalty
import RenewalQEC.DistanceClassCharge
import RenewalQEC.DistanceClassUniform

import RenewalQEC.MethodsValue
import RenewalQEC.MethodsLibrary
import RenewalQEC.MethodsBatch

import RenewalQEC.MethodsTrellis
import RenewalQEC.MethodsCavity
import RenewalQEC.MethodsTolerance
import RenewalQEC.MethodsDelayedValue

import RenewalQEC.MethodsHistogram
import RenewalQEC.MethodsRecordCounts
import RenewalQEC.MethodsCrossing
import RenewalQEC.MethodsTradeoff
import RenewalQEC.MethodsGrouped

import RenewalQEC.MethodsCompact
import RenewalQEC.MethodsRep5

import RenewalQEC.MethodsBase
import RenewalQEC.MethodsChange
import RenewalQEC.MethodsTest

import RenewalQEC.MethodsRight
import RenewalQEC.MethodsRemovable
import RenewalQEC.MethodsPrice
import RenewalQEC.MethodsFinite
import RenewalQEC.MethodsCodeRate
import RenewalQEC.MethodsSix
import RenewalQEC.MethodsSplitRisk

import RenewalQEC.MethodsThin
import RenewalQEC.MethodsRootSlope
import RenewalQEC.MethodsWitnessPoly
import RenewalQEC.MethodsInterp
import RenewalQEC.MethodsRootStability
import RenewalQEC.MethodsPerturbed
import RenewalQEC.MethodsNoisyCrossing

import RenewalQEC.MethodsBackground
import RenewalQEC.MethodsBackgroundMass
import RenewalQEC.MethodsDressed
import RenewalQEC.MethodsSpatialRisk
import RenewalQEC.MethodsSpatialFloor
import RenewalQEC.MethodsSpatialCases
import RenewalQEC.MethodsSpatialCost
import RenewalQEC.MethodsSpatialOrder
import RenewalQEC.MethodsSpatialCrossing
import RenewalQEC.MethodsHyperedges

import RenewalQEC.MethodsOverlapPair
import RenewalQEC.MethodsOverlapTilt
import RenewalQEC.MethodsOverlapWindow
import RenewalQEC.MethodsTwoEnds
import RenewalQEC.MethodsTwoTail
import RenewalQEC.MethodsDiverging
import RenewalQEC.MethodsUpdate

import RenewalQEC.MethodsTerminalOrder
import RenewalQEC.MethodsPreserving
import RenewalQEC.MethodsPreservingCrossing

import RenewalQEC.MethodsPairCosets
import RenewalQEC.MethodsPatchChecks
import RenewalQEC.MethodsPatchRecord
import RenewalQEC.MethodsPatchBound
import RenewalQEC.MethodsPatchLimits
import RenewalQEC.MethodsPatchColumns
import RenewalQEC.MethodsPatchDistance

import RenewalQEC.MethodsEmpirical

/-!
# Temporal Fault Memory & Local Noise Calibration in QEC — Lean 4 Formalization

Root umbrella module importing the formalization of *"Temporal fault memory and the
limits of local noise calibration in quantum error correction"* (Aurélien Pélissier, 2026),
covering parts of Sections A–F. Source Lean theorem identifiers
retain their original names for backward compatibility.

### Reusable Mathematical Infrastructure (`RenewalQEC.MathlibExt.*`)
* `RenewalQEC.MathlibExt.RenewalProcess`: discrete-time stationary waiting-time laws, discrete
  renewal equation, constructive dead-time waiting-time distributions, finite-set Möbius inversion,
  and exact inclusion–exclusion finite-horizon word laws.
* `RenewalQEC.MathlibExt.BayesDecision`: randomized and deterministic decoders, Bayes risk,
  nonnegative truncation regret (Main Eq. (6)), Bayes-optimal decoder existence, **Lemma S1**
  (`lem:common_minimax`, SI Section A.1: exact single-record two-law minimax tradeoff and
  low-rate asymptotic relative minimax bound), expected Bayes regret identity (SI Section D.4),
  **Theorem S12** (`thm:supp_uncertain_risk`, SI Section C.5: joint-event paired & marginal
  risk-matrix certification bounds), and **Proposition S5** (`prop:supp_ref_guard`, SI Section C.6:
  model-free reference-decoder disagreement safety bound).
* `RenewalQEC.MathlibExt.FiniteHoeffding`: measure-theoretic one-sided and two-sided Hoeffding
  concentration for `[-1, 1]`-valued independent shots, simultaneous multi-moment union bounds,
  and midpoint misclassification inequalities.

### Manuscript Theorems (`RenewalQEC.*`)
* `RenewalQEC.ThreeRoundWitness` — Main Eq. (1), Witness Laws A & B, and Supplementary
  **Corollary S1** (`cor:minimax_regret`, SI Section A.1; exact floor `3809 / 469476`).
* `RenewalQEC.TwoRoundSwitching` — Supplementary **Theorem S1** (`thm:switch`, SI Section A.1),
  split-syndrome reversal under persistent recurrence, and exact two-round rational checks.
* `RenewalQEC.HorizonNonIdentifiability` — **Main Theorem 1** (`thm:general_d`, Main Eq. (2),
  SI Section A.2): exact `K`-round indistinguishability, `(K + 1)`-round Bayes risk asymptotics,
  and exact minimax relative excess risk limit `10 / (21K - 7)`.
* `RenewalQEC.CSSNonIdentifiability` — **Main Theorem 2** (`thm:css_universal`, Main Eq. (3),
  SI Section A.3): universal horizon-dependent logical decision reversal for arbitrary-rate
  degenerate CSS codes with odd `X`-distance `d_X = 2m + 1 ≥ 3` and no weight-1 `X`-stabilizers.
* `RenewalQEC.CSSRelativeRisk` — Supplementary **Corollary S2** (`cor:css_relative_risk`,
  Main Eq. (4), SI Section A.3): spatial Bernoulli union bound and strictly positive `p → 0⁺`
  fixed-code relative minimax excess risk lower bound.
* `RenewalQEC.NoisySyndromeCSS` — Supplementary Section A.4: **Theorem S2** (`thm:supp_noisy_css`,
  identifier `theorem_S6_noisy_relative_minimax`), three-level **Corollary S3**
  (`cor:supp_joint_scaling_dichotomy`: subcritical global survival `q^(K μ_min)/p → κ < κ_c`,
  supercritical witness disappearance `κ > κ_c`, fixed-`q` global disappearance), and exact
  `[[3,1,3]]` proportional-readout plateau `10 / 71` (`rep3_K2_proportional_plateau_10_over_71`).
* `RenewalQEC.TerminalReadoutCSS` — Supplementary Section A.5: **Theorem S3**
  (`thm:supp_terminal_readout`, identifier `theorem_S7_terminal_readout_relative_minimax`),
  complete leading-order enumeration, boundary-sign reversal, and nonvanishing relative minimax
  excess risk under proportional destructive terminal data-qubit readout noise `q_data = c_data p`
  for every `c_data > 0`.
* `RenewalQEC.SpatiallyCorrelatedCSS` — Supplementary Section A.6: **Theorem S4**
  (`thm:supp_spatial_corr`, identifiers `theorem_S8_*`), exact dead-time exclusivity bound under
  arbitrary common spatially correlated background faults combined with noisy readout, invariance
  for weak correlations and all `d_X = 3` codes, `d_X = 5` pair-rate survival, and exact
  `[[5,1,5]]` invariance `v_* = 1/2`.
* `RenewalQEC.LinearCorrelatedPairsCSS` — Supplementary Section A.6: **Proposition S1**
  (`prop:supp_linear_pairs`, identifiers `prop_S4_*`) geometric trichotomy under linear-rate `O(p)`
  correlated pairs: (i) `d_eff = 3` full `O(p²)` invariance, (ii) `d_eff = 2` collapse of the
  original `O(p²)` witness, and (iii) `d_eff = 2` emergence of an order-`Θ(p)` global obstruction
  (under a common logical coset for matching pairs). On `[[3,1,3]]`,
  `Methods.PairFloors.boundary_limits` gives the absolute excess coefficients
  `1/6` for one record and `1/3` for two or all records. The relative limit is `2 / (3K + 1)`.
* `RenewalQEC.SyndromeIdentification` — Supplementary **Propositions S3–S4**
  (`prop:identification`, `prop:noisy_readout`, Eqs. (S40)–(S43), SI Section C.1), SI Section C.2
  exact three-round renewal admissibility cone & counterexample, and SI Section F.1 Spitz parity
  inversion identity.
* `RenewalQEC.FiniteSampleCertification` — Supplementary **Theorem S9** (`thm:supp_interval`,
  SI Section C.3), general finite-horizon renewal word positivity for arbitrary `WaitingTimeLaw`,
  and SI Section C.2 sharp noiseless Hoeffding budget `N ≥ 22,112`.
* `RenewalQEC.Distance.distance_separation` — original two-law specialization of Theorem 3 (`thm:distance_separation`),
  with the joint conclusions at the same fixed rate and on the same odd-distance sequence.
* `RenewalQEC.Distance.Interval.theorem3` proves both directions of the sharp cutoff,
  uniform recovery by the critical design, the positive liminf and the Markov exponent.
* `RenewalQEC.Distance.Interval.uniform_rate` proves the uniform inverse square-root
  rate of Supplement G.2 for the critical decoder and the minimax risk.
* `RenewalQEC.Distance` — Supplement B. See `RenewalQEC.Distance.S9` (file `DistanceReduction.lean`)
  and `DistanceTheorems.lean` for the principal results. The scope table in `lean/README.md`
  identifies the statements and the separate numerical checks.
-/
