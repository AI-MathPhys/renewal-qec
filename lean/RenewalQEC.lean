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

import RenewalQEC.Burst
import RenewalQEC.DisjointCSS
import RenewalQEC.StripExterior
import RenewalQEC.PaperResults

/-!
# Temporal memory and the information required for optimal quantum error correction

Import this module for the whole development. See CURRENT.md for the
manuscript labels, declarations and hypotheses and README.md for verification.

* A. Renewal and CSS witnesses, noisy and correlated channels, burst words
  and the matched Markov law (see also `Burst.matchedMarkov`).
* B–D. Growing distance, uniform recovery, calibration and geometry.
  `PaperResults.allThreeParts` combines all clauses of Theorem 3.
  `DisjointCSS.css_bound` supplies the disjoint-check construction.
  `PaperResults.calibrationBudgets` combines the thresholds in Theorem 4.
* E–H. Identification, risk bounds, inference and score identities.
  Formal statements concern the mathematical models. Experiments and
  hardware comparisons are reproduced separately in Python.

Module names and internal theorem aliases are stable across paper editions.
-/
