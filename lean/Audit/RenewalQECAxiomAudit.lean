import RenewalQEC

/-!
# Axiom audit for all public RenewalQEC theorems and lemmas

Each command prints the transitive axiom dependencies of a declaration.
The allowed set is propext, Classical.choice and Quot.sound. For the scope
of Supplement B, including hypotheses of conditional results, see lean/README.md.
-/

-- 1. Reusable foundations (MathlibExt): RenewalProcess, BayesDecision (Lemma S1, Thm. S12, Prop. S5), FiniteHoeffding
#print axioms RenewalQEC.sum_mobiusWord_filter_subset
#print axioms RenewalQEC.sum_wordProb_filter_subset
#print axioms RenewalQEC.wordProb_deadTime_horizon
#print axioms RenewalQEC.multiWordProb_deadTime_horizon_eq
#print axioms RenewalQEC.wordProb_deadTime_succ
#print axioms RenewalQEC.wordProb_two
#print axioms RenewalQEC.wordProb_three
#print axioms RenewalQEC.excessRisk_eq_sum
#print axioms RenewalQEC.bayesRisk_le_risk
#print axioms RenewalQEC.truncation_regret_nonneg
#print axioms RenewalQEC.truncation_regret_pos_iff
#print axioms RenewalQEC.exists_bayesOptimal_decoder
#print axioms RenewalQEC.max_linear_tradeoff_ge
#print axioms RenewalQEC.max_linear_tradeoff_eq
#print axioms RenewalQEC.minimax_single_record_two_law
#print axioms RenewalQEC.lemma_S1_asymptotic_relative_risk
#print axioms RenewalQEC.expected_bayes_regret_identity_nonneg
#print axioms RenewalQEC.theorem_S8_uncertain_risk_paired_event
#print axioms RenewalQEC.theorem_S8_uncertain_risk_marginal_event
#print axioms RenewalQEC.prop_S4_reference_disagreement_bound
#print axioms RenewalQEC.exists_min_over_randomizedDecoders
#print axioms RenewalQEC.hoeffding_mean_ge_le
#print axioms RenewalQEC.hoeffding_mean_abs_gt_le
#print axioms RenewalQEC.hoeffding_simultaneous_moments
#print axioms RenewalQEC.hoeffding_midpoint_misclassification_upper
#print axioms RenewalQEC.hoeffding_midpoint_misclassification_lower

-- 2. Main Eq. (1), Witness Laws A & B, & Corollary S1 (SI Section A.1)
#print axioms RenewalQEC.three_round_allZero_weights
#print axioms RenewalQEC.witnessLaws_two_round_identical
#print axioms RenewalQEC.witnessLaws_allZero_exact_values
#print axioms RenewalQEC.three_round_minimax_regret_floor

-- 3. Theorem S1 (thm:switch, SI Section A.1), split-syndrome reversal, & exact rational checks
#print axioms RenewalQEC.iidGeomLaw_rate
#print axioms RenewalQEC.iidGeomLaw_returnProb
#print axioms RenewalQEC.exists_waitingTimeLaw_rate_r1
#print axioms RenewalQEC.tableS1RefractoryLaw_params
#print axioms RenewalQEC.tableS1PersistentLaw_params
#print axioms RenewalQEC.repeated_syndrome_exact_weights
#print axioms RenewalQEC.switch_iid_identity
#print axioms RenewalQEC.switch_iid_favors_identity
#print axioms RenewalQEC.existsUnique_two_round_switch_threshold
#print axioms RenewalQEC.two_round_switch_sign_regime
#print axioms RenewalQEC.switchThreshold_small_p_asymptotic
#print axioms RenewalQEC.switchThreshold_small_p_corollaries
#print axioms RenewalQEC.half_distance_switch_eq_iff
#print axioms RenewalQEC.switchThreshold_half_distance_tendsto
#print axioms RenewalQEC.theorem_S1_waitingTimeLaw_realization
#print axioms RenewalQEC.split_syndrome_two_round_weights
#print axioms RenewalQEC.split_iid_dominance
#print axioms RenewalQEC.split_syndrome_three_round_deadTime
#print axioms RenewalQEC.existsUnique_split_burst_threshold
#print axioms RenewalQEC.split_burst_sign_regime
#print axioms RenewalQEC.splitBurstThreshold_two_gt_p
#print axioms RenewalQEC.split_syndrome_limiting_thresholds
#print axioms RenewalQEC.splitBurstThreshold_tendsto
#print axioms RenewalQEC.split_syndrome_three_round_waitingTimeLaw
#print axioms RenewalQEC.rep3TwoRoundClass_card
#print axioms RenewalQEC.rep3JointMass_two_classify
#print axioms RenewalQEC.table_S1_exact_rational_examples

-- 4. Main Theorem 1 (thm:general_d, Main Eq. (2), SI Section A.2)
#print axioms RenewalQEC.horizon_k_indistinguishable
#print axioms RenewalQEC.horizon_k_subleading_classification
#print axioms RenewalQEC.singleRecord_masses
#print axioms RenewalQEC.splitRecord_masses
#print axioms RenewalQEC.horizon_bayesRisk_asymptotics
#print axioms RenewalQEC.horizon_k_minimax_relative_risk
#print axioms RenewalQEC.horizon_k_minimax_concrete_values
#print axioms RenewalQEC.horizon_exists_minimax_decoder
#print axioms RenewalQEC.horizon_k_theorem1_waitingTimeLaws

-- 5. Main Theorem 2 (thm:css_universal, Main Eq. (3), SI Section A.3)
#print axioms RenewalQEC.CSSCode.exists_witnessPartition
#print axioms RenewalQEC.multiWordProb_cssDeadTime_exact
#print axioms RenewalQEC.css_stage1_interior_subleading
#print axioms RenewalQEC.css_stage2_stage3_classification
#print axioms RenewalQEC.cssMult_zero_pos
#print axioms RenewalQEC.cssMult_barL_pos
#print axioms RenewalQEC.cssMult_other_eq_zero
#print axioms RenewalQEC.cssWitnessMass_exact_decomp
#print axioms RenewalQEC.cssWitnessMass_uniform_expansion
#print axioms RenewalQEC.css_universal_crossing
#print axioms RenewalQEC.css_universal_crossing_compact
#print axioms RenewalQEC.css_universal_endpoint_separation
#print axioms RenewalQEC.css_universal_reversal
#print axioms RenewalQEC.twoBlockRep3CSSCode_card_logicalClass

-- 6. Corollary S2 (cor:css_relative_risk, Main Eq. (4), SI Section A.3)
#print axioms RenewalQEC.css_risk_mwDecoder_le_union
#print axioms RenewalQEC.css_bayesRisk_le_union
#print axioms RenewalQEC.css_bayesRisk_pos
#print axioms RenewalQEC.css_exists_minimax_decoders
#print axioms RenewalQEC.css_relative_risk_corollary
#print axioms RenewalQEC.css_relative_risk_waitingTimeLaws

-- 7. Theorem S2 (thm:supp_noisy_css), Three-Level Corollary S3, & Exact 10/71 Plateau (SI Section A.4)
#print axioms RenewalQEC.noisy_k_round_indistinguishability
#print axioms RenewalQEC.weightMSupports_class_barL
#print axioms RenewalQEC.syndrome_ne_S1_of_subset_weightM
#print axioms RenewalQEC.muMin_ge_one
#print axioms RenewalQEC.Q_ro_zero_pos
#print axioms RenewalQEC.existsUnique_noisy_crossing
#print axioms RenewalQEC.noisy_witness_leading_limit
#print axioms RenewalQEC.noisy_terminal_bayesRisk_le_union
#print axioms RenewalQEC.theorem_S6_noisy_relative_minimax
#print axioms RenewalQEC.corollary_S3_universal_scaling
#print axioms RenewalQEC.corollary_S3_supercritical_witness_disappearance
#print axioms RenewalQEC.corollary_S3_fixed_q_global_disappearance
#print axioms RenewalQEC.rep3_K2_proportional_plateau_10_over_71

-- 8. Theorem S3 (thm:supp_terminal_readout): Destructive Terminal Data-Qubit Readout Noise (SI Section A.5)
#print axioms RenewalQEC.noisyTerm_k_round_indistinguishability
#print axioms RenewalQEC.term_muMin_barrier
#print axioms RenewalQEC.term_no_interior_at_lead
#print axioms RenewalQEC.term_lead_class_separation
#print axioms RenewalQEC.term_boundary_signs
#print axioms RenewalQEC.term_witness_leading_limit
#print axioms RenewalQEC.term_bayesRisk_le_union
#print axioms RenewalQEC.theorem_S7_terminal_readout_relative_minimax

-- 9. Theorem S4 (thm:supp_spatial_corr): Spatially Correlated Background Faults & Combined Noise (SI Section A.6)
#print axioms RenewalQEC.combined_k_round_indistinguishability
#print axioms RenewalQEC.deadtime_exclusivity_ineq
#print axioms RenewalQEC.deadtime_exclusivity_eq_boundary
#print axioms RenewalQEC.theorem_S8_weak_or_d3_invariance
#print axioms RenewalQEC.theorem_S8_d5_lambdaR_survival
#print axioms RenewalQEC.combined_bayesRisk_le_union
#print axioms RenewalQEC.combined_witness_leading_limit
#print axioms RenewalQEC.theorem_S8_combined_relative_minimax
#print axioms RenewalQEC.rep5_leading_pairs
#print axioms RenewalQEC.rep5_quadratic_exact_invariance

-- 10. Proposition S1 (prop:supp_linear_pairs): Linear-Rate Correlated Pair Geometric Trichotomy (SI Section A.6)
#print axioms RenewalQEC.prop_S4_pair_syndrome_ne_single
#print axioms RenewalQEC.prop_S4_d_eff3_bayesRisk_le
#print axioms RenewalQEC.linearPairs_net_remainder
#print axioms RenewalQEC.prop_S4_distance_preserving_pairs
#print axioms RenewalQEC.linearPairs_bayesRisk_linear
#print axioms RenewalQEC.single_round_flip_floor
#print axioms RenewalQEC.linearPairs_collapse_rate
#print axioms RenewalQEC.prop_S4_distance_reducing_witness_collapse
#print axioms RenewalQEC.linearPairs_end_masses
#print axioms RenewalQEC.linearPairs_two_record_bound
#print axioms RenewalQEC.prop_S4_distance_reducing_order_p_counterexample
#print axioms RenewalQEC.rep3_linear_pair_counterexample_exact

-- 11. Propositions S3–S4 (SI Section C.1), SI Section C.2 Admissibility, & SI Section F.1 Spitz Identity
#print axioms RenewalQEC.prop_identification
#print axioms RenewalQEC.prop_identification_unique
#print axioms RenewalQEC.witnessLaws_lag2_moments
#print axioms RenewalQEC.prop_noisy_readout_cancellation
#print axioms RenewalQEC.prop_noisy_readout_unique
#print axioms RenewalQEC.admissible_three_round_iff
#print axioms RenewalQEC.admissible_three_round_cone_iff
#print axioms RenewalQEC.non_admissible_counterexample
#print axioms RenewalQEC.spitz_parity_inversion

-- 12. Theorem S9 (thm:supp_interval, SI Section C.3) & SI Section C.2 Sharp Budget (22,112)
#print axioms RenewalQEC.forwardMoments_eq_noisyMoments
#print axioms RenewalQEC.wordProb_eq_exactRenewalSetPMF
#print axioms RenewalQEC.wordProb_nonneg_of_waitingTimeLaw
#print axioms RenewalQEC.mkCertParam_of_waitingTimeLaw_valid
#print axioms RenewalQEC.isCompact_feasibleSet
#print axioms RenewalQEC.certBounds_attained
#print axioms RenewalQEC.finite_sample_certified_decision_interval
#print axioms RenewalQEC.finite_sample_certified_waitingTimeLaw
#print axioms RenewalQEC.rep3NoisySyndrome_terminal_parity
#print axioms RenewalQEC.rep3NoisyMargin_zero_readout
#print axioms RenewalQEC.witnessLaws_noisy_margins_exact
#print axioms RenewalQEC.finite_sample_certified_ideal_margin
#print axioms RenewalQEC.finite_sample_certified_noisy_margin
#print axioms RenewalQEC.hoeffding_threshold_22112
#print axioms RenewalQEC.noiseless_hoeffding_budget_22112

-- Supplement B, DistanceDecision
#print axioms RenewalQEC.Distance.minimax_le
#print axioms RenewalQEC.Distance.paired_floor
#print axioms RenewalQEC.Distance.affinity_lt
#print axioms RenewalQEC.Distance.product_affinity
#print axioms RenewalQEC.Distance.select_bound
#print axioms RenewalQEC.Distance.min_le_root
#print axioms RenewalQEC.Distance.disjoint_checks
#print axioms RenewalQEC.Distance.superlinear_decay
#print axioms RenewalQEC.Distance.endpoint_separation
#print axioms RenewalQEC.Distance.disjoint_limit
#print axioms RenewalQEC.Distance.square_checks_grow

-- Supplement B, DistanceCounts
#print axioms RenewalQEC.Distance.leading_objective
#print axioms RenewalQEC.Distance.leading_minimax
#print axioms RenewalQEC.Distance.S9_three
#print axioms RenewalQEC.Distance.S9_larger
#print axioms RenewalQEC.Distance.S9_decay
#print axioms RenewalQEC.Distance.sandwich
#print axioms RenewalQEC.Distance.split_limit

-- Supplement B, DistanceExponents
#print axioms RenewalQEC.Distance.affinity_deficit
#print axioms RenewalQEC.Distance.base_gap_iff
#print axioms RenewalQEC.Distance.markov_exception
#print axioms RenewalQEC.Distance.lawB_base
#print axioms RenewalQEC.Distance.lawB_log_ratio
#print axioms RenewalQEC.Distance.low_rate_then_distance

-- Supplement B, DistanceTransfer
#print axioms RenewalQEC.Distance.cross_oracle
#print axioms RenewalQEC.Distance.cross_minimax
#print axioms RenewalQEC.Distance.walk_nonneg
#print axioms RenewalQEC.Distance.walk_bound
#print axioms RenewalQEC.Distance.weighted_path_bound
#print axioms RenewalQEC.Distance.transfer_decay
#print axioms RenewalQEC.Distance.edge_sum
#print axioms RenewalQEC.Distance.walk_edge_sum

-- Supplement B, DistanceCertificate
#print axioms RenewalQEC.Distance.cross4_enclosure
#print axioms RenewalQEC.Distance.kernel4_bound
#print axioms RenewalQEC.Distance.kernel4_step
#print axioms RenewalQEC.Distance.oracle4_lower
#print axioms RenewalQEC.Distance.certified_decay

-- Supplement B, DistanceMoments
#print axioms RenewalQEC.Distance.fractional_sum
#print axioms RenewalQEC.Distance.fractional_product
#print axioms RenewalQEC.Distance.iid_moment
#print axioms RenewalQEC.Distance.cost_nonneg
#print axioms RenewalQEC.Distance.path_partition
#print axioms RenewalQEC.Distance.noisy_moment
#print axioms RenewalQEC.Distance.iid_one
#print axioms RenewalQEC.Distance.clean_loss
#print axioms RenewalQEC.Distance.moment_decay

-- Supplement B, DistanceTilt
#print axioms RenewalQEC.Distance.moment_below_one
#print axioms RenewalQEC.Distance.common_tilt
#print axioms RenewalQEC.Distance.small_readout

-- Supplement B, DistanceGap
#print axioms RenewalQEC.Distance.exponential_gap
#print axioms RenewalQEC.Distance.tilted_gap

-- Supplement B, DistanceBoundary
#print axioms RenewalQEC.Distance.sample_one
#print axioms RenewalQEC.Distance.sample_pos
#print axioms RenewalQEC.Distance.endpoint_signs
#print axioms RenewalQEC.Distance.change_sign
#print axioms RenewalQEC.Distance.boundary_choice
#print axioms RenewalQEC.Distance.sample_change
#print axioms RenewalQEC.Distance.clean_mass
#print axioms RenewalQEC.Distance.lawB_noisy_gap

-- Supplement B, DistanceHistories
#print axioms RenewalQEC.Distance.readout_floor
#print axioms RenewalQEC.Distance.hidden_root
#print axioms RenewalQEC.Distance.cross_histories
#print axioms RenewalQEC.Distance.readout_edge
#print axioms RenewalQEC.Distance.oracle_paths

-- Supplement B, DistanceOverlap
#print axioms RenewalQEC.Distance.overlap_upper
#print axioms RenewalQEC.Distance.tilt_norm
#print axioms RenewalQEC.Distance.tilt_swap
#print axioms RenewalQEC.Distance.tilt_test
#print axioms RenewalQEC.Distance.test_lower
#print axioms RenewalQEC.Distance.overlap_lower
#print axioms RenewalQEC.Distance.sandwich_root
#print axioms RenewalQEC.Distance.overlap_root
#print axioms RenewalQEC.Distance.oracle_root

-- Supplement B, DistanceChain
#print axioms RenewalQEC.Distance.mx_cancel
#print axioms RenewalQEC.Distance.terminal_flip
#print axioms RenewalQEC.Distance.diff_sum
#print axioms RenewalQEC.Distance.anchored_injective
#print axioms RenewalQEC.Distance.prior_nn
#print axioms RenewalQEC.Distance.readout_nn
#print axioms RenewalQEC.Distance.channel_nn
#print axioms RenewalQEC.Distance.history_nn
#print axioms RenewalQEC.Distance.experiment_nn
#print axioms RenewalQEC.Distance.channel_sum
#print axioms RenewalQEC.Distance.odd_nn

-- Supplement B, DistancePairing
#print axioms RenewalQEC.Distance.bond_factor
#print axioms RenewalQEC.Distance.channel_affinity
#print axioms RenewalQEC.Distance.prior_affinity
#print axioms RenewalQEC.Distance.pair_paths
#print axioms RenewalQEC.Distance.path_recursion
#print axioms RenewalQEC.Distance.chain_transfer

-- Supplement B, DistanceChainFloor
#print axioms RenewalQEC.Distance.constant_diff
#print axioms RenewalQEC.Distance.chain_floor
#print axioms RenewalQEC.Distance.oracle_positive
#print axioms RenewalQEC.Distance.oracle_eventual
#print axioms RenewalQEC.Distance.chain_oracle_upper

-- Supplement B, DistanceSiteLaw
#print axioms RenewalQEC.Distance.flat_ne
#print axioms RenewalQEC.Distance.interior_ends
#print axioms RenewalQEC.Distance.interior_not_flat
#print axioms RenewalQEC.Distance.interior_first
#print axioms RenewalQEC.Distance.site_nn
#print axioms RenewalQEC.Distance.renew_nn
#print axioms RenewalQEC.Distance.even_sum
#print axioms RenewalQEC.Distance.mx_const
#print axioms RenewalQEC.Distance.affinity_formula
#print axioms RenewalQEC.Distance.affinity_max
#print axioms RenewalQEC.Distance.ideal_oracle_root

-- Supplement B, DistanceDecoder
#print axioms RenewalQEC.Distance.terminal_recover
#print axioms RenewalQEC.Distance.clean_channel
#print axioms RenewalQEC.Distance.relative_channel
#print axioms RenewalQEC.Distance.ml_forced
#print axioms RenewalQEC.Distance.wordLoss_nn
#print axioms RenewalQEC.Distance.clean_le_deploy
#print axioms RenewalQEC.Distance.restrict_words
#print axioms RenewalQEC.Distance.class_exact
#print axioms RenewalQEC.Distance.class_competitor
#print axioms RenewalQEC.Distance.class_forces_error

-- Supplement B, DistanceMarkov
#print axioms RenewalQEC.Distance.boundary_injective
#print axioms RenewalQEC.Distance.boundary_B
#print axioms RenewalQEC.Distance.markov_nn
#print axioms RenewalQEC.Distance.markov_boundary
#print axioms RenewalQEC.Distance.first_flipped
#print axioms RenewalQEC.Distance.competitor_pos
#print axioms RenewalQEC.Distance.classify_even
#print axioms RenewalQEC.Distance.noisy_markov_gap

-- Supplement B, DistanceFourState
#print axioms RenewalQEC.Distance.single_four
#print axioms RenewalQEC.Distance.four_formula
#print axioms RenewalQEC.Distance.cross_four
#print axioms RenewalQEC.Distance.four_pair
#print axioms RenewalQEC.Distance.four_floor
#print axioms RenewalQEC.Distance.four_state_convergence

-- Supplement B, DistanceSpectral
#print axioms RenewalQEC.Distance.walk_vector
#print axioms RenewalQEC.Distance.walk_norm
#print axioms RenewalQEC.Distance.gelfand_bound
#print axioms RenewalQEC.Distance.cross_eventual
#print axioms RenewalQEC.Distance.eventual_root
#print axioms RenewalQEC.Distance.upper_rate
#print axioms RenewalQEC.Distance.oracle_spectral
#print axioms RenewalQEC.Distance.common_nn
#print axioms RenewalQEC.Distance.slack
#print axioms RenewalQEC.Distance.common_eventual
#print axioms RenewalQEC.Distance.common_spectral
#print axioms RenewalQEC.Distance.spectral_decay

-- Supplement B, DistanceIdeal
#print axioms RenewalQEC.Distance.noiseless
#print axioms RenewalQEC.Distance.ideal_score
#print axioms RenewalQEC.Distance.ideal_loss_sum
#print axioms RenewalQEC.Distance.ideal_union

-- Supplement B, DistanceScore
#print axioms RenewalQEC.Distance.score_sum
#print axioms RenewalQEC.Distance.ratio_power
#print axioms RenewalQEC.Distance.reciprocal_test
#print axioms RenewalQEC.Distance.endpoint_test
#print axioms RenewalQEC.Distance.balanced_value
#print axioms RenewalQEC.Distance.score_bound
#print axioms RenewalQEC.Distance.markov_upper

-- Supplement B, DistanceTiltedSite
#print axioms RenewalQEC.Distance.tiltedSite_one
#print axioms RenewalQEC.Distance.tiltedSite_pos
#print axioms RenewalQEC.Distance.general_signs
#print axioms RenewalQEC.Distance.tilted_change_sign
#print axioms RenewalQEC.Distance.choose_sample
#print axioms RenewalQEC.Distance.site_change
#print axioms RenewalQEC.Distance.ideal_lower
#print axioms RenewalQEC.Distance.markov_root
#print axioms RenewalQEC.Distance.exact_B_log_ratio

-- Supplement B, DistanceEndpoints
#print axioms RenewalQEC.Distance.mid_injective
#print axioms RenewalQEC.Distance.mid_sum
#print axioms RenewalQEC.Distance.endpoint_law
#print axioms RenewalQEC.Distance.source_one
#print axioms RenewalQEC.Distance.experiment_one
#print axioms RenewalQEC.Distance.minimax_attained
#print axioms RenewalQEC.Distance.block_expect
#print axioms RenewalQEC.Distance.block_one
#print axioms RenewalQEC.Distance.block_indicator
#print axioms RenewalQEC.Distance.block_endpoint

-- Supplement B, DistanceReadoutTable
#print axioms RenewalQEC.Distance.joint_nn
#print axioms RenewalQEC.Distance.joint_push
#print axioms RenewalQEC.Distance.joint_loss
#print axioms RenewalQEC.Distance.logical_floor
#print axioms RenewalQEC.Distance.data_one
#print axioms RenewalQEC.Distance.data_split
#print axioms RenewalQEC.Distance.join_left
#print axioms RenewalQEC.Distance.join_right

-- Supplement B, DistanceDisjoint
#print axioms RenewalQEC.Distance.raw_nn
#print axioms RenewalQEC.Distance.block_split
#print axioms RenewalQEC.Distance.block_push
#print axioms RenewalQEC.Distance.support_floor

-- Supplement B, DistanceSpatial
#print axioms RenewalQEC.Distance.source_pulse
#print axioms RenewalQEC.Distance.endpoint_probability
#print axioms RenewalQEC.Distance.source_regime
#print axioms RenewalQEC.Distance.spatial_bound
#print axioms RenewalQEC.Distance.checkerboard_injective

-- Supplement B, DistancePatterns
#print axioms RenewalQEC.Distance.two_prod
#print axioms RenewalQEC.Distance.mixed_prod
#print axioms RenewalQEC.Distance.moved_score
#print axioms RenewalQEC.Distance.sum_flats
#print axioms RenewalQEC.Distance.flat_mx
#print axioms RenewalQEC.Distance.flat_bad
#print axioms RenewalQEC.Distance.mixed_scores
#print axioms RenewalQEC.Distance.penalty_equivalent

-- Supplement B, DistanceSplitLimit
#print axioms RenewalQEC.Distance.split_coeff
#print axioms RenewalQEC.Distance.split_AB

-- Supplement B, DistanceIndex
#print axioms RenewalQEC.Distance.singleOn_unique
#print axioms RenewalQEC.Distance.split_index
#print axioms RenewalQEC.Distance.mixed_single
#print axioms RenewalQEC.Distance.split_injective
#print axioms RenewalQEC.Distance.split_count

-- Supplement B, DistanceConflict
#print axioms RenewalQEC.Distance.odd_subset
#print axioms RenewalQEC.Distance.odd_complement
#print axioms RenewalQEC.Distance.odd_single
#print axioms RenewalQEC.Distance.shift_prefix
#print axioms RenewalQEC.Distance.minority_extra
#print axioms RenewalQEC.Distance.opposite_single
#print axioms RenewalQEC.Distance.uniform_mem
#print axioms RenewalQEC.Distance.mixed_mem
#print axioms RenewalQEC.Distance.majority_case
#print axioms RenewalQEC.Distance.conflict_exhaustion

-- Supplement B, DistanceSmall
#print axioms RenewalQEC.Distance.single_scale
#print axioms RenewalQEC.Distance.heavy_mass
#print axioms RenewalQEC.Distance.negligible

-- Supplement B, DistanceUniformRows
#print axioms RenewalQEC.Distance.two_single
#print axioms RenewalQEC.Distance.uni_injective
#print axioms RenewalQEC.Distance.uni_disjoint
#print axioms RenewalQEC.Distance.frac_limit
#print axioms RenewalQEC.Distance.two_limit

-- Supplement B, DistanceGroups
#print axioms RenewalQEC.Distance.sum_frac
#print axioms RenewalQEC.Distance.sum_groups
#print axioms RenewalQEC.Distance.combo_nn

-- Supplement B, DistanceMixture
#print axioms RenewalQEC.Distance.combo_limit

-- Supplement B, DistanceDual
#print axioms RenewalQEC.Distance.reg_nn
#print axioms RenewalQEC.Distance.mix_diff
#print axioms RenewalQEC.Distance.dual_lower
#print axioms RenewalQEC.Distance.blend_reg
#print axioms RenewalQEC.Distance.dual_upper

-- Supplement B, DistanceReduction
#print axioms RenewalQEC.Distance.dual_filter
#print axioms RenewalQEC.Distance.dual_limit
#print axioms RenewalQEC.Distance.scale_relative
#print axioms RenewalQEC.Distance.coeff_pos
#print axioms RenewalQEC.Distance.table_limits
#print axioms RenewalQEC.Distance.charge_limit
#print axioms RenewalQEC.Distance.full_limit
#print axioms RenewalQEC.Distance.S9

-- Supplement B, DistanceWaiting
#print axioms RenewalQEC.Distance.faults_injective
#print axioms RenewalQEC.Distance.support_injective
#print axioms RenewalQEC.Distance.boundary_support
#print axioms RenewalQEC.Distance.step_support
#print axioms RenewalQEC.Distance.word_law
#print axioms RenewalQEC.Distance.waiting_source

-- Supplement B, DistanceTheorems
#print axioms RenewalQEC.Distance.H_max
#print axioms RenewalQEC.Distance.S10
#print axioms RenewalQEC.Distance.S11
#print axioms RenewalQEC.Distance.S12
#print axioms RenewalQEC.Distance.S5

-- Supplement B, DistanceWalsh
#print axioms RenewalQEC.Distance.char_flip
#print axioms RenewalQEC.Distance.char_kernel
#print axioms RenewalQEC.Distance.char_mask
#print axioms RenewalQEC.Distance.exact_transform
#print axioms RenewalQEC.Distance.categorical_factor

-- Supplement B, DistancePolicies
#print axioms RenewalQEC.Distance.policy_loss
#print axioms RenewalQEC.Distance.optimal_zero
#print axioms RenewalQEC.Distance.average_optimal
#print axioms RenewalQEC.Distance.average_margin
#print axioms RenewalQEC.Distance.rescale_policies
#print axioms RenewalQEC.Distance.risk_from_numerators
#print axioms RenewalQEC.Distance.selector_excess

-- Supplement B, DistancePersistence
#print axioms RenewalQEC.Distance.split_ratio
#print axioms RenewalQEC.Distance.enduring_disagreement
#print axioms RenewalQEC.Distance.distance_first

-- Supplement B, DistanceSlopes
#print axioms RenewalQEC.Distance.slope_right
#print axioms RenewalQEC.Distance.endpoint_slope
#print axioms RenewalQEC.Distance.eta_slope
#print axioms RenewalQEC.Distance.log_slope
#print axioms RenewalQEC.Distance.ideal_log_slope
#print axioms RenewalQEC.Distance.ratio_slope
#print axioms RenewalQEC.Distance.crossover_base

-- Supplement B, DistancePatch
#print axioms RenewalQEC.Distance.small_floor
#print axioms RenewalQEC.Distance.eta_positive
#print axioms RenewalQEC.Distance.patch_rate
#print axioms RenewalQEC.Distance.sparse_patch

-- Supplement B, DistanceOrbit
#print axioms RenewalQEC.Distance.Law.posA
#print axioms RenewalQEC.Distance.Law.posK
#print axioms RenewalQEC.Distance.Law.prob_nn
#print axioms RenewalQEC.Distance.Law.tab_nn
#print axioms RenewalQEC.Distance.Law.prob_live
#print axioms RenewalQEC.Distance.Law.mass_pos
#print axioms RenewalQEC.Distance.Law.shifted_score
#print axioms RenewalQEC.Distance.onEdge_iff
#print axioms RenewalQEC.Distance.flat_inj
#print axioms RenewalQEC.Distance.sing_interior
#print axioms RenewalQEC.Distance.no_other
#print axioms RenewalQEC.Distance.mx_comm
#print axioms RenewalQEC.Distance.mx_of_eq
#print axioms RenewalQEC.Distance.alt_flat
#print axioms RenewalQEC.Distance.alt_single
#print axioms RenewalQEC.Distance.orbit_cases

-- Supplement B, DistanceSpoke
#print axioms RenewalQEC.Distance.product_by_set
#print axioms RenewalQEC.Distance.spoke_prod
#print axioms RenewalQEC.Distance.not_complement
#print axioms RenewalQEC.Distance.mx_opp
#print axioms RenewalQEC.Distance.mx_diag
#print axioms RenewalQEC.Distance.sum_normals
#print axioms RenewalQEC.Distance.Law.prob_even
#print axioms RenewalQEC.Distance.Law.prob_single
#print axioms RenewalQEC.Distance.Law.prob_end
#print axioms RenewalQEC.Distance.Law.invalid_even
#print axioms RenewalQEC.Distance.Law.single_power
#print axioms RenewalQEC.Distance.Law.constant_opt
#print axioms RenewalQEC.Distance.Law.spoke_same
#print axioms RenewalQEC.Distance.Law.spoke_flip
#print axioms RenewalQEC.Distance.Law.opt_wrong
#print axioms RenewalQEC.Distance.Law.opt_right
#print axioms RenewalQEC.Distance.Law.pow_gap
#print axioms RenewalQEC.Distance.Law.spoke_error

-- Supplement B, DistanceEdgeRows
#print axioms RenewalQEC.Distance.free_not_mixed
#print axioms RenewalQEC.Distance.move_odd
#print axioms RenewalQEC.Distance.move_even
#print axioms RenewalQEC.Distance.move_zero
#print axioms RenewalQEC.Distance.complement_live
#print axioms RenewalQEC.Distance.Law.edge_site
#print axioms RenewalQEC.Distance.Law.edge_mass
#print axioms RenewalQEC.Distance.Law.edge_pos
#print axioms RenewalQEC.Distance.Law.same_low
#print axioms RenewalQEC.Distance.Law.edge_flip
#print axioms RenewalQEC.Distance.Law.edge_same

-- Supplement B, DistanceFree
#print axioms RenewalQEC.Distance.axis_rep
#print axioms RenewalQEC.Distance.bits_product
#print axioms RenewalQEC.Distance.bits_not
#print axioms RenewalQEC.Distance.majority_margin
#print axioms RenewalQEC.Distance.toggle_axis
#print axioms RenewalQEC.Distance.toggle_score
#print axioms RenewalQEC.Distance.axis_clean
#print axioms RenewalQEC.Distance.Law.axis_mass
#print axioms RenewalQEC.Distance.Law.axis_low
#print axioms RenewalQEC.Distance.Law.axis_error
#print axioms RenewalQEC.Distance.Law.opt_can
#print axioms RenewalQEC.Distance.Law.disputed

-- Supplement B, DistanceShared
#print axioms RenewalQEC.Distance.decision_sum
#print axioms RenewalQEC.Distance.boundary_inj
#print axioms RenewalQEC.Distance.opposite_edges
#print axioms RenewalQEC.Distance.Law.winner_le
#print axioms RenewalQEC.Distance.Law.best_support
#print axioms RenewalQEC.Distance.Law.excess_le
#print axioms RenewalQEC.Distance.Law.common_tracks
#print axioms RenewalQEC.Distance.Law.competing

-- Supplement B, DistanceMarked
#print axioms RenewalQEC.Distance.marked_sum
#print axioms RenewalQEC.Distance.Law.charge_nn
#print axioms RenewalQEC.Distance.Law.charge_le_total
#print axioms RenewalQEC.Distance.Law.charge_sum
#print axioms RenewalQEC.Distance.Law.fee_symm
#print axioms RenewalQEC.Distance.Law.common_excess

-- Supplement B, DistanceMaj
#print axioms RenewalQEC.Distance.rows_pos
#print axioms RenewalQEC.Distance.central_max
#print axioms RenewalQEC.Distance.central_lower
#print axioms RenewalQEC.Distance.top_pos
#print axioms RenewalQEC.Distance.major_constant
#print axioms RenewalQEC.Distance.top_le_maj
#print axioms RenewalQEC.Distance.maj_le_top

-- Supplement B, DistancePartition
#print axioms RenewalQEC.Distance.losing_iff
#print axioms RenewalQEC.Distance.index_ne
#print axioms RenewalQEC.Distance.index_recover
#print axioms RenewalQEC.Distance.interiorLoss_inj
#print axioms RenewalQEC.Distance.index_not_edge
#print axioms RenewalQEC.Distance.Law.loss_nn
#print axioms RenewalQEC.Distance.Law.partition_loss
#print axioms RenewalQEC.Distance.Law.index_loss

-- Supplement B, DistanceInterior
#print axioms RenewalQEC.Distance.minority_bound
#print axioms RenewalQEC.Distance.Law.split_risk
#print axioms RenewalQEC.Distance.Law.split_bayes
#print axioms RenewalQEC.Distance.Law.floor

-- Supplement B, DistanceEnvelope
#print axioms RenewalQEC.Distance.envelope_zero
#print axioms RenewalQEC.Distance.envelope_mono
#print axioms RenewalQEC.Distance.normalized_fee
#print axioms RenewalQEC.Distance.Law.rho_nn
#print axioms RenewalQEC.Distance.Law.fee_nn
#print axioms RenewalQEC.Distance.Law.u_le
#print axioms RenewalQEC.Distance.Law.uniform_ideal

-- Supplement B, DistanceUniform
#print axioms RenewalQEC.Distance.uniform_bound
#print axioms RenewalQEC.Distance.distance_grows
#print axioms RenewalQEC.Distance.joint_regime
#print axioms RenewalQEC.Distance.Regime.room
#print axioms RenewalQEC.Distance.Regime.small
#print axioms RenewalQEC.Distance.Regime.roomA
#print axioms RenewalQEC.Distance.Regime.orderAB
#print axioms RenewalQEC.Distance.Regime.ratio_bound
#print axioms RenewalQEC.Distance.Regime.geometric
#print axioms RenewalQEC.Distance.uniform_convergence
#print axioms RenewalQEC.Distance.joint_penalty

-- Supplement B, DistanceAxisBound
#print axioms RenewalQEC.Distance.sum_maj
#print axioms RenewalQEC.Distance.pair_sqrt_bound
#print axioms RenewalQEC.Distance.Law.mixed_oracle
#print axioms RenewalQEC.Distance.Law.boundary_oracle

-- Supplement B, DistanceMajorities
#print axioms RenewalQEC.Distance.bit_order
#print axioms RenewalQEC.Distance.constant_bit
#print axioms RenewalQEC.Distance.Law.factored
#print axioms RenewalQEC.Distance.Law.markov_decision

-- Supplement B, DistanceEndpointLoss
#print axioms RenewalQEC.Distance.end_symm
#print axioms RenewalQEC.Distance.end_nn
#print axioms RenewalQEC.Distance.marginal
#print axioms RenewalQEC.Distance.majority_xor
#print axioms RenewalQEC.Distance.exp_marginal
#print axioms RenewalQEC.Distance.both_chernoff
#print axioms RenewalQEC.Distance.endpoint_risk

-- Supplement B, DistanceRateBounds
#print axioms RenewalQEC.Distance.tail_twice
#print axioms RenewalQEC.Distance.minority_small
#print axioms RenewalQEC.Distance.both_small
#print axioms RenewalQEC.Distance.oracleCost_zero
#print axioms RenewalQEC.Distance.Law.self_rho
#print axioms RenewalQEC.Distance.Law.boundary_small

-- Supplement B, DistanceExactRisks
#print axioms RenewalQEC.Distance.near_low
#print axioms RenewalQEC.Distance.Low.space
#print axioms RenewalQEC.Distance.Low.positive
#print axioms RenewalQEC.Distance.Low.identities

-- Supplement B, DistanceVanishing
#print axioms RenewalQEC.Distance.tail_equiv
#print axioms RenewalQEC.Distance.bases_one
#print axioms RenewalQEC.Distance.normalized_zero
#print axioms RenewalQEC.Distance.simultaneous_small
#print axioms RenewalQEC.Distance.minority_negligible
#print axioms RenewalQEC.Distance.oracle_remainder
#print axioms RenewalQEC.Distance.oracle_joint
#print axioms RenewalQEC.Distance.excess_joint

-- Supplement B, DistanceJoint
#print axioms RenewalQEC.Distance.joint_equivalent
#print axioms RenewalQEC.Distance.joint_crossover

-- Supplement B, DistanceCoincidence
#print axioms RenewalQEC.Distance.endpoint_source
#print axioms RenewalQEC.Distance.active_ends
#print axioms RenewalQEC.Distance.both_leading
#print axioms RenewalQEC.Distance.diagonal_limit
#print axioms RenewalQEC.Distance.both_pointwise
#print axioms RenewalQEC.Distance.both_fixed

-- Supplement B, DistanceOrders
#print axioms RenewalQEC.Distance.fixed_tail
#print axioms RenewalQEC.Distance.fixed_minor
#print axioms RenewalQEC.Distance.fixed_markov
#print axioms RenewalQEC.Distance.fixed_oracle
#print axioms RenewalQEC.Distance.fixed_ratio
#print axioms RenewalQEC.Distance.low_first
#print axioms RenewalQEC.Distance.odd_distance_first

-- Supplement B, SequentialHistory
#print axioms RenewalQEC.Sequential.Library.like_nn
#print axioms RenewalQEC.Sequential.Library.mix_nn
#print axioms RenewalQEC.Sequential.Library.mix_nil
#print axioms RenewalQEC.Sequential.Library.mix_sum
#print axioms RenewalQEC.Sequential.Library.ratio_iff
#print axioms RenewalQEC.Sequential.Library.absent
#print axioms RenewalQEC.Sequential.countable_budget

-- Supplement B, SequentialCoverage
#print axioms RenewalQEC.Sequential.Run.cylinder_mass
#print axioms RenewalQEC.Sequential.Run.mem_conf
#print axioms RenewalQEC.Sequential.Run.descendants
#print axioms RenewalQEC.Sequential.Run.increasing
#print axioms RenewalQEC.Sequential.Run.running_test
#print axioms RenewalQEC.Sequential.Run.test_ratio
#print axioms RenewalQEC.Sequential.Run.measurable_crossing
#print axioms RenewalQEC.Sequential.Run.prefix_bound
#print axioms RenewalQEC.Sequential.Run.anytime_bound
#print axioms RenewalQEC.Sequential.Run.S6_coverage
#print axioms RenewalQEC.Sequential.Run.S6_stopping

-- Supplement B, SequentialInformation
#print axioms RenewalQEC.Sequential.mean_hasSum
#print axioms RenewalQEC.Sequential.mean_range
#print axioms RenewalQEC.Sequential.constant_test
#print axioms RenewalQEC.Sequential.conditional_test
#print axioms RenewalQEC.Sequential.one_step
#print axioms RenewalQEC.Sequential.info_nonnegative

-- Supplement B, SequentialPolicy
#print axioms RenewalQEC.Sequential.Policy.hit_range
#print axioms RenewalQEC.Sequential.Policy.spend_range
#print axioms RenewalQEC.Sequential.Policy.visits_range
#print axioms RenewalQEC.Sequential.Policy.weighted_count
#print axioms RenewalQEC.Sequential.Policy.adaptive_test

-- Supplement B, SequentialTesting
#print axioms RenewalQEC.Sequential.test_ratios
#print axioms RenewalQEC.Sequential.binary_strict
#print axioms RenewalQEC.Sequential.binary_test
#print axioms RenewalQEC.Sequential.payoff_expectation
#print axioms RenewalQEC.Sequential.Policy.hit_add
#print axioms RenewalQEC.Sequential.Policy.hit_mono

-- Supplement B, SequentialStopping
#print axioms RenewalQEC.Sequential.Tape.split_A
#print axioms RenewalQEC.Sequential.Tape.mono_B
#print axioms RenewalQEC.Sequential.Tape.expected_nn
#print axioms RenewalQEC.Sequential.Tape.cost_integral
#print axioms RenewalQEC.Sequential.Tape.mixed_test
#print axioms RenewalQEC.Sequential.Tape.expected_cost
#print axioms RenewalQEC.Sequential.Tape.stopped_test

-- Supplement B, SequentialCost
#print axioms RenewalQEC.Sequential.Policy.hit_increasing
#print axioms RenewalQEC.Sequential.cost_conversion
#print axioms RenewalQEC.Sequential.Tape.limit_B
#print axioms RenewalQEC.Sequential.Tape.information_floor
#print axioms RenewalQEC.Sequential.impossible_zero

-- Supplement B, SequentialCalibration
#print axioms RenewalQEC.Sequential.success_limit
#print axioms RenewalQEC.Sequential.S7

-- Supplement A, DistancePlateauModel
#print axioms RenewalQEC.Distance.Plateau.site_exact
#print axioms RenewalQEC.Distance.Plateau.site_at_zero
#print axioms RenewalQEC.Distance.Plateau.factorization
#print axioms RenewalQEC.Distance.Plateau.zero_weight

-- Supplement A, DistancePlateauBounds
#print axioms RenewalQEC.Distance.Plateau.clip_le
#print axioms RenewalQEC.Distance.Plateau.weight_limit
#print axioms RenewalQEC.Distance.Plateau.clip_limit

-- Supplement A, DistancePlateauGrid
#print axioms RenewalQEC.Distance.Plateau.grid_sum
#print axioms RenewalQEC.Distance.Plateau.counts_exact
#print axioms RenewalQEC.Distance.Plateau.block0
#print axioms RenewalQEC.Distance.Plateau.block1
#print axioms RenewalQEC.Distance.Plateau.block2
#print axioms RenewalQEC.Distance.Plateau.block3
#print axioms RenewalQEC.Distance.Plateau.all_records
#print axioms RenewalQEC.Distance.Plateau.group_counts

-- Supplement A, DistancePlateauLimits
#print axioms RenewalQEC.Distance.Plateau.row_interval
#print axioms RenewalQEC.Distance.Plateau.min_of_bracket

-- Supplement A, DistancePlateauRows
#print axioms RenewalQEC.Distance.Plateau.both_rows
#print axioms RenewalQEC.Distance.Plateau.winner_value
#print axioms RenewalQEC.Distance.Plateau.loser_bound
#print axioms RenewalQEC.Distance.Plateau.common_row
#print axioms RenewalQEC.Distance.Plateau.split_row
#print axioms RenewalQEC.Distance.Plateau.row_limit

-- Supplement A, DistancePlateau
#print axioms RenewalQEC.Distance.Plateau.group_sum
#print axioms RenewalQEC.Distance.Plateau.mixture_limit
#print axioms RenewalQEC.Distance.Plateau.individual
#print axioms RenewalQEC.Distance.Plateau.charge
#print axioms RenewalQEC.Distance.Plateau.proportional_plateau

-- Supplement A, DistancePairModel
#print axioms RenewalQEC.Distance.LinearPair.state_inj
#print axioms RenewalQEC.Distance.LinearPair.single_rate
#print axioms RenewalQEC.Distance.LinearPair.atomic_law
#print axioms RenewalQEC.Distance.LinearPair.exhaustive
#print axioms RenewalQEC.Distance.LinearPair.pair_empty
#print axioms RenewalQEC.Distance.LinearPair.pair_single

-- Supplement A, DistancePairLeading
#print axioms RenewalQEC.Distance.LinearPair.factorized
#print axioms RenewalQEC.Distance.LinearPair.amplitude_limit
#print axioms RenewalQEC.Distance.LinearPair.read_limit
#print axioms RenewalQEC.Distance.LinearPair.emission_limit
#print axioms RenewalQEC.Distance.LinearPair.contribution
#print axioms RenewalQEC.Distance.LinearPair.leading

-- Supplement A, DistancePairSupport
#print axioms RenewalQEC.Distance.LinearPair.regular_choice
#print axioms RenewalQEC.Distance.LinearPair.distinct
#print axioms RenewalQEC.Distance.LinearPair.selected_record
#print axioms RenewalQEC.Distance.LinearPair.one_fault
#print axioms RenewalQEC.Distance.LinearPair.competitor
#print axioms RenewalQEC.Distance.LinearPair.conflict_sum
#print axioms RenewalQEC.Distance.LinearPair.other_sum

-- Supplement A, DistancePairRisk
#print axioms RenewalQEC.Distance.LinearPair.table_nn
#print axioms RenewalQEC.Distance.LinearPair.mix_nn
#print axioms RenewalQEC.Distance.LinearPair.mix_entry
#print axioms RenewalQEC.Distance.LinearPair.loss_sum
#print axioms RenewalQEC.Distance.LinearPair.mixture_risk

-- Supplement A, DistancePairLimit
#print axioms RenewalQEC.Distance.LinearPair.individual
#print axioms RenewalQEC.Distance.LinearPair.charge
#print axioms RenewalQEC.Distance.LinearPair.bayes_limits
#print axioms RenewalQEC.Distance.LinearPair.pair_limit

-- Supplement C,  MethodsAge
#print axioms RenewalQEC.Methods.Age.edge_one
#print axioms RenewalQEC.Methods.Age.edge_zero
#print axioms RenewalQEC.Methods.Age.edge_nonneg
#print axioms RenewalQEC.Methods.Age.edge_normalized
#print axioms RenewalQEC.Methods.Age.step_cap
#print axioms RenewalQEC.Methods.Age.exact_word
#print axioms RenewalQEC.Methods.Age.exact_mixture
#print axioms RenewalQEC.Methods.Age.pair_marginals
#print axioms RenewalQEC.Methods.Age.pair_nonneg

-- Supplement C,  MethodsMarkov
#print axioms RenewalQEC.Methods.Markov.normalized
#print axioms RenewalQEC.Methods.Markov.nonnegative
#print axioms RenewalQEC.Methods.Markov.reconstruct
#print axioms RenewalQEC.Methods.Markov.preserves

-- Supplement C,  MethodsLP
#print axioms RenewalQEC.Methods.LP.complement
#print axioms RenewalQEC.Methods.LP.bounds
#print axioms RenewalQEC.Methods.LP.binary_loss
#print axioms RenewalQEC.Methods.LP.total
#print axioms RenewalQEC.Methods.LP.iff_decoder
#print axioms RenewalQEC.Methods.LP.optimal
#print axioms RenewalQEC.Methods.LP.restrict
#print axioms RenewalQEC.Methods.LP.subset_bound
#print axioms RenewalQEC.Methods.LP.nonadditive

-- Supplement B, SequentialUncertain
#print axioms RenewalQEC.Sequential.Run.combined
#print axioms RenewalQEC.Sequential.Run.S8_paired
#print axioms RenewalQEC.Sequential.Run.S8_marginal

-- Supplement B, SequentialCounts
#print axioms RenewalQEC.Sequential.Counts.atom
#print axioms RenewalQEC.Sequential.Counts.iid

-- Supplement B, SequentialIntervals
#print axioms RenewalQEC.Sequential.Counts.upper_test
#print axioms RenewalQEC.Sequential.Counts.lower_test
#print axioms RenewalQEC.Sequential.Counts.BinCount.upper_valid
#print axioms RenewalQEC.Sequential.Counts.BinCount.lower_valid

-- Supplement B, SequentialValidation
#print axioms RenewalQEC.Sequential.validation
#print axioms RenewalQEC.Sequential.S4_deployment

-- Supplement B, SequentialMatrix
#print axioms RenewalQEC.Sequential.Counts.paired_identity
#print axioms RenewalQEC.Sequential.Counts.either_tail
#print axioms RenewalQEC.Sequential.Counts.cells
#print axioms RenewalQEC.Sequential.Counts.pairs
#print axioms RenewalQEC.Sequential.Counts.joint_paired

-- Supplement B, SequentialCertificates
#print axioms RenewalQEC.Sequential.Run.paired_counts
#print axioms RenewalQEC.Sequential.Run.marginal_counts

-- Supplement B, DistanceNumericalTilt
#print axioms RenewalQEC.Distance.Numerical.log32
#print axioms RenewalQEC.Distance.Numerical.t_bounds
#print axioms RenewalQEC.Distance.Numerical.change_negative
#print axioms RenewalQEC.Distance.Numerical.sampling_base
#print axioms RenewalQEC.Distance.Numerical.oracle_lt

-- Supplement B, DistanceNumericalRate
#print axioms RenewalQEC.Distance.Numerical.cutoff_pos
#print axioms RenewalQEC.Distance.Numerical.cutoff_le
#print axioms RenewalQEC.Distance.Numerical.decimal_power
#print axioms RenewalQEC.Distance.Numerical.fractional_small
#print axioms RenewalQEC.Distance.Numerical.moment_test
#print axioms RenewalQEC.Distance.Numerical.exponent_test

-- Supplement B, DistanceNumericalShifts
#print axioms RenewalQEC.Distance.Numerical.ν_pos
#print axioms RenewalQEC.Distance.Numerical.ν_one
#print axioms RenewalQEC.Distance.Numerical.pow_bounds
#print axioms RenewalQEC.Distance.Numerical.coarse
#print axioms RenewalQEC.Distance.Numerical.quiet_gap
#print axioms RenewalQEC.Distance.Numerical.moment

-- Supplement B, DistanceNumericalGap
#print axioms RenewalQEC.Distance.Numerical.H_pos
#print axioms RenewalQEC.Distance.Numerical.affinity_bound
#print axioms RenewalQEC.Distance.Numerical.S12_explicit

-- Supplement B, SequentialBox
#print axioms RenewalQEC.Sequential.NoisyBox.ratio_box
#print axioms RenewalQEC.Sequential.NoisyBox.rates
#print axioms RenewalQEC.Sequential.NoisyBox.enclose

-- Supplement B, SequentialWordBox
#print axioms RenewalQEC.Sequential.NoisyBox.word_box

-- Supplement B, SequentialSideBox
#print axioms RenewalQEC.Sequential.NoisyBox.digits
#print axioms RenewalQEC.Sequential.NoisyBox.scale
#print axioms RenewalQEC.Sequential.NoisyBox.read_box
#print axioms RenewalQEC.Sequential.NoisyBox.side_box
#print axioms RenewalQEC.Sequential.NoisyBox.term_box

-- Supplement B, SequentialBoxSigns
#print axioms RenewalQEC.Sequential.NoisyBox.verify
#print axioms RenewalQEC.Sequential.NoisyBox.mass_quotient
#print axioms RenewalQEC.Sequential.NoisyBox.margin_sum
#print axioms RenewalQEC.Sequential.NoisyBox.signs

-- Supplement B, SequentialNoisyBudget
#print axioms RenewalQEC.Sequential.NoisyBox.radius
#print axioms RenewalQEC.Sequential.NoisyBox.params
#print axioms RenewalQEC.Sequential.NoisyBox.true_moments
#print axioms RenewalQEC.Sequential.NoisyBox.certify
#print axioms RenewalQEC.Sequential.NoisyBox.noisy_budget

-- Supplement C,  MethodsAcquisition
#print axioms RenewalQEC.Methods.Acquisition.row_test
#print axioms RenewalQEC.Methods.Acquisition.filter_disagreement
#print axioms RenewalQEC.Methods.Acquisition.zero_iff
#print axioms RenewalQEC.Methods.Acquisition.unchanged
#print axioms RenewalQEC.Methods.Acquisition.no_gain

-- Supplement C,  MethodsPairFloors
#print axioms RenewalQEC.Methods.PairFloors.leading_gap
#print axioms RenewalQEC.Methods.PairFloors.row_charge
#print axioms RenewalQEC.Methods.PairFloors.rescale
#print axioms RenewalQEC.Methods.PairFloors.one_record
#print axioms RenewalQEC.Methods.PairFloors.single
#print axioms RenewalQEC.Methods.PairFloors.both

-- Supplement B, DistanceExpansion
#print axioms RenewalQEC.Distance.Expansion.endpoints
#print axioms RenewalQEC.Distance.Expansion.origin
#print axioms RenewalQEC.Distance.Expansion.smooth
#print axioms RenewalQEC.Distance.Expansion.separation

-- Supplement B, DistanceRemainder
#print axioms RenewalQEC.Distance.Expansion.to_zero
#print axioms RenewalQEC.Distance.Expansion.sqrt_zero
#print axioms RenewalQEC.Distance.Expansion.next_term
#print axioms RenewalQEC.Distance.Expansion.log_error
#print axioms RenewalQEC.Distance.Expansion.log_negligible
#print axioms RenewalQEC.Distance.Expansion.log_coefficient
#print axioms RenewalQEC.Distance.Expansion.log_remainder
#print axioms RenewalQEC.Distance.Expansion.ratio_quadratic
#print axioms RenewalQEC.Distance.Expansion.ratio_remainder

-- Supplement A.6, MethodsReversal
#print axioms RenewalQEC.Methods.Reversal.support
#print axioms RenewalQEC.Methods.Reversal.word
#print axioms RenewalQEC.Methods.Reversal.terminal
#print axioms RenewalQEC.Methods.Reversal.cumulative
#print axioms RenewalQEC.Methods.Reversal.flips
#print axioms RenewalQEC.Methods.Reversal.likelihood
#print axioms RenewalQEC.Methods.Reversal.involution
#print axioms RenewalQEC.Methods.Reversal.reference
#print axioms RenewalQEC.Methods.Reversal.class_masses
#print axioms RenewalQEC.Methods.Reversal.twice

-- Supplement A.6, MethodsBoundary
#print axioms RenewalQEC.Methods.Reversal.both_masses

-- Supplement A.6, MethodsPairSlope
#print axioms RenewalQEC.Methods.PairFloors.scaled_eq
#print axioms RenewalQEC.Methods.PairFloors.amp_diff
#print axioms RenewalQEC.Methods.PairFloors.em_diff
#print axioms RenewalQEC.Methods.PairFloors.term_diff

-- Supplement A.6, MethodsPairDerivative
#print axioms RenewalQEC.Methods.PairFloors.reduced
#print axioms RenewalQEC.Methods.PairFloors.channel
#print axioms RenewalQEC.Methods.PairFloors.mass_derivative

-- Supplement A.6, MethodsPairStrict
#print axioms RenewalQEC.Methods.PairFloors.advantage_deriv
#print axioms RenewalQEC.Methods.PairFloors.advantage_zero
#print axioms RenewalQEC.Methods.PairFloors.strict_gap
#print axioms RenewalQEC.Methods.PairFloors.below_single
#print axioms RenewalQEC.Methods.PairFloors.below_both

-- Supplement A.6, MethodsPairApprox
#print axioms RenewalQEC.Methods.PairFloors.path_error
#print axioms RenewalQEC.Methods.PairFloors.table_error
#print axioms RenewalQEC.Methods.PairFloors.one_sum

-- Supplement A.6, MethodsPairPolicy
#print axioms RenewalQEC.Methods.PairFloors.valid
#print axioms RenewalQEC.Methods.PairFloors.ambiguous
#print axioms RenewalQEC.Methods.PairFloors.other
#print axioms RenewalQEC.Methods.PairFloors.cell

-- Supplement A.6, MethodsPairSector
#print axioms RenewalQEC.Methods.PairFloors.read_sum
#print axioms RenewalQEC.Methods.PairFloors.reduced_loss
#print axioms RenewalQEC.Methods.PairFloors.middle_value
#print axioms RenewalQEC.Methods.PairFloors.off_sign
#print axioms RenewalQEC.Methods.PairFloors.contrast_sum
#print axioms RenewalQEC.Methods.PairFloors.exact_cost
#print axioms RenewalQEC.Methods.PairFloors.cost_bound

-- Supplement A.6, MethodsPairGlobal
#print axioms RenewalQEC.Methods.PairFloors.row_bound
#print axioms RenewalQEC.Methods.PairFloors.discrepancy_limit
#print axioms RenewalQEC.Methods.PairFloors.normalized_bound
#print axioms RenewalQEC.Methods.PairFloors.below_global

-- Supplement A.6, MethodsPairAbsolute
#print axioms RenewalQEC.Methods.PairFloors.attained
#print axioms RenewalQEC.Methods.PairFloors.sandwich
#print axioms RenewalQEC.Methods.PairFloors.scale_abs
#print axioms RenewalQEC.Methods.PairFloors.absolute_limit
#print axioms RenewalQEC.Methods.PairFloors.strict_minimax

-- Supplement C.2, MethodsTangent
#print axioms RenewalQEC.Methods.Fit.neighborhood
#print axioms RenewalQEC.Methods.Fit.tangent

-- Supplement C.2, MethodsProjection
#print axioms RenewalQEC.Methods.Fit.MetricData.normal_positive
#print axioms RenewalQEC.Methods.Fit.MetricData.coordinate
#print axioms RenewalQEC.Methods.Fit.MetricData.in_half
#print axioms RenewalQEC.Methods.Fit.MetricData.project_zero
#print axioms RenewalQEC.Methods.Fit.MetricData.continuous
#print axioms RenewalQEC.Methods.Fit.MetricData.separation
#print axioms RenewalQEC.Methods.Fit.MetricData.unique_min
#print axioms RenewalQEC.Methods.Fit.MetricData.stability

-- Supplement C.2, MethodsBoundaryLaw
#print axioms RenewalQEC.Methods.Fit.gaussian_half
#print axioms RenewalQEC.Methods.Fit.projected_atom
#print axioms RenewalQEC.Methods.Fit.active_limit

-- Supplement C.2, MethodsFitLimit
#print axioms RenewalQEC.Methods.Fit.close
#print axioms RenewalQEC.Methods.Fit.fit_limit
#print axioms RenewalQEC.Methods.Fit.active_iff

-- Supplement C.2, MethodsScoreCLT
#print axioms RenewalQEC.Methods.Fit.directions
#print axioms RenewalQEC.Methods.Fit.score_clt
#print axioms RenewalQEC.Methods.Fit.iid_fit

-- Supplement C.2, MethodsCells
#print axioms RenewalQEC.Methods.Fit.sum_classes
#print axioms RenewalQEC.Methods.Fit.expect
#print axioms RenewalQEC.Methods.Fit.sum_flips
#print axioms RenewalQEC.Methods.Fit.factor
#print axioms RenewalQEC.Methods.Fit.normalized
#print axioms RenewalQEC.Methods.Fit.smooth_cell

-- Supplement C.2, MethodsBoundaryMoments
#print axioms RenewalQEC.Methods.Fit.attenuation
#print axioms RenewalQEC.Methods.Fit.left_value
#print axioms RenewalQEC.Methods.Fit.cross_value
#print axioms RenewalQEC.Methods.Fit.identities

-- Supplement C.2, MethodsRecover
#print axioms RenewalQEC.Methods.Fit.formulas
#print axioms RenewalQEC.Methods.Fit.recover
#print axioms RenewalQEC.Methods.Fit.open_box
#print axioms RenewalQEC.Methods.Fit.smooth_inverse
#print axioms RenewalQEC.Methods.Fit.injective_derivative

-- Supplement C.2, MethodsSupport
#print axioms RenewalQEC.Methods.Fit.realize
#print axioms RenewalQEC.Methods.Fit.at_source
#print axioms RenewalQEC.Methods.Fit.raw_positive
#print axioms RenewalQEC.Methods.Fit.positive

-- Supplement C.2, MethodsFisher
#print axioms RenewalQEC.Methods.Fit.definite
#print axioms RenewalQEC.Methods.Fit.invertible
#print axioms RenewalQEC.Methods.Fit.solve_eq
#print axioms RenewalQEC.Methods.Fit.uniform

-- Supplement C.2, MethodsInfluence
#print axioms RenewalQEC.Methods.Fit.cell_deriv
#print axioms RenewalQEC.Methods.Fit.score_value
#print axioms RenewalQEC.Methods.Fit.zero_mean
#print axioms RenewalQEC.Methods.Fit.information
#print axioms RenewalQEC.Methods.Fit.reciprocity
#print axioms RenewalQEC.Methods.Fit.centered
#print axioms RenewalQEC.Methods.Fit.inverse_covariance
#print axioms RenewalQEC.Methods.Fit.local_variance

-- Supplement C.2, MethodsScores
#print axioms RenewalQEC.Methods.Fit.Shots.integral
#print axioms RenewalQEC.Methods.Fit.Shots.mean
#print axioms RenewalQEC.Methods.Fit.Shots.moment
#print axioms RenewalQEC.Methods.Fit.Shots.var
#print axioms RenewalQEC.Methods.Fit.positive_variance
#print axioms RenewalQEC.Methods.Fit.three_round_fit

-- Supplement C.2, MethodsLocalExpansion
#print axioms RenewalQEC.Methods.Fit.derivative_path
#print axioms RenewalQEC.Methods.Fit.delta_path
#print axioms RenewalQEC.Methods.Fit.log_path

-- Supplement C.2, MethodsLikelihood
#print axioms RenewalQEC.Methods.Fit.location_cont
#print axioms RenewalQEC.Methods.Fit.pairing
#print axioms RenewalQEC.Methods.Fit.completed
#print axioms RenewalQEC.Methods.Fit.limit_cont
#print axioms RenewalQEC.Methods.Fit.decompose
#print axioms RenewalQEC.Methods.Fit.expansion

-- Supplement C.2, MethodsUniformLikelihood
#print axioms RenewalQEC.Methods.Fit.on_compact
#print axioms RenewalQEC.Methods.Fit.uniform_expansion
#print axioms RenewalQEC.Methods.Fit.continuous_projected
#print axioms RenewalQEC.Methods.Fit.shrink

-- Supplement C.2, MethodsDeviance
#print axioms RenewalQEC.Methods.Fit.dev_upper
#print axioms RenewalQEC.Methods.Fit.dev_lower
#print axioms RenewalQEC.Methods.Fit.dev_contrast

-- Supplement C.2, MethodsTableBound
#print axioms RenewalQEC.Methods.Fit.full_cells
#print axioms RenewalQEC.Methods.Fit.full_near
#print axioms RenewalQEC.Methods.Fit.full_frequencies
#print axioms RenewalQEC.Methods.Fit.div_bound
#print axioms RenewalQEC.Methods.Fit.table_bound

-- Supplement C.2, MethodsLocalize
#print axioms RenewalQEC.Methods.Fit.center_ok
#print axioms RenewalQEC.Methods.Fit.at_center
#print axioms RenewalQEC.Methods.Fit.near_ok
#print axioms RenewalQEC.Methods.Fit.inside
#print axioms RenewalQEC.Methods.Fit.localization
#print axioms RenewalQEC.Methods.Fit.unscale
#print axioms RenewalQEC.Methods.Fit.bounded

-- Supplement C.2, MethodsOptimizer
#print axioms RenewalQEC.Methods.Fit.rescaled_half
#print axioms RenewalQEC.Methods.Fit.local_region
#print axioms RenewalQEC.Methods.Fit.attained
#print axioms RenewalQEC.Methods.Fit.optimal_close

-- Supplement C.2, MethodsFrequencies
#print axioms RenewalQEC.Methods.Fit.step_pos
#print axioms RenewalQEC.Methods.Fit.step_limit
#print axioms RenewalQEC.Methods.Fit.observed_eq
#print axioms RenewalQEC.Methods.Fit.location_dev
#print axioms RenewalQEC.Methods.Fit.fluctuation_score

-- Supplement C.2, MethodsTight
#print axioms RenewalQEC.Methods.Fit.Shots.entry_mean
#print axioms RenewalQEC.Methods.Fit.Shots.entry_lp
#print axioms RenewalQEC.Methods.Fit.Shots.chebyshev
#print axioms RenewalQEC.Methods.Fit.Shots.tight

-- Supplement C.2, MethodsMLE
#print axioms RenewalQEC.Methods.Fit.relative
#print axioms RenewalQEC.Methods.Fit.optimal_iff
#print axioms RenewalQEC.Methods.Fit.mle_selects
#print axioms RenewalQEC.Methods.Fit.Shots.measurable_fit
#print axioms RenewalQEC.Methods.Fit.Shots.transfer
#print axioms RenewalQEC.Methods.Fit.Shots.attainment
#print axioms RenewalQEC.Methods.Fit.Shots.approximation

-- Supplement C.2, MethodsGaussian
#print axioms RenewalQEC.Methods.Fit.gaussian_cont
#print axioms RenewalQEC.Methods.Fit.form_sum
#print axioms RenewalQEC.Methods.Fit.gaussian_law

-- Supplement C.2, MethodsConstrained
#print axioms RenewalQEC.Methods.Fit.Shots.clt
#print axioms RenewalQEC.Methods.Fit.gaussian_atom
#print axioms RenewalQEC.Methods.Fit.half_mass
#print axioms RenewalQEC.Methods.Fit.Shots.constrained
#print axioms RenewalQEC.Methods.Fit.Shots.boundary_mle

-- Supplement C.2, MethodsResidual
#print axioms RenewalQEC.Methods.Fit.interior_score
#print axioms RenewalQEC.Methods.Fit.slope_path
#print axioms RenewalQEC.Methods.Fit.residual_path

-- Supplement C.2, MethodsActive
#print axioms RenewalQEC.Methods.Fit.uniform_score
#print axioms RenewalQEC.Methods.Fit.local_side
#print axioms RenewalQEC.Methods.Fit.sign_control

-- Supplement C.2, MethodsHits
#print axioms RenewalQEC.Methods.Fit.Shots.sign_approx
#print axioms RenewalQEC.Methods.Fit.Shots.hit_limit

-- Supplement A.7, DistanceCollision
#print axioms RenewalQEC.Distance.Plateau.valid_path
#print axioms RenewalQEC.Distance.Plateau.monomial_path
#print axioms RenewalQEC.Distance.Plateau.monomial_row

-- Supplement A.7, DistanceCollisionGrid
#print axioms RenewalQEC.Distance.Plateau.partition
#print axioms RenewalQEC.Distance.Plateau.collision1
#print axioms RenewalQEC.Distance.Plateau.collision2
#print axioms RenewalQEC.Distance.Plateau.collision3
#print axioms RenewalQEC.Distance.Plateau.both_classes

-- Supplement A.7, DistanceCollisionTable
#print axioms RenewalQEC.Distance.Plateau.class_limits
#print axioms RenewalQEC.Distance.Plateau.smaller
#print axioms RenewalQEC.Distance.Plateau.collision_table
#print axioms RenewalQEC.Distance.Plateau.first_reversal

-- Supplement B, SequentialZeroError
#print axioms RenewalQEC.Sequential.Tape.no_false_positive
#print axioms RenewalQEC.Sequential.S7_zero

-- Supplement B.5, DistanceAverageGap
#print axioms RenewalQEC.Distance.Plateau.mix_control
#print axioms RenewalQEC.Distance.Plateau.scale_mix
#print axioms RenewalQEC.Distance.Plateau.average_limit
#print axioms RenewalQEC.Distance.Plateau.average_strict

-- Supplement B, DistanceClassPenalty
#print axioms RenewalQEC.Distance.Law.damage_symm
#print axioms RenewalQEC.Distance.Law.mix_damage
#print axioms RenewalQEC.Distance.Law.full_mass

-- Supplement B, DistanceClassCharge
#print axioms RenewalQEC.Distance.Law.winner_nn
#print axioms RenewalQEC.Distance.Law.cost_nn
#print axioms RenewalQEC.Distance.Law.cost_sum
#print axioms RenewalQEC.Distance.Law.live_winner
#print axioms RenewalQEC.Distance.Law.cost_disputed
#print axioms RenewalQEC.Distance.Law.damage_sum

-- Supplement B, DistanceClassUniform
#print axioms RenewalQEC.Distance.Law.average_relative
#print axioms RenewalQEC.Distance.average_bound
#print axioms RenewalQEC.Distance.Regime.average_geometric
#print axioms RenewalQEC.Distance.average_uniform

-- Supplement C,  MethodsValue
#print axioms RenewalQEC.Methods.Acquisition.evidence_nn
#print axioms RenewalQEC.Methods.Acquisition.posterior_valid
#print axioms RenewalQEC.Methods.Acquisition.prior_mean
#print axioms RenewalQEC.Methods.Acquisition.average_back
#print axioms RenewalQEC.Methods.Acquisition.gain_identity
#print axioms RenewalQEC.Methods.Acquisition.decision_value

-- Supplement C,  MethodsLibrary
#print axioms RenewalQEC.Methods.Acquisition.negative_max
#print axioms RenewalQEC.Methods.Acquisition.library_identity
#print axioms RenewalQEC.Methods.Acquisition.library_optimum

-- Supplement C,  MethodsBatch
#print axioms RenewalQEC.Methods.Acquisition.library_gain
#print axioms RenewalQEC.Methods.Acquisition.iid_normalized
#print axioms RenewalQEC.Methods.Acquisition.batch_zero
#print axioms RenewalQEC.Methods.Acquisition.best_action

-- Additional public results in CSSNonIdentifiability.lean
#print axioms RenewalQEC.card_symmDiff_add_two_mul_inter
#print axioms RenewalQEC.two_mul_card_union_eq
#print axioms RenewalQEC.card_union_eq_symmDiff_add_inter
#print axioms RenewalQEC.card_symmDiff_le_add
#print axioms RenewalQEC.card_le_card_symmDiff_add
#print axioms RenewalQEC.symmDiff_inter_distrib_right
#print axioms RenewalQEC.symmDiff_eq_union_of_disjoint
#print axioms RenewalQEC.symmDiff_empty_left
#print axioms RenewalQEC.symmDiff_empty_right
#print axioms RenewalQEC.symmDiff_self_empty
#print axioms RenewalQEC.card_symmDiff_mod_two
#print axioms RenewalQEC.totalSymmDiff_empty
#print axioms RenewalQEC.totalSymmDiff_insert
#print axioms RenewalQEC.CSSCode.inKer_iff_syndrome_zero
#print axioms RenewalQEC.CSSCode.inKer_empty
#print axioms RenewalQEC.CSSCode.inKer_symmDiff
#print axioms RenewalQEC.CSSCode.syndrome_symmDiff
#print axioms RenewalQEC.CSSCode.syndrome_eq_iff_symmDiff_inKer
#print axioms RenewalQEC.CSSCode.totalSymmDiff_inKer
#print axioms RenewalQEC.CSSCode.totalSymmDiff_mem_stabX
#print axioms RenewalQEC.CSSCode.no_weight_one_ker
#print axioms RenewalQEC.CSSCode.classOf_eq_iff
#print axioms RenewalQEC.CSSCode.classOf_eq_zeroClass_iff
#print axioms RenewalQEC.CSSCode.barLClass_ne_zeroClass
#print axioms RenewalQEC.CSSCode.card_ge_dist_of_class_ne_zero
#print axioms RenewalQEC.CSSCode.mem_stabX_of_inKer_of_card_lt
#print axioms RenewalQEC.cssDeadTimeRet_zero
#print axioms RenewalQEC.cssDeadTimeRet_K
#print axioms RenewalQEC.multiWordProb_deadTime_eq_cssDeadTimeRet
#print axioms RenewalQEC.cssWitnessMassOfLaw_deadTime
#print axioms RenewalQEC.cssSyndromeDistOfLaw_deadTime_horizon_eq
#print axioms RenewalQEC.wordProb_cssDeadTime_eq_zero_of_not_adm
#print axioms RenewalQEC.multiWordProb_cssDeadTime_eq_zero_of_not_adm
#print axioms RenewalQEC.wordProb_cssDeadTime_nonneg
#print axioms RenewalQEC.multiWordProb_cssDeadTime_nonneg
#print axioms RenewalQEC.witness_compatible_decomp
#print axioms RenewalQEC.boundary_card_bounds
#print axioms RenewalQEC.leadTraj_equiv_pairs
#print axioms RenewalQEC.cssLimitingThreshold_mem_Ioo
#print axioms RenewalQEC.subleadTerm_mem_Icc

-- Additional public results in CSSRelativeRisk.lean
#print axioms RenewalQEC.syndrome_totalSymmDiff
#print axioms RenewalQEC.syndrome_terminalErr_eq_of_record_eq
#print axioms RenewalQEC.cssRefCorr_witness
#print axioms RenewalQEC.cssRefCorr_compat
#print axioms RenewalQEC.cssJointMassOfLaw_deadTime
#print axioms RenewalQEC.cssJointMass_witness
#print axioms RenewalQEC.cssJointMass_nonneg
#print axioms RenewalQEC.risk_cssJointMass_deterministic
#print axioms RenewalQEC.mwDecoderFun_correct_of_low_weight
#print axioms RenewalQEC.sum_multiWordProb_round_subset
#print axioms RenewalQEC.cssUnionConst_pos

-- Additional public results in FiniteSampleCertification.lean
#print axioms RenewalQEC.mkCertParam_ret
#print axioms RenewalQEC.isCompact_paramBox
#print axioms RenewalQEC.tailSurvival_zero
#print axioms RenewalQEC.tailSurvival_succ
#print axioms RenewalQEC.tailSurvival_nonneg
#print axioms RenewalQEC.sum_tailSurvival_mul_returnProb
#print axioms RenewalQEC.sum_tailSurvival_le_mean
#print axioms RenewalQEC.chainProdNat_nonneg
#print axioms RenewalQEC.chainProdNat_append_cons
#print axioms RenewalQEC.chainProdNat_map_val
#print axioms RenewalQEC.sort_split_at_pivot
#print axioms RenewalQEC.chainProdNat_split_at_pivot
#print axioms RenewalQEC.chainProdNat_sort_pair
#print axioms RenewalQEC.sum_chainProdNat_Ioo
#print axioms RenewalQEC.sum_prefix_tailSurvival
#print axioms RenewalQEC.sum_suffix_tailSurvival
#print axioms RenewalQEC.sum_suffixWeight_filter
#print axioms RenewalQEC.exactRenewalSetPMF_nonneg
#print axioms RenewalQEC.sum_exactRenewalSetPMF_filter_nonempty
#print axioms RenewalQEC.sum_exactRenewalSetPMF_all
#print axioms RenewalQEC.wordProb_eq_of_sum_filter_subset
#print axioms RenewalQEC.continuous_certParam_p
#print axioms RenewalQEC.continuous_certParam_rVec
#print axioms RenewalQEC.continuous_certParam_qL
#print axioms RenewalQEC.continuous_certParam_qR
#print axioms RenewalQEC.continuous_certParam_ret
#print axioms RenewalQEC.continuous_forwardMoments
#print axioms RenewalQEC.continuous_paramChainProd
#print axioms RenewalQEC.continuous_paramSubsetProb
#print axioms RenewalQEC.continuous_paramWordProb
#print axioms RenewalQEC.continuous_rep3IdealMargin
#print axioms RenewalQEC.prefixXor_telescoping
#print axioms RenewalQEC.prefixXor_xor
#print axioms RenewalQEC.prefixXor_eq_wordParity
#print axioms RenewalQEC.continuous_bernoulliInteriorProb
#print axioms RenewalQEC.continuous_rep3NoisyMargin
#print axioms RenewalQEC.rep3NoisyMargin_allZero_factored

-- Additional public results in HorizonNonIdentifiability.lean
#print axioms RenewalQEC.deadTimeRet_zero
#print axioms RenewalQEC.deadTimeRet_K
#print axioms RenewalQEC.wordProb_deadTime_eq_zero_of_not_adm
#print axioms RenewalQEC.multiWordProb_eq_zero_of_not_adm
#print axioms RenewalQEC.wordProb_deadTime_nonneg
#print axioms RenewalQEC.wordProb_deadTime_le_one
#print axioms RenewalQEC.wordProb_deadTime_le_p_of_nonempty
#print axioms RenewalQEC.multiWordProb_le_pow_activeQubits
#print axioms RenewalQEC.unitSyn_ne_zero
#print axioms RenewalQEC.unitSyn_injective
#print axioms RenewalQEC.singleRecord_injective
#print axioms RenewalQEC.splitRecord_injective
#print axioms RenewalQEC.card_singleBoundaryRecords
#print axioms RenewalQEC.card_singleInteriorRecords
#print axioms RenewalQEC.card_boundarySplitRecords
#print axioms RenewalQEC.wordParity_xor
#print axioms RenewalQEC.rep3Syndrome_xor_const
#print axioms RenewalQEC.rep3Syndrome_eq_iff_xor_const
#print axioms RenewalQEC.rep3Syndrome_eq_unitSyn_of_unique_true
#print axioms RenewalQEC.rep3Syndrome_eq_unitSyn_of_unique_false
#print axioms RenewalQEC.sum_active3_le
#print axioms RenewalQEC.tailBoundConst_nonneg
#print axioms RenewalQEC.rep3JointMass_decomp
#print axioms RenewalQEC.singleTraj_syndrome_and_class
#print axioms RenewalQEC.singleRecord_unique_le2
#print axioms RenewalQEC.thirdQubit_spec
#print axioms RenewalQEC.rep3JointMass_deadTime_eq

-- Additional public results in LinearCorrelatedPairsCSS.lean
#print axioms RenewalQEC.linearPairsStepProb_nonneg
#print axioms RenewalQEC.sum_linearPairsStepProb_eq_one

-- Additional public results in BayesDecision.lean
#print axioms RenewalQEC.le_maxClassMass
#print axioms RenewalQEC.exists_eq_maxClassMass
#print axioms RenewalQEC.recordExcessRisk_nonneg
#print axioms RenewalQEC.bayesRisk_nonneg
#print axioms RenewalQEC.bayesRisk_pos_of_two_pos_classes
#print axioms RenewalQEC.sum_recordExcessRisk_subset_le
#print axioms RenewalQEC.maxClassMass_bool
#print axioms RenewalQEC.bayesRisk_bool
#print axioms RenewalQEC.isCompact_decoderSimplex
#print axioms RenewalQEC.continuous_risk_table

-- Additional public results in FiniteHoeffding.lean
#print axioms RenewalQEC.hasSubgaussianMGF_centered_of_mem_Icc_neg_one_one
#print axioms RenewalQEC.hoeffdingRadius_nonneg
#print axioms RenewalQEC.two_mul_exp_hoeffdingRadius

-- Additional public results in RenewalProcess.lean
#print axioms RenewalQEC.WaitingTimeLaw.pmf_le_mul_pmf
#print axioms RenewalQEC.WaitingTimeLaw.one_le_mean
#print axioms RenewalQEC.WaitingTimeLaw.mean_pos
#print axioms RenewalQEC.WaitingTimeLaw.rate_pos
#print axioms RenewalQEC.WaitingTimeLaw.rate_le_one
#print axioms RenewalQEC.WaitingTimeLaw.sum_pmf_le_one
#print axioms RenewalQEC.returnProb_zero
#print axioms RenewalQEC.returnProb_one
#print axioms RenewalQEC.returnProb_two
#print axioms RenewalQEC.pmf_two_eq_returnProb_sub_sq
#print axioms RenewalQEC.returnProb_nonneg
#print axioms RenewalQEC.returnProb_le_one
#print axioms RenewalQEC.returnProb_deadTime
#print axioms RenewalQEC.twoPointPMF_nonneg
#print axioms RenewalQEC.twoPointPMF_eq_zero_of_lt
#print axioms RenewalQEC.twoPointPMF_eq_zero_of_gt
#print axioms RenewalQEC.twoPointPMF_summable
#print axioms RenewalQEC.twoPointPMF_tsum
#print axioms RenewalQEC.twoPointPMF_mean_summable
#print axioms RenewalQEC.twoPointPMF_tsum_mean
#print axioms RenewalQEC.deadTimeWaitingLaw_mean
#print axioms RenewalQEC.deadTimeWaitingLaw_rate
#print axioms RenewalQEC.deadTimeWaitingLaw_returnProb
#print axioms RenewalQEC.wordSupport_subsetWord
#print axioms RenewalQEC.subsetWord_wordSupport
#print axioms RenewalQEC.sum_neg_one_pow_card_powerset
#print axioms RenewalQEC.subsetProb_empty
#print axioms RenewalQEC.subsetProb_singleton
#print axioms RenewalQEC.sort_pair_of_lt
#print axioms RenewalQEC.subsetProb_pair
#print axioms RenewalQEC.sum_wordProb
#print axioms RenewalQEC.sum_multiWordProb
#print axioms RenewalQEC.sum_wordProb_at_round
#print axioms RenewalQEC.sum_wordProb_at_pair
#print axioms RenewalQEC.chainProd_congr
#print axioms RenewalQEC.pairwise_lt_sort
#print axioms RenewalQEC.wordProb_congr_lags
#print axioms RenewalQEC.chainProd_eq_zero_of_head_gap
#print axioms RenewalQEC.subsetProb_deadTime_horizon_eq_zero
#print axioms RenewalQEC.subsetProb_deadTime_succ_eq_zero
#print axioms RenewalQEC.sort_triple_fin3
#print axioms RenewalQEC.subsetProb_triple_fin3

-- Additional public results in NoisySyndromeCSS.lean
#print axioms RenewalQEC.cumErr_last
#print axioms RenewalQEC.cumSyndromeRecord_last
#print axioms RenewalQEC.flipCount_le
#print axioms RenewalQEC.flipCount_eq_zero_iff
#print axioms RenewalQEC.flipCount_pos_iff
#print axioms RenewalQEC.interFlipCount_le
#print axioms RenewalQEC.interFlipCount_eq_zero_iff
#print axioms RenewalQEC.noisyReadoutProb_nonneg
#print axioms RenewalQEC.noisyReadoutProb_le_one
#print axioms RenewalQEC.bernoulli_vec_sum_one
#print axioms RenewalQEC.sum_noisyReadoutProb_eq_one
#print axioms RenewalQEC.symmDiff_cancel_right_both
#print axioms RenewalQEC.symmDiff_four
#print axioms RenewalQEC.WitnessPartition_disj_12_R
#print axioms RenewalQEC.WitnessPartition_symmDiff_12_R
#print axioms RenewalQEC.noisyRefCorr_syndrome_compat
#print axioms RenewalQEC.noisyJointMass_nonneg
#print axioms RenewalQEC.noisyWitnessRecord_last
#print axioms RenewalQEC.noisyRefCorr_witness
#print axioms RenewalQEC.cumSyndromeRecord_eq_noisyWitness_iff
#print axioms RenewalQEC.R_mem_weightMSupports
#print axioms RenewalQEC.weightMSupports_nonempty
#print axioms RenewalQEC.card_ge_halfDist_of_syndrome_R
#print axioms RenewalQEC.weightMSubsets_nonempty
#print axioms RenewalQEC.muMin_le_flipCount
#print axioms RenewalQEC.exists_attaining_muMin
#print axioms RenewalQEC.card_terminalErr_le_trajWeight
#print axioms RenewalQEC.weightM_traj_structure
#print axioms RenewalQEC.bdCount_le_halfDist
#print axioms RenewalQEC.Q_ro_zero_eq_card
#print axioms RenewalQEC.kappaCrit_pos
#print axioms RenewalQEC.Q_ro_nonneg
#print axioms RenewalQEC.Q_ro_ge_Q_ro_zero_mul
#print axioms RenewalQEC.noisyLimitingMargin_eq_mul_scaled
#print axioms RenewalQEC.noisyScaledMargin_strictMono
#print axioms RenewalQEC.multiWordProb_cssDeadTime_le_pow
#print axioms RenewalQEC.termMWDecoderFun_correct_of_low_weight
#print axioms RenewalQEC.sum_wordProb_nonempty_le
#print axioms RenewalQEC.sum_multiWordProb_all_active_le

-- Additional public results in SpatiallyCorrelatedCSS.lean
#print axioms RenewalQEC.roundSupp_totalTraj
#print axioms RenewalQEC.card_terminalErr_totalTraj_le
#print axioms RenewalQEC.sum_bgSeqProb_eq_one
#print axioms RenewalQEC.combinedJointMass_nonneg
#print axioms RenewalQEC.sum_bgStepProb_eq_one
#print axioms RenewalQEC.bgStepProb_nonneg
#print axioms RenewalQEC.bgSeqProb_exact
#print axioms RenewalQEC.totalTraj_involutive
#print axioms RenewalQEC.bgSeqProb_le_pow

-- Additional public results in SyndromeIdentification.lean
#print axioms RenewalQEC.paritySign_xor
#print axioms RenewalQEC.paritySign_sq
#print axioms RenewalQEC.paritySign_eq_linear
#print axioms RenewalQEC.paritySign_mul_eq_linear
#print axioms RenewalQEC.sum_wordProb_paritySign
#print axioms RenewalQEC.sum_wordProb_paritySign_pair
#print axioms RenewalQEC.sum_fin3_prod
#print axioms RenewalQEC.idealSingleCheckMoment_eq
#print axioms RenewalQEC.idealCrossCheckMoment_eq_zero
#print axioms RenewalQEC.idealCrossCheckMoment_eq_pos
#print axioms RenewalQEC.sum_bernoulliWordProb_factor
#print axioms RenewalQEC.sum_bernoulliWordProb
#print axioms RenewalQEC.sum_bernoulliWordProb_adj_xor
#print axioms RenewalQEC.noisyMomentL_eq
#print axioms RenewalQEC.noisyMomentR_eq
#print axioms RenewalQEC.noisyCrossMoment_factor
#print axioms RenewalQEC.spitzMeanA_eq
#print axioms RenewalQEC.spitzMeanB_eq
#print axioms RenewalQEC.spitzCov_eq

-- Additional public results in TerminalReadoutCSS.lean
#print axioms RenewalQEC.termReadoutProb_nonneg
#print axioms RenewalQEC.termReadoutProb_le_pow
#print axioms RenewalQEC.sum_termReadoutProb_eq_one
#print axioms RenewalQEC.effCumSyndromeRecord_last
#print axioms RenewalQEC.effCumSyndromeRecord_interFlipCount
#print axioms RenewalQEC.noisyTermJointMass_nonneg
#print axioms RenewalQEC.termWitnessRecord_last
#print axioms RenewalQEC.noisyRefCorr_termWitness
#print axioms RenewalQEC.term_weightM_each_flip
#print axioms RenewalQEC.term_weightM_interFlipCount_ge
#print axioms RenewalQEC.cumErr_zero_eq
#print axioms RenewalQEC.cumErr_succ_eq

-- Additional public results in ThreeRoundWitness.lean
#print axioms RenewalQEC.rep3Syndrome_refCorrection
#print axioms RenewalQEC.rep3Syndrome_eq_zero_iff
#print axioms RenewalQEC.rep3JointMass_nonneg
#print axioms RenewalQEC.rep3JointMass_allZero
#print axioms RenewalQEC.wordParity_fin3
#print axioms RenewalQEC.witnessLawA_params
#print axioms RenewalQEC.witnessLawB_params

-- Additional public results in TwoRoundSwitching.lean
#print axioms RenewalQEC.iidGeomLaw_mean
#print axioms RenewalQEC.twoRoundWaitingLaw_rate
#print axioms RenewalQEC.twoRoundWaitingLaw_returnProb_one
#print axioms RenewalQEC.repSyndrome_eq_iff
#print axioms RenewalQEC.wordProb_two_abc
#print axioms RenewalQEC.switchWI_strictMono
#print axioms RenewalQEC.switchWX_strictAnti
#print axioms RenewalQEC.switchThreshold_spec
#print axioms RenewalQEC.one_sub_mul_le_one_sub_pow
#print axioms RenewalQEC.splitBurstThreshold_spec
#print axioms RenewalQEC.split_syndrome_limiting_thresholds_general

-- Supplement C,  MethodsTrellis
#print axioms RenewalQEC.Methods.Trellis.backward_eq
#print axioms RenewalQEC.Methods.Trellis.dual
#print axioms RenewalQEC.Methods.Trellis.cut
#print axioms RenewalQEC.Methods.Trellis.bridge
#print axioms RenewalQEC.Methods.Trellis.compressed
#print axioms RenewalQEC.Methods.Trellis.baseline

-- Supplement C,  MethodsCavity
#print axioms RenewalQEC.Methods.Trellis.path_message
#print axioms RenewalQEC.Methods.Trellis.rescale
#print axioms RenewalQEC.Methods.Trellis.independent_input
#print axioms RenewalQEC.Methods.Trellis.cavity

-- Supplement C,  MethodsTolerance
#print axioms RenewalQEC.Methods.LP.split_loss
#print axioms RenewalQEC.Methods.LP.tolerance_bound
#print axioms RenewalQEC.Methods.LP.numerical_tie
#print axioms RenewalQEC.Methods.LP.symmetric_optimal
#print axioms RenewalQEC.Methods.LP.posterior_optimal

-- Supplement C,  MethodsDelayedValue
#print axioms RenewalQEC.Methods.Acquisition.example_valid
#print axioms RenewalQEC.Methods.Acquisition.two_shots

-- Supplement B.5, MethodsHistogram
#print axioms RenewalQEC.Methods.AuditF.fiber_size
#print axioms RenewalQEC.Methods.AuditF.slot_bijective
#print axioms RenewalQEC.Methods.AuditF.histogram_count

-- Supplement B.5, MethodsRecordCounts
#print axioms RenewalQEC.Methods.AuditF.flip_hist
#print axioms RenewalQEC.Methods.AuditF.free
#print axioms RenewalQEC.Methods.AuditF.same_record
#print axioms RenewalQEC.Methods.AuditF.orbit_records
#print axioms RenewalQEC.Methods.AuditF.record_count
#print axioms RenewalQEC.Methods.AuditF.overlap_iff

-- Supplement B.5, MethodsCrossing
#print axioms RenewalQEC.Methods.AuditF.crossing_value
#print axioms RenewalQEC.Methods.AuditF.sorted_plan
#print axioms RenewalQEC.Methods.AuditF.best

-- Supplement B.5, MethodsTradeoff
#print axioms RenewalQEC.Methods.AuditF.gap_pos
#print axioms RenewalQEC.Methods.AuditF.valid
#print axioms RenewalQEC.Methods.AuditF.outside
#print axioms RenewalQEC.Methods.AuditF.inside
#print axioms RenewalQEC.Methods.AuditF.realized
#print axioms RenewalQEC.Methods.AuditF.lower
#print axioms RenewalQEC.Methods.AuditF.sorted_optimal
#print axioms RenewalQEC.Methods.AuditF.sorted_exists
#print axioms RenewalQEC.Methods.AuditF.no_conflict

-- Supplement B.5, MethodsGrouped
#print axioms RenewalQEC.Methods.AuditF.bucket_pos
#print axioms RenewalQEC.Methods.AuditF.mean_bounds
#print axioms RenewalQEC.Methods.AuditF.compress
#print axioms RenewalQEC.Methods.AuditF.mean_const
#print axioms RenewalQEC.Methods.AuditF.grouped_optimal

-- Supplement A.3, MethodsCompact
#print axioms RenewalQEC.Methods.CompactCSS.positive
#print axioms RenewalQEC.Methods.CompactCSS.envelope
#print axioms RenewalQEC.Methods.CompactCSS.peak_expansion
#print axioms RenewalQEC.Methods.CompactCSS.corrected

-- Supplement A.3, MethodsRep5
#print axioms RenewalQEC.Methods.CompactCSS.counts
#print axioms RenewalQEC.Methods.CompactCSS.endpoint_test
#print axioms RenewalQEC.Methods.CompactCSS.peak_limit
#print axioms RenewalQEC.Methods.CompactCSS.refutation

-- Supplement B.4, MethodsBase
#print axioms RenewalQEC.Methods.TiltB.base_pos
#print axioms RenewalQEC.Methods.TiltB.log_change
#print axioms RenewalQEC.Methods.TiltB.exp_entropy
#print axioms RenewalQEC.Methods.TiltB.half
#print axioms RenewalQEC.Methods.TiltB.lower_root

-- Supplement B.4, MethodsChange
#print axioms RenewalQEC.Methods.TiltB.finite_lower
#print axioms RenewalQEC.Methods.TiltB.unit_risk
#print axioms RenewalQEC.Methods.TiltB.liminf_bound

-- Supplement B.4, MethodsTest
#print axioms RenewalQEC.Methods.TiltB.small_noise
#print axioms RenewalQEC.Methods.TiltB.numerical_bound

-- Supplements A.2 and B.1, MethodsRight
#print axioms RenewalQEC.Methods.Rate.of_meromorphic
#print axioms RenewalQEC.Methods.Rate.sign
#print axioms RenewalQEC.Methods.Rate.Germ.sub
#print axioms RenewalQEC.Methods.Rate.Germ.div
#print axioms RenewalQEC.Methods.Rate.Germ.ordered
#print axioms RenewalQEC.Methods.Rate.Germ.congr
#print axioms RenewalQEC.Methods.Rate.Germ.min
#print axioms RenewalQEC.Methods.Rate.Germ.max
#print axioms RenewalQEC.Methods.Rate.sum

-- Supplements A.2 and B.1, MethodsRemovable
#print axioms RenewalQEC.Methods.Rate.remove
#print axioms RenewalQEC.Methods.Rate.Germ.extend
#print axioms RenewalQEC.Methods.Rate.Germ.linear

-- Supplements A.2 and B.1, MethodsPrice
#print axioms RenewalQEC.Methods.Rate.price_le
#print axioms RenewalQEC.Methods.Rate.price_hit
#print axioms RenewalQEC.Methods.Rate.dual_price

-- Supplements A.2 and B.1, MethodsFinite
#print axioms RenewalQEC.Methods.Rate.Germ.add
#print axioms RenewalQEC.Methods.Rate.Germ.mul
#print axioms RenewalQEC.Methods.Rate.Germ.abs
#print axioms RenewalQEC.Methods.Rate.Germ.lt
#print axioms RenewalQEC.Methods.Rate.maximum
#print axioms RenewalQEC.Methods.Rate.Regular.bayes
#print axioms RenewalQEC.Methods.Rate.Regular.margin
#print axioms RenewalQEC.Methods.Rate.stable
#print axioms RenewalQEC.Methods.Rate.minimax_germ

-- Supplements A.2 and B.1, MethodsCodeRate
#print axioms RenewalQEC.Methods.Rate.point
#print axioms RenewalQEC.Methods.Rate.experiment_regular
#print axioms RenewalQEC.Methods.Rate.penalty_germ
#print axioms RenewalQEC.Methods.Rate.ideal_linear
#print axioms RenewalQEC.Methods.Rate.plateau_linear
#print axioms RenewalQEC.Methods.Rate.horizon_regular
#print axioms RenewalQEC.Methods.Rate.horizon_pos
#print axioms RenewalQEC.Methods.Rate.horizon_linear

-- Supplements A.2 and B.1, MethodsSix
#print axioms RenewalQEC.Methods.Rate.split_limit
#print axioms RenewalQEC.Methods.Rate.gaps

-- Supplements A.2 and B.1, MethodsSplitRisk
#print axioms RenewalQEC.Methods.Rate.complementary
#print axioms RenewalQEC.Methods.Rate.charge
#print axioms RenewalQEC.Methods.Rate.uniform
#print axioms RenewalQEC.Methods.Rate.split_risk

-- Supplement A.4, MethodsThin
#print axioms RenewalQEC.Methods.Readout.structure_of_thin
#print axioms RenewalQEC.Methods.Readout.factor
#print axioms RenewalQEC.Methods.Readout.cap
#print axioms RenewalQEC.Methods.Readout.barrier
#print axioms RenewalQEC.Methods.Readout.expansion

-- Supplement A.4, MethodsRootSlope
#print axioms RenewalQEC.Methods.Readout.scaled_derivative
#print axioms RenewalQEC.Methods.Readout.simple
#print axioms RenewalQEC.Methods.Readout.signs
#print axioms RenewalQEC.Methods.Readout.displacement

-- Supplement A.4, MethodsWitnessPoly
#print axioms RenewalQEC.Methods.Readout.single_degree
#print axioms RenewalQEC.Methods.Readout.single_eval
#print axioms RenewalQEC.Methods.Readout.class_poly
#print axioms RenewalQEC.Methods.Readout.contrast_poly
#print axioms RenewalQEC.Methods.Readout.contrast_limit

-- Supplement A.4, MethodsInterp
#print axioms RenewalQEC.Methods.Interp.node_mem
#print axioms RenewalQEC.Methods.Interp.nodes_inj
#print axioms RenewalQEC.Methods.Interp.value_continuous
#print axioms RenewalQEC.Methods.Interp.slope_continuous
#print axioms RenewalQEC.Methods.Interp.differentiate
#print axioms RenewalQEC.Methods.Interp.reconstruct
#print axioms RenewalQEC.Methods.Interp.convergence

-- Supplement A.4, MethodsRootStability
#print axioms RenewalQEC.Methods.Interp.local_injectivity
#print axioms RenewalQEC.Methods.Interp.confine
#print axioms RenewalQEC.Methods.Interp.stable

-- Supplement A.4, MethodsPerturbed
#print axioms RenewalQEC.Methods.Interp.sign_split
#print axioms RenewalQEC.Methods.Interp.crossing

-- Supplement A.4, MethodsNoisyCrossing
#print axioms RenewalQEC.Methods.Readout.other_classes
#print axioms RenewalQEC.Methods.Readout.exact_crossing
#print axioms RenewalQEC.Methods.Readout.law_mass
#print axioms RenewalQEC.Methods.Readout.stationary_crossing

-- Supplement A.6, MethodsBackground
#print axioms RenewalQEC.Methods.Spatial.path_limit
#print axioms RenewalQEC.Methods.Spatial.nonempty_limit
#print axioms RenewalQEC.Methods.Spatial.canonical
#print axioms RenewalQEC.Methods.Spatial.reference_limit
#print axioms RenewalQEC.Methods.Spatial.deviation
#print axioms RenewalQEC.Methods.Spatial.domination

-- Supplement A.6, MethodsBackgroundMass
#print axioms RenewalQEC.Methods.Spatial.mass_le
#print axioms RenewalQEC.Methods.Spatial.mass_error
#print axioms RenewalQEC.Methods.Spatial.risk_le
#print axioms RenewalQEC.Methods.Spatial.continuous_coefficient

-- Supplement A.6, MethodsDressed
#print axioms RenewalQEC.Methods.Spatial.leading
#print axioms RenewalQEC.Methods.Spatial.along

-- Supplement A.6, MethodsSpatialRisk
#print axioms RenewalQEC.Methods.Spatial.positive
#print axioms RenewalQEC.Methods.Spatial.constant_pos
#print axioms RenewalQEC.Methods.Spatial.bounds

-- Supplement A.6, MethodsSpatialFloor
#print axioms RenewalQEC.Methods.Spatial.survives

-- Supplement A.6, MethodsSpatialCases
#print axioms RenewalQEC.Methods.Spatial.weak_or_three
#print axioms RenewalQEC.Methods.Spatial.five
#print axioms RenewalQEC.Methods.Spatial.small

-- Supplement A.6, MethodsSpatialCost
#print axioms RenewalQEC.Methods.Spatial.no_flip_cost
#print axioms RenewalQEC.Methods.Spatial.other_cost

-- Supplement A.6, MethodsSpatialOrder
#print axioms RenewalQEC.Methods.Spatial.envelope
#print axioms RenewalQEC.Methods.Spatial.term_le
#print axioms RenewalQEC.Methods.Spatial.orders

-- Supplement A.6, MethodsSpatialCrossing
#print axioms RenewalQEC.Methods.Spatial.class_poly
#print axioms RenewalQEC.Methods.Spatial.contrast_poly
#print axioms RenewalQEC.Methods.Spatial.contrast_limit
#print axioms RenewalQEC.Methods.Spatial.other_classes
#print axioms RenewalQEC.Methods.Spatial.exact_crossing

-- Supplement A.6, MethodsHyperedges
#print axioms RenewalQEC.Methods.Spatial.normalized
#print axioms RenewalQEC.Methods.Spatial.fired_nonnegative
#print axioms RenewalQEC.Methods.Spatial.degree_bound
#print axioms RenewalQEC.Methods.Spatial.degree_two
#print axioms RenewalQEC.Methods.Spatial.amplitudes
#print axioms RenewalQEC.Methods.Spatial.weak
#print axioms RenewalQEC.Methods.Spatial.independent
#print axioms RenewalQEC.Methods.Spatial.critical

-- Supplements B.3 and C.4, MethodsOverlapPair
#print axioms RenewalQEC.Methods.Overlap.capped
#print axioms RenewalQEC.Methods.Overlap.cross_min
#print axioms RenewalQEC.Methods.Overlap.opposite
#print axioms RenewalQEC.Methods.Overlap.twice
#print axioms RenewalQEC.Methods.Overlap.cap_loss
#print axioms RenewalQEC.Methods.Overlap.sandwich

-- Supplements B.3 and C.4, MethodsOverlapTilt
#print axioms RenewalQEC.Methods.Overlap.centered
#print axioms RenewalQEC.Methods.Overlap.scalar
#print axioms RenewalQEC.Methods.Overlap.exact_tilt
#print axioms RenewalQEC.Methods.Overlap.zero

-- Supplements B.3 and C.4, MethodsOverlapWindow
#print axioms RenewalQEC.Methods.Overlap.concentrate
#print axioms RenewalQEC.Methods.Overlap.weak_law

-- Supplements B.3 and C.4, MethodsTwoEnds
#print axioms RenewalQEC.Methods.Ends.nonneg
#print axioms RenewalQEC.Methods.Ends.moment
#print axioms RenewalQEC.Methods.Ends.bound
#print axioms RenewalQEC.Methods.Ends.marginal
#print axioms RenewalQEC.Methods.Ends.xor_loss

-- Supplements B.3 and C.4, MethodsTwoTail
#print axioms RenewalQEC.Methods.Ends.base
#print axioms RenewalQEC.Methods.Ends.geometric
#print axioms RenewalQEC.Methods.Ends.vanishes
#print axioms RenewalQEC.Methods.Ends.renewal_weight
#print axioms RenewalQEC.Methods.Ends.markov_loss

-- Supplements B.3 and C.4, MethodsDiverging
#print axioms RenewalQEC.Methods.LargeProduct.log_scale
#print axioms RenewalQEC.Methods.LargeProduct.scale_top
#print axioms RenewalQEC.Methods.LargeProduct.equivalent
#print axioms RenewalQEC.Methods.LargeProduct.diverges

-- Supplements B.3 and C.4, MethodsUpdate
#print axioms RenewalQEC.Methods.Update.partial_mass
#print axioms RenewalQEC.Methods.Update.candidate
#print axioms RenewalQEC.Methods.Update.mixture

-- Supplement A, MethodsTerminalOrder
#print axioms RenewalQEC.Methods.TerminalOrder.bound
#print axioms RenewalQEC.Methods.TerminalOrder.negligible

-- Supplement A, MethodsPreserving
#print axioms RenewalQEC.Methods.Preserving.sandwich
#print axioms RenewalQEC.Methods.Preserving.continuous_coeff
#print axioms RenewalQEC.Methods.Preserving.comparison
#print axioms RenewalQEC.Methods.Preserving.all_firings
#print axioms RenewalQEC.Methods.Preserving.leading

-- Supplement A, MethodsPreservingCrossing
#print axioms RenewalQEC.Methods.Preserving.contrast_limit
#print axioms RenewalQEC.Methods.Preserving.other_classes
#print axioms RenewalQEC.Methods.Preserving.exact_crossing

-- Supplements A and F, MethodsPairCosets
#print axioms RenewalQEC.Methods.Cosets.parity
#print axioms RenewalQEC.Methods.Cosets.automatic

-- Supplements A and F, MethodsPatchChecks
#print axioms RenewalQEC.Methods.Patch.disjoint
#print axioms RenewalQEC.Methods.Patch.row_inj
#print axioms RenewalQEC.Methods.Patch.left
#print axioms RenewalQEC.Methods.Patch.unit
#print axioms RenewalQEC.Methods.Patch.pair
#print axioms RenewalQEC.Methods.Patch.selected_toggle
#print axioms RenewalQEC.Methods.Patch.other_toggle
#print axioms RenewalQEC.Methods.Patch.logical_toggle

-- Supplements A and F, MethodsPatchRecord
#print axioms RenewalQEC.Methods.Patch.normalized
#print axioms RenewalQEC.Methods.Patch.nonneg
#print axioms RenewalQEC.Methods.Patch.decode
#print axioms RenewalQEC.Methods.Patch.norm
#print axioms RenewalQEC.Methods.Patch.selected_obs
#print axioms RenewalQEC.Methods.Patch.view

-- Supplements A and F, MethodsPatchBound
#print axioms RenewalQEC.Methods.Patch.change
#print axioms RenewalQEC.Methods.Patch.same
#print axioms RenewalQEC.Methods.Patch.opposite
#print axioms RenewalQEC.Methods.Patch.bound

-- Supplements A and F, MethodsPatchLimits
#print axioms RenewalQEC.Methods.Patch.fixed
#print axioms RenewalQEC.Methods.Patch.quadratic
#print axioms RenewalQEC.Methods.Patch.sparse

-- Supplements A and F, MethodsPatchColumns
#print axioms RenewalQEC.Methods.Patch.at_rows
#print axioms RenewalQEC.Methods.Patch.even
#print axioms RenewalQEC.Methods.Patch.odd
#print axioms RenewalQEC.Methods.Patch.rim
#print axioms RenewalQEC.Methods.Patch.check_product
#print axioms RenewalQEC.Methods.Patch.columns

-- Supplements A and F, MethodsPatchDistance
#print axioms RenewalQEC.Methods.Patch.all_columns
#print axioms RenewalQEC.Methods.Patch.lower
#print axioms RenewalQEC.Methods.Patch.row_logical
#print axioms RenewalQEC.Methods.Patch.distance
#print axioms RenewalQEC.Methods.Patch.subadditive
#print axioms RenewalQEC.Methods.Patch.vertical
#print axioms RenewalQEC.Methods.Patch.horizontal

-- Supplements C–E, MethodsEmpirical
#print axioms RenewalQEC.Methods.Scores.frequency
#print axioms RenewalQEC.Methods.Scores.guard
#print axioms RenewalQEC.Methods.Scores.impact
#print axioms RenewalQEC.Methods.Scores.interaction
#print axioms RenewalQEC.Methods.Scores.crossover
#print axioms RenewalQEC.Methods.Scores.range
#print axioms RenewalQEC.Methods.Scores.suppression_ratio
#print axioms RenewalQEC.Methods.Scores.accumulation
#print axioms RenewalQEC.Methods.Scores.reset_identity

-- Supplement A.6, minimax values restricted to the boundary records
#print axioms RenewalQEC.Methods.PairFloors.restricted_attained
#print axioms RenewalQEC.Methods.PairFloors.restricted_bounds
#print axioms RenewalQEC.Methods.PairFloors.restricted_limit
#print axioms RenewalQEC.Methods.PairFloors.boundary_limits

-- Main Theorem 3 and the selection rule in F.1
#print axioms RenewalQEC.Distance.distance_separation
#print axioms RenewalQEC.Methods.Scores.order_spec

-- Theorem 3 and Supplement G
#print axioms RenewalQEC.Transition.crossover_identity
#print axioms RenewalQEC.Transition.crossover_strict
#print axioms RenewalQEC.Transition.crossover_unique
#print axioms RenewalQEC.Transition.cutoff_certified
#print axioms RenewalQEC.Transition.tilt_difference
#print axioms RenewalQEC.Transition.pointwise
#print axioms RenewalQEC.Transition.conflict_lower
#print axioms RenewalQEC.Transition.retain_lower
#print axioms RenewalQEC.Transition.explicit_root
#print axioms RenewalQEC.Transition.cutoff_side
#print axioms RenewalQEC.Transition.coordinate_order
#print axioms RenewalQEC.Transition.cutoff_recurrence
#print axioms RenewalQEC.Distance.recurrence_log_ratio

-- Theorem 3. Uniform recovery on the continuous renewal family.
#print axioms RenewalQEC.Distance.Interval.central_cap
#print axioms RenewalQEC.Distance.Interval.choose_cap
#print axioms RenewalQEC.Distance.Interval.peak_floor
#print axioms RenewalQEC.Distance.Interval.local_step
#print axioms RenewalQEC.Distance.Interval.window_steps
#print axioms RenewalQEC.Distance.Interval.window_floor
#print axioms RenewalQEC.Distance.Interval.mass_pos
#print axioms RenewalQEC.Distance.Interval.change_mass
#print axioms RenewalQEC.Distance.Interval.Model.group_range
#print axioms RenewalQEC.Distance.Interval.Model.group_large
#print axioms RenewalQEC.Distance.Interval.root_diff
#print axioms RenewalQEC.Distance.Interval.Model.group_change
#print axioms RenewalQEC.Distance.Interval.gap_id
#print axioms RenewalQEC.Distance.Interval.gap_nn
#print axioms RenewalQEC.Distance.Interval.gap_cost
#print axioms RenewalQEC.Distance.Law.bill_nn
#print axioms RenewalQEC.Distance.Law.cell_nn
#print axioms RenewalQEC.Distance.Law.cell_le
#print axioms RenewalQEC.Distance.Law.cell_live
#print axioms RenewalQEC.Distance.Law.class_bill
#print axioms RenewalQEC.Distance.Law.edgeGap_nn
#print axioms RenewalQEC.Distance.Law.bill_sum
#print axioms RenewalQEC.Distance.Law.transfer
#print axioms RenewalQEC.Distance.Interval.anchored
#print axioms RenewalQEC.Distance.Interval.four_to_one
#print axioms RenewalQEC.Distance.Interval.margin_exact
#print axioms RenewalQEC.Distance.Interval.nonconstant
#print axioms RenewalQEC.Distance.Interval.record_cost
#print axioms RenewalQEC.Distance.Interval.lower_sum
#print axioms RenewalQEC.Distance.Interval.Model.local_floor
#print axioms RenewalQEC.Distance.Interval.Model.necessity
#print axioms RenewalQEC.Distance.Interval.Model.liminf_pos
#print axioms RenewalQEC.Distance.Interval.sharp_cutoff
#print axioms RenewalQEC.Distance.Interval.score_eq
#print axioms RenewalQEC.Distance.Interval.score_pos
#print axioms RenewalQEC.Distance.Interval.margins
#print axioms RenewalQEC.Distance.Interval.ratio_range
#print axioms RenewalQEC.Distance.Interval.tilt_eq
#print axioms RenewalQEC.Distance.Interval.moving_zero
#print axioms RenewalQEC.Distance.Interval.Model.interior
#print axioms RenewalQEC.Distance.Interval.Model.alternatives
#print axioms RenewalQEC.Distance.Interval.Model.moving_lower
#print axioms RenewalQEC.Distance.Interval.Model.sign
#print axioms RenewalQEC.Distance.Interval.Model.odds_growth
#print axioms RenewalQEC.Distance.Interval.Model.normalizer
#print axioms RenewalQEC.Distance.Interval.large_distance
#print axioms RenewalQEC.Distance.Law.meet_bound
#print axioms RenewalQEC.Distance.Law.meet_symm
#print axioms RenewalQEC.Distance.Law.boundary_cap
#print axioms RenewalQEC.Distance.Law.major_cap
#print axioms RenewalQEC.Distance.Law.minor_cap
#print axioms RenewalQEC.Distance.Law.oracle_cap
#print axioms RenewalQEC.Distance.Interval.bin_sum
#print axioms RenewalQEC.Distance.Interval.sub_slab
#print axioms RenewalQEC.Distance.Interval.inverse_count
#print axioms RenewalQEC.Distance.Interval.sqrt_ratio
#print axioms RenewalQEC.Distance.Interval.slab_total
#print axioms RenewalQEC.Distance.Interval.panel_size
#print axioms RenewalQEC.Distance.Interval.panel_bounds
#print axioms RenewalQEC.Distance.Interval.round_score
#print axioms RenewalQEC.Distance.Interval.good_counts
#print axioms RenewalQEC.Distance.Interval.local_choose
#print axioms RenewalQEC.Distance.Interval.binomial
#print axioms RenewalQEC.Distance.Interval.central_sharp
#print axioms RenewalQEC.Distance.Interval.oracle_scale
#print axioms RenewalQEC.Distance.Interval.bernstein
#print axioms RenewalQEC.Distance.Interval.power_diff
#print axioms RenewalQEC.Distance.Interval.power_slack
#print axioms RenewalQEC.Distance.Law.entry_pos
#print axioms RenewalQEC.Distance.Law.product_tilt
#print axioms RenewalQEC.Distance.Law.product_aff
#print axioms RenewalQEC.Distance.Law.gap_sum
#print axioms RenewalQEC.Distance.Law.relative_transfer
#print axioms RenewalQEC.Distance.Law.single_gap
#print axioms RenewalQEC.Distance.Interval.Model.room
#print axioms RenewalQEC.Distance.Interval.Model.quiet
#print axioms RenewalQEC.Distance.Interval.Model.nn
#print axioms RenewalQEC.Distance.Interval.Model.floor
#print axioms RenewalQEC.Distance.Interval.Model.pos
#print axioms RenewalQEC.Distance.Interval.Model.bounds
#print axioms RenewalQEC.Distance.Interval.Model.le_worst
#print axioms RenewalQEC.Distance.Interval.Model.penalty_bounds
#print axioms RenewalQEC.Distance.Interval.Model.pair_lower
#print axioms RenewalQEC.Distance.Interval.Model.large
#print axioms RenewalQEC.Distance.Interval.Model.root_bounds
#print axioms RenewalQEC.Distance.Interval.Model.cutoff_range
#print axioms RenewalQEC.Distance.Interval.Model.critical
#print axioms RenewalQEC.Distance.Interval.Model.coordinate
#print axioms RenewalQEC.Distance.Interval.Model.at_root
#print axioms RenewalQEC.Distance.Interval.Model.below_iff
#print axioms RenewalQEC.Distance.Interval.telescope
#print axioms RenewalQEC.Distance.Interval.weighted_slab
#print axioms RenewalQEC.Distance.Interval.Model.slope_pos
#print axioms RenewalQEC.Distance.Interval.Model.coeff_pos
#print axioms RenewalQEC.Distance.Interval.quad_bound
#print axioms RenewalQEC.Distance.Interval.Model.linear
#print axioms RenewalQEC.Distance.Interval.Model.quadratic
#print axioms RenewalQEC.Distance.Interval.avg_step
#print axioms RenewalQEC.Distance.Interval.avg_one
#print axioms RenewalQEC.Distance.Interval.centered_avg
#print axioms RenewalQEC.Distance.Interval.avg_lower
#print axioms RenewalQEC.Distance.Interval.avg_scale
#print axioms RenewalQEC.Distance.Interval.split_swap
#print axioms RenewalQEC.Distance.Interval.block_lower
#print axioms RenewalQEC.Distance.Interval.witness_nn
#print axioms RenewalQEC.Distance.Interval.share_pos
#print axioms RenewalQEC.Distance.Interval.Window.group_floor
#print axioms RenewalQEC.Distance.Interval.Window.total
#print axioms RenewalQEC.Distance.Interval.Model.quotient
#print axioms RenewalQEC.Distance.Interval.Model.paper_penalty
#print axioms RenewalQEC.Distance.Interval.Model.pair_eq
#print axioms RenewalQEC.Distance.Interval.theorem3
#print axioms RenewalQEC.Distance.Interval.split_step
#print axioms RenewalQEC.Distance.Interval.split_add
#print axioms RenewalQEC.Distance.Interval.block_succ
#print axioms RenewalQEC.Distance.Interval.bump_hist
#print axioms RenewalQEC.Distance.Interval.count_expansion
#print axioms RenewalQEC.Distance.Interval.mon_prod
#print axioms RenewalQEC.Distance.Interval.Model.finite_upper
#print axioms RenewalQEC.Distance.Interval.Model.uniform
#print axioms RenewalQEC.Distance.Interval.Model.design_limit
#print axioms RenewalQEC.Distance.Interval.Model.sufficiency
#print axioms RenewalQEC.Distance.Interval.Window.signs
#print axioms RenewalQEC.Distance.Interval.normalized_root
#print axioms RenewalQEC.Distance.Interval.Window.single

-- Supplement G.2, uniform critical rate
#print axioms RenewalQEC.Distance.Interval.balance_nn
#print axioms RenewalQEC.Distance.Interval.balance_le
#print axioms RenewalQEC.Distance.Interval.balanced_cost
#print axioms RenewalQEC.Distance.Law.balanced_sum
#print axioms RenewalQEC.Distance.Law.balanced_le
#print axioms RenewalQEC.Distance.Law.balanced_transfer
#print axioms RenewalQEC.Distance.Interval.Model.power_relative
#print axioms RenewalQEC.Distance.Interval.wt_join
#print axioms RenewalQEC.Distance.Interval.err_split
#print axioms RenewalQEC.Distance.Interval.wt_nonneg
#print axioms RenewalQEC.Distance.Interval.wt_pos
#print axioms RenewalQEC.Distance.Interval.err_sum
#print axioms RenewalQEC.Distance.Interval.block_bound
#print axioms RenewalQEC.Distance.Interval.two_blocks
#print axioms RenewalQEC.Distance.Interval.coin_step
#print axioms RenewalQEC.Distance.Interval.coin_cap
#print axioms RenewalQEC.Distance.Interval.envelope_step
#print axioms RenewalQEC.Distance.Interval.envelope_cap
#print axioms RenewalQEC.Distance.Interval.Model.reserve_pos
#print axioms RenewalQEC.Distance.Interval.Model.factor_pos
#print axioms RenewalQEC.Distance.Interval.atom_lower
#print axioms RenewalQEC.Distance.Interval.Model.design_gap
#print axioms RenewalQEC.Distance.Interval.Model.rate_finite
#print axioms RenewalQEC.Distance.Interval.wt_cons
#print axioms RenewalQEC.Distance.Interval.wt_sum
#print axioms RenewalQEC.Distance.Interval.peel
#print axioms RenewalQEC.Distance.Interval.mixture
#print axioms RenewalQEC.Distance.Interval.small_ball
#print axioms RenewalQEC.Distance.Interval.Model.critical_bound
#print axioms RenewalQEC.Distance.Interval.Model.subset_rate
#print axioms RenewalQEC.Distance.Interval.uniform_rate
#print axioms RenewalQEC.Distance.Law.twice
#print axioms RenewalQEC.Distance.Law.root_pos
#print axioms RenewalQEC.Distance.Law.tilted_pos
#print axioms RenewalQEC.Distance.Law.tilted_sum
#print axioms RenewalQEC.Distance.Law.reverse_sum
#print axioms RenewalQEC.Distance.Law.tilted_overlap
#print axioms RenewalQEC.Distance.Law.odds_word
#print axioms RenewalQEC.Distance.Law.tilted_word
#print axioms RenewalQEC.Distance.Law.gap_err
#print axioms RenewalQEC.Distance.Law.balanced_identity
#print axioms RenewalQEC.Distance.Law.atom_concentration
#print axioms RenewalQEC.Distance.Law.weighted_gap

-- Supplement G.1, G.2 and general deployment in Proposition S5
#print axioms RenewalQEC.Methods.Rate.conflict_le
#print axioms RenewalQEC.Methods.Rate.conflict_dual
#print axioms RenewalQEC.Methods.Rate.half_conflict
#print axioms RenewalQEC.Distance.Interval.root_error
#print axioms RenewalQEC.Distance.Interval.root_asymptotic
#print axioms RenewalQEC.Distance.Interval.Model.cutoff_error
#print axioms RenewalQEC.Distance.Interval.cutoff_asymptotic
#print axioms RenewalQEC.Distance.Interval.Model.markov_below
#print axioms RenewalQEC.Distance.Interval.Model.inner_strict
#print axioms RenewalQEC.Distance.Interval.Model.upper_slope
#print axioms RenewalQEC.Distance.Interval.Model.tilt_below
#print axioms RenewalQEC.Distance.Interval.Model.separated_bound
#print axioms RenewalQEC.Distance.Interval.Model.geometric
#print axioms RenewalQEC.Sequential.disagreement_bound
#print axioms RenewalQEC.Sequential.reference_guard

-- Supplement G. Finite lists, calibration and noisy experiments
#print axioms RenewalQEC.Distance.Interval.Sampling.samples_ok
#print axioms RenewalQEC.Distance.Interval.affinity_min
#print axioms RenewalQEC.Distance.Interval.product_affinity
#print axioms RenewalQEC.Distance.Interval.regular_of_bounds
#print axioms RenewalQEC.Distance.Interval.affinity_power
#print axioms RenewalQEC.Distance.Interval.Model.paid_bounds
#print axioms RenewalQEC.Distance.Interval.Model.cost_bounds
#print axioms RenewalQEC.Distance.Interval.Model.cost_pair
#print axioms RenewalQEC.Distance.Interval.Model.no_information
#print axioms RenewalQEC.Distance.SuppG.step
#print axioms RenewalQEC.Distance.SuppG.linear
#print axioms RenewalQEC.Distance.SuppG.mono
#print axioms RenewalQEC.Distance.SuppG.const
#print axioms RenewalQEC.Distance.SuppG.second
#print axioms RenewalQEC.Distance.SuppG.exchange
#print axioms RenewalQEC.Distance.SuppG.centered_exchange
#print axioms RenewalQEC.Distance.Interval.Model.compact_box
#print axioms RenewalQEC.Distance.Box.bounds
#print axioms RenewalQEC.Distance.Box.sep
#print axioms RenewalQEC.Distance.Box.atom_lb
#print axioms RenewalQEC.Distance.Box.reserve
#print axioms RenewalQEC.Distance.Box.aff_lo
#print axioms RenewalQEC.Distance.Box.aff_hi
#print axioms RenewalQEC.Distance.Box.floor_pos
#print axioms RenewalQEC.Distance.Box.floor
#print axioms RenewalQEC.Distance.Comparison.U_symm
#print axioms RenewalQEC.Distance.Comparison.U_lower
#print axioms RenewalQEC.Distance.Comparison.U_rule
#print axioms RenewalQEC.Distance.Comparison.sandwich
#print axioms RenewalQEC.Distance.Interval.width_pos
#print axioms RenewalQEC.Distance.Interval.Model.budget_lower
#print axioms RenewalQEC.Distance.Interval.Model.budget_necessary
#print axioms RenewalQEC.Distance.Surface.split_root
#print axioms RenewalQEC.Distance.Surface.P9
#print axioms RenewalQEC.Distance.TwoRecords.coords
#print axioms RenewalQEC.Distance.TwoRecords.logs
#print axioms RenewalQEC.Distance.TwoRecords.curve_bound
#print axioms RenewalQEC.Distance.TwoRecords.F_bound
#print axioms RenewalQEC.Distance.TwoRecords.F_square
#print axioms RenewalQEC.Distance.SuppG.fluct_join
#print axioms RenewalQEC.Distance.SuppG.count_norm
#print axioms RenewalQEC.Distance.SuppG.kernel_nn
#print axioms RenewalQEC.Distance.SuppG.half_count
#print axioms RenewalQEC.Distance.SuppG.weighted_fluct
#print axioms RenewalQEC.Distance.SuppG.charged_nn
#print axioms RenewalQEC.Distance.SuppG.bill_nn
#print axioms RenewalQEC.Distance.SuppG.paid_share
#print axioms RenewalQEC.Distance.SuppG.compare_point
#print axioms RenewalQEC.Distance.Interval.scalar_moment
#print axioms RenewalQEC.Distance.Interval.Model.budget_sufficient
#print axioms RenewalQEC.Distance.SuppG.negligible
#print axioms RenewalQEC.Distance.SuppG.bad_small
#print axioms RenewalQEC.Distance.SuppG.constant_small
#print axioms RenewalQEC.Distance.SuppG.Z_reverse
#print axioms RenewalQEC.Distance.Interval.Observes.trans
#print axioms RenewalQEC.Distance.Interval.Observes.sample
#print axioms RenewalQEC.Distance.Interval.Model.data_processing
#print axioms RenewalQEC.Distance.Interval.observes_map
#print axioms RenewalQEC.Distance.Interval.Sampling.map
#print axioms RenewalQEC.Distance.Interval.Model.source_sampling
#print axioms RenewalQEC.Distance.Interval.Model.source_regular
#print axioms RenewalQEC.Distance.Law.base_pos
#print axioms RenewalQEC.Distance.Law.scaled_pos
#print axioms RenewalQEC.Distance.Law.scaled_mass
#print axioms RenewalQEC.Distance.SuppG.budget_nn
#print axioms RenewalQEC.Distance.SuppG.witness
#print axioms RenewalQEC.Distance.SuppG.finite_rule
#print axioms RenewalQEC.Distance.SuppG.largest_exists
#print axioms RenewalQEC.Distance.SuppG.relative_cap
#print axioms RenewalQEC.Distance.SuppG.list_upper
#print axioms RenewalQEC.Distance.SuppG.charged_sum
#print axioms RenewalQEC.Distance.SuppG.list_floor
#print axioms RenewalQEC.Distance.SuppG.list_lower
#print axioms RenewalQEC.Distance.SuppG.finite_list
#print axioms RenewalQEC.Distance.Law.Physical.largeA
#print axioms RenewalQEC.Distance.Law.Physical.cap
#print axioms RenewalQEC.Distance.Law.Physical.endpoint
#print axioms RenewalQEC.Distance.Law.Physical.mixed
#print axioms RenewalQEC.Distance.Law.Physical.small
#print axioms RenewalQEC.Distance.Law.Physical.middle
#print axioms RenewalQEC.Distance.Law.Physical.interior
#print axioms RenewalQEC.Distance.Interval.Model.physical
#print axioms RenewalQEC.Distance.Box.price_pos
#print axioms RenewalQEC.Distance.Box.bill
#print axioms RenewalQEC.Distance.Box.optimize
#print axioms RenewalQEC.Distance.Box.decision
#print axioms RenewalQEC.Distance.Law.flip_boundary
#print axioms RenewalQEC.Distance.Law.meet_floor
#print axioms RenewalQEC.Distance.Law.oracle_upper
#print axioms RenewalQEC.Distance.Law.aff_pos
#print axioms RenewalQEC.Distance.Law.sym_pos
#print axioms RenewalQEC.Distance.Law.sym_norm
#print axioms RenewalQEC.Distance.Law.sym_mean
#print axioms RenewalQEC.Distance.Law.variance_pos
#print axioms RenewalQEC.Distance.Law.endpoint_floor
#print axioms RenewalQEC.Distance.SuppG.tilt_of_powers
#print axioms RenewalQEC.Distance.SuppG.product_weight
#print axioms RenewalQEC.Distance.SuppG.Tilt.identity
#print axioms RenewalQEC.Distance.SuppG.Tilt.sharp
#print axioms RenewalQEC.Distance.SuppG.stationary
#print axioms RenewalQEC.Distance.SuppG.shift_eq
#print axioms RenewalQEC.Distance.SuppG.pair_min
#print axioms RenewalQEC.Distance.SuppG.posA
#print axioms RenewalQEC.Distance.SuppG.pair_pos
#print axioms RenewalQEC.Distance.SuppG.pair_sharp
#print axioms RenewalQEC.Distance.Interval.probe_law
#print axioms RenewalQEC.Distance.Interval.Model.small
#print axioms RenewalQEC.Distance.Interval.Model.probe_range
#print axioms RenewalQEC.Distance.Interval.Model.probe_change
#print axioms RenewalQEC.Distance.Interval.Model.probe_sampling
#print axioms RenewalQEC.Distance.Interval.root_change
#print axioms RenewalQEC.Distance.Interval.Model.probe_regular
#print axioms RenewalQEC.Distance.Interval.Model.probe_predicts
#print axioms RenewalQEC.Distance.Interval.Model.probe_iff
#print axioms RenewalQEC.Distance.Box.gap_bound
#print axioms RenewalQEC.Distance.Box.gap_both
#print axioms RenewalQEC.Distance.Box.pow_bound
#print axioms RenewalQEC.Distance.Box.gap_power
#print axioms RenewalQEC.Distance.Interval.record_bracket
#print axioms RenewalQEC.Distance.Interval.Model.records_iff
#print axioms RenewalQEC.Distance.Interval.rows_observed
#print axioms RenewalQEC.Distance.Interval.drop_last
#print axioms RenewalQEC.Distance.Interval.mark_law
#print axioms RenewalQEC.Distance.Interval.pair_xor
#print axioms RenewalQEC.Distance.Interval.syndrome_probes
#print axioms RenewalQEC.Distance.Comparison.risk_rate
#print axioms RenewalQEC.Distance.Comparison.experiment_rate
#print axioms RenewalQEC.Distance.SuppG.sharp_at_minimum
#print axioms RenewalQEC.Distance.Box.const_pos
#print axioms RenewalQEC.Distance.Box.oracle_sharp
#print axioms RenewalQEC.Distance.Surface.scale_checks
#print axioms RenewalQEC.Distance.Surface.upper_transfer
#print axioms RenewalQEC.Distance.Surface.lower_transfer
#print axioms RenewalQEC.Distance.Surface.signs
#print axioms RenewalQEC.Distance.Surface.crossings
#print axioms RenewalQEC.Distance.SuppG.Centered.cap
#print axioms RenewalQEC.Distance.SuppG.abs_test
#print axioms RenewalQEC.Distance.SuppG.Centered.spread
#print axioms RenewalQEC.Distance.SuppG.Centered.bottom
#print axioms RenewalQEC.Distance.Interval.Model.G1
#print axioms RenewalQEC.Distance.Interval.Model.G2
#print axioms RenewalQEC.Distance.Law.rival_pos
#print axioms RenewalQEC.Distance.Law.half_sum
#print axioms RenewalQEC.Distance.Law.scaled_inj
#print axioms RenewalQEC.Distance.Law.high_b
#print axioms RenewalQEC.Distance.Law.distinct_tilts
#print axioms RenewalQEC.Distance.SuppG.mgf
#print axioms RenewalQEC.Distance.SuppG.cooling
#print axioms RenewalQEC.Distance.SuppG.quadratic_mgf
#print axioms RenewalQEC.Distance.SuppG.square_moment
#print axioms RenewalQEC.Distance.Surface.P1
#print axioms RenewalQEC.Distance.Surface.between
#print axioms RenewalQEC.Distance.Surface.fibre
#print axioms RenewalQEC.Distance.Surface.P2
#print axioms RenewalQEC.Distance.TwoRecords.quiet
#print axioms RenewalQEC.Distance.TwoRecords.H_pos
#print axioms RenewalQEC.Distance.TwoRecords.active
#print axioms RenewalQEC.Distance.TwoRecords.scaled
#print axioms RenewalQEC.Distance.TwoRecords.half
#print axioms RenewalQEC.Distance.TwoRecords.exp_pair
#print axioms RenewalQEC.Distance.TwoRecords.cosh_pair
#print axioms RenewalQEC.Distance.TwoRecords.var_eq
#print axioms RenewalQEC.Distance.TwoRecords.var_floor
#print axioms RenewalQEC.Distance.TwoRecords.G3
#print axioms RenewalQEC.Distance.SuppG.mix_sum
#print axioms RenewalQEC.Distance.SuppG.mix_pos
#print axioms RenewalQEC.Distance.SuppG.mix_bound
#print axioms RenewalQEC.Distance.SuppG.aff_le
#print axioms RenewalQEC.Distance.SuppG.triple_cap
#print axioms RenewalQEC.Distance.SuppG.g2
#print axioms RenewalQEC.Distance.Law.tilt_pos
#print axioms RenewalQEC.Distance.Law.G2
#print axioms RenewalQEC.Distance.SuppG.test_bound
#print axioms RenewalQEC.Distance.SuppG.test_rise
#print axioms RenewalQEC.Distance.SuppG.test_cost
#print axioms RenewalQEC.Distance.SuppG.Centered.top
#print axioms RenewalQEC.Distance.Interval.Model.moving_pair_floor

-- Supplement G. Localized comparisons and finite menus
#print axioms RenewalQEC.Distance.Surface.loss_bound
#print axioms RenewalQEC.Distance.Surface.deviation
#print axioms RenewalQEC.Distance.Surface.block_floor
#print axioms RenewalQEC.Distance.Surface.P7
#print axioms RenewalQEC.Distance.Surface.height_correction
#print axioms RenewalQEC.Distance.Surface.holder
#print axioms RenewalQEC.Distance.Surface.channel
#print axioms RenewalQEC.Distance.Surface.matching_event
#print axioms RenewalQEC.Distance.Surface.P8
#print axioms RenewalQEC.Distance.Surface.choose_box
#print axioms RenewalQEC.Distance.Surface.P6_tail
#print axioms RenewalQEC.Distance.Surface.P10
#print axioms RenewalQEC.Distance.Surface.collections
#print axioms RenewalQEC.Distance.Surface.long_paths
#print axioms RenewalQEC.Distance.Surface.P11
#print axioms RenewalQEC.Distance.Surface.P4
#print axioms RenewalQEC.Distance.Surface.menu
#print axioms RenewalQEC.Distance.Surface.P3

-- Supplement G. Normalization corrections and two-record recovery
#print axioms RenewalQEC.Distance.Comparison.rescale
#print axioms RenewalQEC.Distance.Comparison.corrections
#print axioms RenewalQEC.Distance.Comparison.correction_limit
#print axioms RenewalQEC.Distance.TwoRecords.compatible
#print axioms RenewalQEC.Distance.TwoRecords.coarse
#print axioms RenewalQEC.Distance.TwoRecords.syndrome_cap
#print axioms RenewalQEC.Distance.TwoRecords.calibration_cap
#print axioms RenewalQEC.Distance.TwoRecords.model
#print axioms RenewalQEC.Distance.TwoRecords.interiorJ
#print axioms RenewalQEC.Distance.TwoRecords.nn
#print axioms RenewalQEC.Distance.TwoRecords.no_shift
#print axioms RenewalQEC.Distance.TwoRecords.quiet_site
#print axioms RenewalQEC.Distance.TwoRecords.rho_floor
#print axioms RenewalQEC.Distance.TwoRecords.displaced
#print axioms RenewalQEC.Distance.TwoRecords.shift_cap
#print axioms RenewalQEC.Distance.TwoRecords.all_shifts
#print axioms RenewalQEC.Distance.TwoRecords.sampling
#print axioms RenewalQEC.Distance.TwoRecords.budget_point
#print axioms RenewalQEC.Distance.TwoRecords.pair_budget
#print axioms RenewalQEC.Distance.TwoRecords.pair_exponential
#print axioms RenewalQEC.Distance.SuppG.half_nn
#print axioms RenewalQEC.Distance.SuppG.half_total
#print axioms RenewalQEC.Distance.SuppG.loss_bound
#print axioms RenewalQEC.Distance.SuppG.weighted

-- Supplement G. Readout sensitivity and transfer to normalized limits
#print axioms RenewalQEC.Distance.Surface.posterior_ratio
#print axioms RenewalQEC.Distance.Surface.bit_difference
#print axioms RenewalQEC.Distance.Surface.local_control
#print axioms RenewalQEC.Distance.Surface.derivative_bound
#print axioms RenewalQEC.Distance.Surface.bit_slope
#print axioms RenewalQEC.Distance.Surface.readout_slope
#print axioms RenewalQEC.Distance.Surface.gap_bounds
#print axioms RenewalQEC.Distance.Surface.log_slope
#print axioms RenewalQEC.Distance.Surface.path_limit
#print axioms RenewalQEC.Distance.Surface.square_transfer

-- Supplement G. One-record impossibility by rational score bounds
#print axioms RenewalQEC.Distance.OneRecord.check_exp
#print axioms RenewalQEC.Distance.OneRecord.witness_nn
#print axioms RenewalQEC.Distance.OneRecord.witness_one
#print axioms RenewalQEC.Distance.OneRecord.leftJ
#print axioms RenewalQEC.Distance.OneRecord.rightJ
#print axioms RenewalQEC.Distance.OneRecord.midJ
#print axioms RenewalQEC.Distance.OneRecord.left_mean
#print axioms RenewalQEC.Distance.OneRecord.left_base
#print axioms RenewalQEC.Distance.OneRecord.left_site
#print axioms RenewalQEC.Distance.OneRecord.right_mean
#print axioms RenewalQEC.Distance.OneRecord.right_base
#print axioms RenewalQEC.Distance.OneRecord.right_site
#print axioms RenewalQEC.Distance.OneRecord.tilted_score
#print axioms RenewalQEC.Distance.OneRecord.base_floor
#print axioms RenewalQEC.Distance.OneRecord.inside
#print axioms RenewalQEC.Distance.OneRecord.deployment
#print axioms RenewalQEC.Distance.OneRecord.calibration
#print axioms RenewalQEC.Distance.OneRecord.one_record
#print axioms RenewalQEC.Distance.OneRecord.two_threshold
#print axioms RenewalQEC.Distance.OneRecord.below_tail
#print axioms RenewalQEC.Distance.OneRecord.moment_tail
#print axioms RenewalQEC.Distance.OneRecord.product_floor
#print axioms RenewalQEC.Distance.OneRecord.flag_mean
#print axioms RenewalQEC.Distance.OneRecord.low_mean
#print axioms RenewalQEC.Distance.OneRecord.high_mean
#print axioms RenewalQEC.Distance.OneRecord.flag_bound
#print axioms RenewalQEC.Distance.OneRecord.low_bound
#print axioms RenewalQEC.Distance.OneRecord.high_bound

-- Supplement G. The fixed calibration budget on the entire interval
#print axioms RenewalQEC.Distance.TwoRecords.net
#print axioms RenewalQEC.Distance.TwoRecords.atom_ratio
#print axioms RenewalQEC.Distance.TwoRecords.word_ratio
#print axioms RenewalQEC.Distance.TwoRecords.risk_ratio
#print axioms RenewalQEC.Distance.TwoRecords.cal_ratio
#print axioms RenewalQEC.Distance.TwoRecords.pay_ratio
#print axioms RenewalQEC.Distance.TwoRecords.choose_rule
#print axioms RenewalQEC.Distance.TwoRecords.menu_bound
#print axioms RenewalQEC.Distance.TwoRecords.linear_small
#print axioms RenewalQEC.Distance.TwoRecords.arbitrarily_small
#print axioms RenewalQEC.Distance.TwoRecords.interval_exponent
#print axioms RenewalQEC.Distance.TwoRecords.interval_threshold
#print axioms RenewalQEC.Distance.TwoRecords.more_records
#print axioms RenewalQEC.Distance.TwoRecords.fixed_budget

-- Supplement G. Measured words and the probability estimate for sparse cuts
#print axioms RenewalQEC.Distance.Surface.boost_mean
#print axioms RenewalQEC.Distance.Surface.score_mean
#print axioms RenewalQEC.Distance.Surface.boost_pos
#print axioms RenewalQEC.Distance.Surface.either_nonzero
#print axioms RenewalQEC.Distance.Surface.tilt_cap
#print axioms RenewalQEC.Distance.Surface.tilted_mean
#print axioms RenewalQEC.Distance.Surface.measured_zero
#print axioms RenewalQEC.Distance.Surface.measured_one
#print axioms RenewalQEC.Distance.Surface.measured_flag
#print axioms RenewalQEC.Distance.Surface.joint_cap
#print axioms RenewalQEC.Distance.Surface.joint_swap
#print axioms RenewalQEC.Distance.Surface.coupled_P6
#print axioms RenewalQEC.Distance.Surface.path_score
#print axioms RenewalQEC.Distance.Surface.P6
#print axioms RenewalQEC.Distance.Surface.expected_disagreements

-- Supplement G. Sharp constant-order interval risk with a fixed calibration budget
#print axioms RenewalQEC.Distance.TwoRecords.bill_sandwich
#print axioms RenewalQEC.Distance.TwoRecords.mesh_cap
#print axioms RenewalQEC.Distance.TwoRecords.uniform_two
#print axioms RenewalQEC.Distance.TwoRecords.constant_order
#print axioms RenewalQEC.Distance.TwoRecords.atom_cont
#print axioms RenewalQEC.Distance.TwoRecords.reverse_order
#print axioms RenewalQEC.Distance.TwoRecords.uniform_half
#print axioms RenewalQEC.Distance.TwoRecords.supports_joint
#print axioms RenewalQEC.Distance.TwoRecords.interpolate
#print axioms RenewalQEC.Distance.TwoRecords.bill_interp
#print axioms RenewalQEC.Distance.TwoRecords.see_law
#print axioms RenewalQEC.Distance.TwoRecords.bill_eq
#print axioms RenewalQEC.Distance.TwoRecords.node_mem
#print axioms RenewalQEC.Distance.TwoRecords.bracket
#print axioms RenewalQEC.Distance.TwoRecords.mesh_size
#print axioms RenewalQEC.Distance.TwoRecords.decay_step
#print axioms RenewalQEC.Distance.TwoRecords.row_sum
#print axioms RenewalQEC.Distance.SuppG.pair_weight
#print axioms RenewalQEC.Distance.SuppG.Tilt.offset
#print axioms RenewalQEC.Distance.TwoRecords.sharp_menu
#print axioms RenewalQEC.Distance.TwoRecords.sharp_point
#print axioms RenewalQEC.Distance.TwoRecords.Supports.mul
#print axioms RenewalQEC.Distance.TwoRecords.Supports.prod
#print axioms RenewalQEC.Distance.TwoRecords.affine_support
#print axioms RenewalQEC.Distance.TwoRecords.site_support
#print axioms RenewalQEC.Distance.TwoRecords.mass_support
#print axioms RenewalQEC.Distance.TwoRecords.base_pos
#print axioms RenewalQEC.Distance.TwoRecords.base_support
#print axioms RenewalQEC.Distance.SuppG.mid_pos
#print axioms RenewalQEC.Distance.SuppG.mid_center
#print axioms RenewalQEC.Distance.SuppG.half_uniform
#print axioms RenewalQEC.Distance.SuppG.minBill_nn
#print axioms RenewalQEC.Distance.SuppG.loss_min
#print axioms RenewalQEC.Distance.SuppG.weighted_min

-- Supplement G. Localized square, physical P2, posterior coupling and sparse cuts
#print axioms RenewalQEC.Distance.Surface.Square.total_charge
#print axioms RenewalQEC.Distance.Surface.Square.raw_ratio
#print axioms RenewalQEC.Distance.Surface.Square.mass_ratio
#print axioms RenewalQEC.Distance.Surface.Square.likelihoods
#print axioms RenewalQEC.Distance.Surface.Square.common_support
#print axioms RenewalQEC.Distance.Surface.Square.square_P2
#print axioms RenewalQEC.Distance.Surface.Square.linked_diff
#print axioms RenewalQEC.Distance.Surface.Square.linked_mono
#print axioms RenewalQEC.Distance.Surface.Square.mix_diff
#print axioms RenewalQEC.Distance.Surface.Square.mix_linked
#print axioms RenewalQEC.Distance.Surface.Square.mix_live
#print axioms RenewalQEC.Distance.Surface.Square.mix_twice
#print axioms RenewalQEC.Distance.Surface.Square.coupled_diff
#print axioms RenewalQEC.Distance.Surface.Square.connected
#print axioms RenewalQEC.Distance.Surface.Square.pay
#print axioms RenewalQEC.Distance.Surface.Square.posterior_left
#print axioms RenewalQEC.Distance.Surface.Square.posterior_right
#print axioms RenewalQEC.Distance.Surface.Square.total_pay
#print axioms RenewalQEC.Distance.Surface.Square.full_left
#print axioms RenewalQEC.Distance.Surface.Square.full_right
#print axioms RenewalQEC.Distance.Surface.Square.seven
#print axioms RenewalQEC.Distance.Surface.Square.included
#print axioms RenewalQEC.Distance.Surface.Square.option_count
#print axioms RenewalQEC.Distance.Surface.Square.choice_count
#print axioms RenewalQEC.Distance.Surface.Square.covered
#print axioms RenewalQEC.Distance.Surface.Square.thin
#print axioms RenewalQEC.Distance.Surface.Square.end_cuts
#print axioms RenewalQEC.Distance.Surface.Square.depth_bounds
#print axioms RenewalQEC.Distance.Surface.Square.square_cuts
#print axioms RenewalQEC.Distance.Surface.Square.size_cap
#print axioms RenewalQEC.Distance.Surface.Square.log_count
#print axioms RenewalQEC.Distance.Surface.Square.count_limit
#print axioms RenewalQEC.Distance.Surface.Square.marginal_product
#print axioms RenewalQEC.Distance.Surface.Square.flag_atom
#print axioms RenewalQEC.Distance.Surface.Square.flag_law
#print axioms RenewalQEC.Distance.Surface.Square.half_parity
#print axioms RenewalQEC.Distance.Surface.Square.odd_delta
#print axioms RenewalQEC.Distance.Surface.Square.sparse_delta
#print axioms RenewalQEC.Distance.Surface.Square.mix_product
#print axioms RenewalQEC.Distance.Surface.Square.kernel_symmetry
#print axioms RenewalQEC.Distance.Surface.Square.kernel_nonneg
#print axioms RenewalQEC.Distance.Surface.Square.kernel_one
#print axioms RenewalQEC.Distance.Surface.Square.kernel_supported
#print axioms RenewalQEC.Distance.Surface.Square.same_seed
#print axioms RenewalQEC.Distance.Surface.Square.same_input
#print axioms RenewalQEC.Distance.Surface.Square.same_noise
#print axioms RenewalQEC.Distance.Surface.Square.same_gate
#print axioms RenewalQEC.Distance.Surface.Square.same_observation
#print axioms RenewalQEC.Distance.Surface.Square.mix_outcome
#print axioms RenewalQEC.Distance.Surface.Square.piece_unit
#print axioms RenewalQEC.Distance.Surface.Square.check_unit
#print axioms RenewalQEC.Distance.Surface.Square.pieces
#print axioms RenewalQEC.Distance.Surface.Square.row_unit
#print axioms RenewalQEC.Distance.Surface.Square.observed_exact
#print axioms RenewalQEC.Distance.Surface.Square.label_exact
#print axioms RenewalQEC.Distance.Surface.Square.odd_rows
#print axioms RenewalQEC.Distance.Surface.Square.coupled_odd
#print axioms RenewalQEC.Distance.Surface.Square.valid_center
#print axioms RenewalQEC.Distance.Surface.Square.valid_bulk
#print axioms RenewalQEC.Distance.Surface.Square.source_nonneg
#print axioms RenewalQEC.Distance.Surface.Square.measured_nonneg
#print axioms RenewalQEC.Distance.Surface.Square.terminal_pos
#print axioms RenewalQEC.Distance.Surface.Square.measured_support
#print axioms RenewalQEC.Distance.Surface.Square.ratio_nonneg
#print axioms RenewalQEC.Distance.Surface.Square.site_ratio
#print axioms RenewalQEC.Distance.Surface.Square.bucket_iff
#print axioms RenewalQEC.Distance.Surface.Square.change_twice
#print axioms RenewalQEC.Distance.Surface.Square.switched
#print axioms RenewalQEC.Distance.Surface.Square.piece_switch
#print axioms RenewalQEC.Distance.Surface.Square.check_switch
#print axioms RenewalQEC.Distance.Surface.Square.top_switch
#print axioms RenewalQEC.Distance.Surface.Square.changed_outcome
#print axioms RenewalQEC.Distance.Surface.Square.local_nonneg
#print axioms RenewalQEC.Distance.Surface.Square.flips_nonneg
#print axioms RenewalQEC.Distance.Surface.Square.raw_nonneg
#print axioms RenewalQEC.Distance.Surface.Square.raw_one
#print axioms RenewalQEC.Distance.Surface.Square.mass_nonneg
#print axioms RenewalQEC.Distance.Surface.Square.mass_one
#print axioms RenewalQEC.Distance.Surface.Square.opposite_twice
#print axioms RenewalQEC.Distance.Surface.Square.opposite_one
#print axioms RenewalQEC.Distance.Surface.Square.bulk_pos
#print axioms RenewalQEC.Distance.Surface.Square.diff_flag
#print axioms RenewalQEC.Distance.Surface.Square.square_P6

-- Supplement G. Physical disagreement tail under P1 and the exposed block bound P7
#print axioms RenewalQEC.Distance.Surface.Square.roots_count
#print axioms RenewalQEC.Distance.Surface.Square.roots_cover
#print axioms RenewalQEC.Distance.Surface.Square.menu_count
#print axioms RenewalQEC.Distance.Surface.Square.assemble_inj
#print axioms RenewalQEC.Distance.Surface.Square.assembled
#print axioms RenewalQEC.Distance.Surface.Square.plus_right
#print axioms RenewalQEC.Distance.Surface.Square.shift_twice
#print axioms RenewalQEC.Distance.Surface.Square.reported
#print axioms RenewalQEC.Distance.Surface.Square.shifted_mass
#print axioms RenewalQEC.Distance.Surface.Square.event_bound
#print axioms RenewalQEC.Distance.Surface.Square.frame_mem
#print axioms RenewalQEC.Distance.Surface.Square.frame_size
#print axioms RenewalQEC.Distance.Surface.Square.box_mem
#print axioms RenewalQEC.Distance.Surface.Square.box_count
#print axioms RenewalQEC.Distance.Surface.Square.zone_mem
#print axioms RenewalQEC.Distance.Surface.Square.zone_count
#print axioms RenewalQEC.Distance.Surface.Square.linked_outside
#print axioms RenewalQEC.Distance.Surface.Square.far_rank
#print axioms RenewalQEC.Distance.Surface.Square.root_mem
#print axioms RenewalQEC.Distance.Surface.Square.frame_closed
#print axioms RenewalQEC.Distance.Surface.Square.tour_frame
#print axioms RenewalQEC.Distance.Surface.Square.close_self
#print axioms RenewalQEC.Distance.Surface.Square.close_symm
#print axioms RenewalQEC.Distance.Surface.Square.close_add
#print axioms RenewalQEC.Distance.Surface.Square.near_gate
#print axioms RenewalQEC.Distance.Surface.Square.two_checks
#print axioms RenewalQEC.Distance.Surface.Square.four_sites
#print axioms RenewalQEC.Distance.Surface.Square.next_check
#print axioms RenewalQEC.Distance.Surface.Square.next_site
#print axioms RenewalQEC.Distance.Surface.Square.volume
#print axioms RenewalQEC.Distance.Surface.Square.expand_roots
#print axioms RenewalQEC.Distance.Surface.Square.packing
#print axioms RenewalQEC.Distance.Surface.Square.first_bill
#print axioms RenewalQEC.Distance.Surface.Square.second_bill
#print axioms RenewalQEC.Distance.Surface.Square.weight_kernel
#print axioms RenewalQEC.Distance.Surface.Square.block_compare
#print axioms RenewalQEC.Distance.Surface.Square.witness_valid
#print axioms RenewalQEC.Distance.Surface.Square.witness_cover
#print axioms RenewalQEC.Distance.Surface.Square.witness_count
#print axioms RenewalQEC.Distance.Surface.Square.dyadic_tours
#print axioms RenewalQEC.Distance.Surface.Square.dyadic_count
#print axioms RenewalQEC.Distance.Surface.Square.physical_cuts
#print axioms RenewalQEC.Distance.Surface.Square.physical_union
#print axioms RenewalQEC.Distance.Surface.Square.realized
#print axioms RenewalQEC.Distance.Surface.Square.physical_P7
#print axioms RenewalQEC.Distance.Surface.Square.pick_length
#print axioms RenewalQEC.Distance.Surface.Square.absorb
#print axioms RenewalQEC.Distance.Surface.Square.exponential
#print axioms RenewalQEC.Distance.Surface.Square.tail_raw
#print axioms RenewalQEC.Distance.Surface.Square.physical_tail
#print axioms RenewalQEC.Distance.Surface.common_nonneg
#print axioms RenewalQEC.Distance.Surface.null_weight
#print axioms RenewalQEC.Distance.Surface.common_holder
#print axioms RenewalQEC.Distance.Surface.coupled_holder
#print axioms RenewalQEC.Distance.Surface.Square.routed
#print axioms RenewalQEC.Distance.Surface.Square.from_source
#print axioms RenewalQEC.Distance.Surface.Square.rank_route
#print axioms RenewalQEC.Distance.Surface.Square.rank_le
#print axioms RenewalQEC.Distance.Surface.Square.positive_bulk
#print axioms RenewalQEC.Distance.Surface.Square.predecessor
#print axioms RenewalQEC.Distance.Surface.Square.H_pos
#print axioms RenewalQEC.Distance.Surface.Square.tilt_nn
#print axioms RenewalQEC.Distance.Surface.Square.tilt_one
#print axioms RenewalQEC.Distance.Surface.Square.disagreements_cap
#print axioms RenewalQEC.Distance.Surface.Square.physical_mean
#print axioms RenewalQEC.Distance.Surface.Square.tour_step
#print axioms RenewalQEC.Distance.Surface.Square.tour_start
#print axioms RenewalQEC.Distance.Surface.Square.tour_pad
#print axioms RenewalQEC.Distance.Surface.Square.detour
#print axioms RenewalQEC.Distance.Surface.Square.tour_count
#print axioms RenewalQEC.Distance.Surface.Square.trail_step
#print axioms RenewalQEC.Distance.Surface.Square.trail_count
#print axioms RenewalQEC.Distance.Surface.Square.extract
#print axioms RenewalQEC.Distance.Surface.Square.witness

-- Supplement G. Odd connectors, support and uniform readout continuity of the physical log moments
#print axioms RenewalQEC.Distance.Surface.Square.stripe_exact
#print axioms RenewalQEC.Distance.Surface.Square.stripe_total
#print axioms RenewalQEC.Distance.Surface.Square.left_end
#print axioms RenewalQEC.Distance.Surface.Square.stripe_pair
#print axioms RenewalQEC.Distance.Surface.Square.all_pairs
#print axioms RenewalQEC.Distance.Surface.Square.sign_inj
#print axioms RenewalQEC.Distance.Surface.Square.independent
#print axioms RenewalQEC.Distance.Surface.Square.connector
#print axioms RenewalQEC.Distance.Surface.Square.join_odd
#print axioms RenewalQEC.Distance.Surface.Square.flipData_twice
#print axioms RenewalQEC.Distance.Surface.Square.flipNoise_twice
#print axioms RenewalQEC.Distance.Surface.Square.flip_observed
#print axioms RenewalQEC.Distance.Surface.Square.record_swap
#print axioms RenewalQEC.Distance.Surface.Square.raw_slope
#print axioms RenewalQEC.Distance.Surface.Square.mass_slope
#print axioms RenewalQEC.Distance.Surface.Square.uniform_q
#print axioms RenewalQEC.Distance.Surface.Square.limit_q
#print axioms RenewalQEC.Distance.Surface.Square.affected
#print axioms RenewalQEC.Distance.Surface.Square.four_bits
#print axioms RenewalQEC.Distance.Surface.Square.swap_ratio
#print axioms RenewalQEC.Distance.Surface.Square.mean_eq
#print axioms RenewalQEC.Distance.Surface.Square.physical_slope
#print axioms RenewalQEC.Distance.Surface.Square.row_surjective
#print axioms RenewalQEC.Distance.Surface.Square.prescribed
#print axioms RenewalQEC.Distance.Surface.Square.attainable
#print axioms RenewalQEC.Distance.Surface.Square.uniform_mean
#print axioms RenewalQEC.Distance.Surface.Square.differentiable_q

-- Supplement G. Physical exposed profiles, uniform upper bound and reduction to block repetition
#print axioms RenewalQEC.Distance.Surface.Square.report_one
#print axioms RenewalQEC.Distance.Surface.Square.report_nn
#print axioms RenewalQEC.Distance.Surface.Square.block_cap
#print axioms RenewalQEC.Distance.Surface.Square.block_pos
#print axioms RenewalQEC.Distance.Surface.Square.Block.size
#print axioms RenewalQEC.Distance.Surface.Square.Block.sign
#print axioms RenewalQEC.Distance.Surface.Square.Block.cont
#print axioms RenewalQEC.Distance.Surface.Square.Block.convex
#print axioms RenewalQEC.Distance.Surface.Square.block_exists
#print axioms RenewalQEC.Distance.Surface.Square.block_lub
#print axioms RenewalQEC.Distance.Surface.shared_positive
#print axioms RenewalQEC.Distance.Surface.shared_cont
#print axioms RenewalQEC.Distance.Surface.blend
#print axioms RenewalQEC.Distance.Surface.shared_convex
#print axioms RenewalQEC.Distance.Surface.shared_cap
#print axioms RenewalQEC.Distance.Surface.shared_log_cont
#print axioms RenewalQEC.Distance.Surface.Square.overhead_zero
#print axioms RenewalQEC.Distance.Surface.Square.ceiling_box
#print axioms RenewalQEC.Distance.Surface.Square.finite_upper
#print axioms RenewalQEC.Distance.Surface.Square.limit_of_repetition

-- Supplement G. Paired block products and horizontal inclusion of clipped checks
#print axioms RenewalQEC.Distance.Surface.Square.Block.matching
#print axioms RenewalQEC.Distance.Surface.Square.Block.nn
#print axioms RenewalQEC.Distance.Surface.Square.Block.paired
#print axioms RenewalQEC.Distance.Surface.Square.menu_product
#print axioms RenewalQEC.Distance.Surface.Square.menu_left
#print axioms RenewalQEC.Distance.Surface.Square.menu_right
#print axioms RenewalQEC.Distance.Surface.Square.place_inj
#print axioms RenewalQEC.Distance.Surface.Square.place_center
#print axioms RenewalQEC.Distance.Surface.Square.place_law
#print axioms RenewalQEC.Distance.Surface.Square.placeGroup_inj
#print axioms RenewalQEC.Distance.Surface.Square.place_group
#print axioms RenewalQEC.Distance.Surface.Square.place_iff
#print axioms RenewalQEC.Distance.Surface.Square.pad_inside
#print axioms RenewalQEC.Distance.Surface.Square.pad_outside
#print axioms RenewalQEC.Distance.Surface.Square.padded_stripe
#print axioms RenewalQEC.Distance.Surface.Square.outside_stripe
#print axioms RenewalQEC.Distance.Surface.Match.product_nn
#print axioms RenewalQEC.Distance.Surface.Match.product_total
#print axioms RenewalQEC.Distance.Surface.Match.product_overlap
#print axioms RenewalQEC.Distance.Surface.Match.product_dom
#print axioms RenewalQEC.Distance.Surface.Match.cond_nn
#print axioms RenewalQEC.Distance.Surface.Match.cond_total
#print axioms RenewalQEC.Distance.Surface.Match.positive_iff
#print axioms RenewalQEC.Distance.Surface.Match.active
#print axioms RenewalQEC.Distance.Surface.Match.pair_nonneg
#print axioms RenewalQEC.Distance.Surface.Match.bills
#print axioms RenewalQEC.Distance.Surface.Match.pair_support
#print axioms RenewalQEC.Distance.Surface.Match.cond_bound
#print axioms RenewalQEC.Distance.Surface.Match.left_dom
#print axioms RenewalQEC.Distance.Surface.Match.right_dom
#print axioms RenewalQEC.Distance.Surface.Match.scale_weight
#print axioms RenewalQEC.Distance.Surface.Match.lift_overlap
#print axioms RenewalQEC.Distance.Surface.Square.crossRow_eq
#print axioms RenewalQEC.Distance.Surface.Square.pad_xor
#print axioms RenewalQEC.Distance.Surface.Square.crossRow_place
#print axioms RenewalQEC.Distance.Surface.Square.crossRow_outside
#print axioms RenewalQEC.Distance.Surface.Square.pad_total
#print axioms RenewalQEC.Distance.Surface.Square.top_flip

-- Supplement G. Independent coordinate sampling and the two physical placement inequalities
#print axioms RenewalQEC.Distance.Surface.Match.Wire.dom
#print axioms RenewalQEC.Distance.Surface.Square.Placement.caps
#print axioms RenewalQEC.Distance.Surface.Square.Placement.lower
#print axioms RenewalQEC.Distance.Surface.Square.Placement.risk
#print axioms RenewalQEC.Distance.Surface.Match.sample_product
#print axioms RenewalQEC.Distance.Surface.Match.sample_dom
#print axioms RenewalQEC.Distance.Surface.Square.repetition_bound
#print axioms RenewalQEC.Distance.Surface.Square.Repeatable.lower
#print axioms RenewalQEC.Distance.Surface.Square.limit_of_placements
#print axioms RenewalQEC.Distance.Surface.Square.dataWeight_one
#print axioms RenewalQEC.Distance.Surface.Square.dataWeight_nn
#print axioms RenewalQEC.Distance.Surface.Square.flatten_law
#print axioms RenewalQEC.Distance.Surface.Square.wireKernel_nn
#print axioms RenewalQEC.Distance.Surface.Square.wireKernel_total
#print axioms RenewalQEC.Distance.Surface.Square.Wiring.cap
#print axioms RenewalQEC.Distance.Surface.Square.Wiring.dom

-- Supplement G. Reflection, joined half shifts and a common uniform cap cost
#print axioms RenewalQEC.Distance.Surface.Square.blank_odd
#print axioms RenewalQEC.Distance.Surface.Square.cap_solution
#print axioms RenewalQEC.Distance.Surface.Square.cap_sign
#print axioms RenewalQEC.Distance.Surface.Square.cap_carries
#print axioms RenewalQEC.Distance.Surface.Square.affordable
#print axioms RenewalQEC.Distance.Surface.Square.affordable_both
#print axioms RenewalQEC.Distance.Surface.Square.copiesGate.correct
#print axioms RenewalQEC.Distance.Surface.Square.copiesGate.inner
#print axioms RenewalQEC.Distance.Surface.Square.joinRead.correct
#print axioms RenewalQEC.Distance.Surface.Square.half_exact
#print axioms RenewalQEC.Distance.Surface.Square.flux_of_shift
#print axioms RenewalQEC.Distance.Surface.Square.read_parity
#print axioms RenewalQEC.Distance.Surface.Square.same_reading
#print axioms RenewalQEC.Distance.Surface.Square.paired_flux
#print axioms RenewalQEC.Distance.Surface.Square.copies.padded
#print axioms RenewalQEC.Distance.Surface.Square.copies.signs
#print axioms RenewalQEC.Distance.Surface.Square.copies.carry
#print axioms RenewalQEC.Distance.Surface.Square.adjacent_join
#print axioms RenewalQEC.Distance.Surface.Square.carries.oddRow

-- Supplement G. From vertical layout rules to the compatible physical placement
#print axioms RenewalQEC.Distance.Surface.Square.located
#print axioms RenewalQEC.Distance.Surface.Square.missing
#print axioms RenewalQEC.Distance.Surface.Square.locate_spec
#print axioms RenewalQEC.Distance.Surface.Square.Plan.origin_inj
#print axioms RenewalQEC.Distance.Surface.Square.Plan.read_inj
#print axioms RenewalQEC.Distance.Surface.Square.Plan.cost
#print axioms RenewalQEC.Distance.Surface.Square.Plan.exterior
#print axioms RenewalQEC.Distance.Surface.Square.Plan.interior
#print axioms RenewalQEC.Distance.Surface.Square.Plan.copied
#print axioms RenewalQEC.Distance.Surface.Square.Plan.capped
#print axioms RenewalQEC.Distance.Surface.Square.Plan.noise_outside
#print axioms RenewalQEC.Distance.Surface.Square.Plan.noise_inside
#print axioms RenewalQEC.Distance.Surface.Square.Plan.read_copied
#print axioms RenewalQEC.Distance.Surface.Square.Plan.free
#print axioms RenewalQEC.Distance.Surface.Square.Plan.forced
#print axioms RenewalQEC.Distance.Surface.Square.seam.emit
#print axioms RenewalQEC.Distance.Surface.Square.transition.emit
#print axioms RenewalQEC.Distance.Surface.Square.follows.agrees
#print axioms RenewalQEC.Distance.Surface.Square.plan_placement
#print axioms RenewalQEC.Distance.Surface.Square.endpoint.oddVector
#print axioms RenewalQEC.Distance.Surface.Square.endpoint.emit
#print axioms RenewalQEC.Distance.Surface.Square.internal.emit
#print axioms RenewalQEC.Distance.Surface.Square.Plan.valid

-- Supplement G. Fixed-block repetition and the physical normalized moment limit
#print axioms RenewalQEC.Distance.Surface.Square.rail_exists
#print axioms RenewalQEC.Distance.Surface.Square.repeatable
#print axioms RenewalQEC.Distance.Surface.Square.physical_P5
#print axioms RenewalQEC.Distance.Surface.Square.physical_P4
#print axioms RenewalQEC.Distance.Surface.Square.physical_q
#print axioms RenewalQEC.Distance.Surface.Square.Rail.band
#print axioms RenewalQEC.Distance.Surface.Square.Rail.index_inj
#print axioms RenewalQEC.Distance.Surface.Square.Rail.cover
#print axioms RenewalQEC.Distance.Surface.Square.Rail.selects
#print axioms RenewalQEC.Distance.Surface.Square.Rail.reads
#print axioms RenewalQEC.Distance.Surface.Square.Rail.slots_unique
#print axioms RenewalQEC.Distance.Surface.Square.Rail.gates_unique
#print axioms RenewalQEC.Distance.Surface.Square.Rail.clear
#print axioms RenewalQEC.Distance.Surface.Square.Rail.nonempty
#print axioms RenewalQEC.Distance.Surface.Square.Rail.skip_row
#print axioms RenewalQEC.Distance.Surface.Square.Rail.skip_gate
#print axioms RenewalQEC.Distance.Surface.Square.Rail.forward
#print axioms RenewalQEC.Distance.Surface.Square.Rail.backward
#print axioms RenewalQEC.Distance.Surface.Square.Rail.first_endpoint
#print axioms RenewalQEC.Distance.Surface.Square.Rail.middle
#print axioms RenewalQEC.Distance.Surface.Square.Rail.turn
#print axioms RenewalQEC.Distance.Surface.Square.Rail.final_turn
#print axioms RenewalQEC.Distance.Surface.Square.Rail.free_edge
#print axioms RenewalQEC.Distance.Surface.Square.Rail.legal
#print axioms RenewalQEC.Distance.Surface.Square.Rail.pins
#print axioms RenewalQEC.Distance.Surface.Square.Rail.marked

-- Supplement G. Uniform convergence, regularity in the tilt and the physical Z exponent
#print axioms RenewalQEC.Distance.Surface.Square.tilt_log_range
#print axioms RenewalQEC.Distance.Surface.Square.tilt_term
#print axioms RenewalQEC.Distance.Surface.Square.tilt_comparison
#print axioms RenewalQEC.Distance.Surface.Square.tilt_lip
#print axioms RenewalQEC.Distance.Surface.Square.ceiling_lip
#print axioms RenewalQEC.Distance.Surface.Square.ceiling_cont
#print axioms RenewalQEC.Distance.Surface.Square.ceiling_convex
#print axioms RenewalQEC.Distance.Surface.Square.tilt_uniform
#print axioms RenewalQEC.Distance.Surface.Square.physical_uniform
#print axioms RenewalQEC.Distance.Surface.Square.min_limit
#print axioms RenewalQEC.Distance.Surface.Square.weight_uniform
#print axioms RenewalQEC.Distance.Surface.Square.normalized_cont
#print axioms RenewalQEC.Distance.Surface.Square.minimum_exists
#print axioms RenewalQEC.Distance.Surface.Square.logTilt_cont
#print axioms RenewalQEC.Distance.Surface.Square.z_uniform
#print axioms RenewalQEC.Distance.Surface.Square.z_algebra
#print axioms RenewalQEC.Distance.Surface.Square.z_identity
#print axioms RenewalQEC.Distance.Surface.Square.least_eq
#print axioms RenewalQEC.Distance.Surface.Square.Z_at
#print axioms RenewalQEC.Distance.Surface.Square.gamma_at
#print axioms RenewalQEC.Distance.Surface.Square.Z_limit

-- Supplement G. Physical oracle exponent, excess root upper bound and nonpositive regimes
#print axioms RenewalQEC.Distance.Surface.Square.vanishing
#print axioms RenewalQEC.Distance.Surface.Square.risk_nonpositive
#print axioms RenewalQEC.Distance.Surface.Square.Block.reverse_twice
#print axioms RenewalQEC.Distance.Surface.Square.Block.reverse_left
#print axioms RenewalQEC.Distance.Surface.Square.Block.reverse_right
#print axioms RenewalQEC.Distance.Surface.Square.Block.affinity
#print axioms RenewalQEC.Distance.Surface.Square.Block.overlap_floor
#print axioms RenewalQEC.Distance.Surface.Square.from_overlap
#print axioms RenewalQEC.Distance.Surface.Square.oracle_block
#print axioms RenewalQEC.Distance.Surface.Square.oracle_limit
#print axioms RenewalQEC.Distance.Surface.Square.tilt_quotient
#print axioms RenewalQEC.Distance.Surface.Square.cross_upper
#print axioms RenewalQEC.Distance.Surface.Square.physical_sandwich
#print axioms RenewalQEC.Distance.Surface.Square.oracle_ratio_limit
#print axioms RenewalQEC.Distance.Surface.Square.excess_root
#print axioms RenewalQEC.Distance.Surface.Square.optimal_pos
#print axioms RenewalQEC.Distance.Surface.Square.twice_optimal
#print axioms RenewalQEC.Distance.Surface.Square.optimal_upper
#print axioms RenewalQEC.Distance.Surface.Square.optimal_lower
#print axioms RenewalQEC.Distance.Surface.Square.large_placement

-- Supplement G. Two-type selection and finite-distance physical product risk
#print axioms RenewalQEC.Distance.Surface.Square.Block.common
#print axioms RenewalQEC.Distance.Surface.Square.Block.shared_eq
#print axioms RenewalQEC.Distance.Surface.Square.menuObj_cont
#print axioms RenewalQEC.Distance.Surface.Square.Placement.menu_bound
#print axioms RenewalQEC.Distance.Surface.Match.menu_floor
#print axioms RenewalQEC.Distance.Surface.Match.range_floor
#print axioms RenewalQEC.Distance.Surface.Match.law_total
#print axioms RenewalQEC.Distance.Surface.Match.law_nn
#print axioms RenewalQEC.Distance.Surface.Match.log_slope
#print axioms RenewalQEC.Distance.Surface.Match.endpoints
#print axioms RenewalQEC.Distance.Surface.Match.factors
#print axioms RenewalQEC.Distance.Surface.Match.diagonal
#print axioms RenewalQEC.Distance.Surface.Match.off_diagonal
#print axioms RenewalQEC.Distance.Surface.Match.independent_squares
#print axioms RenewalQEC.Distance.Surface.Match.variance_total
#print axioms RenewalQEC.Distance.Surface.Match.popoviciu
#print axioms RenewalQEC.Distance.Surface.Match.objective_slope
#print axioms RenewalQEC.Distance.Surface.Match.product_factors
#print axioms RenewalQEC.Distance.Surface.Square.convex_cost
#print axioms RenewalQEC.Distance.Surface.Square.select_menu
#print axioms RenewalQEC.Distance.Surface.two_cover
#print axioms RenewalQEC.Distance.Surface.two_menu

-- Supplement G. Joining unequal-width reflected runs at arbitrary proportions
#print axioms RenewalQEC.Distance.Surface.Square.same_flux
#print axioms RenewalQEC.Distance.Surface.Square.cap_flux
#print axioms RenewalQEC.Distance.Surface.Square.switch_gate
#print axioms RenewalQEC.Distance.Surface.Square.row_label
#print axioms RenewalQEC.Distance.Surface.Square.widen_twice
#print axioms RenewalQEC.Distance.Surface.Square.widen_total
#print axioms RenewalQEC.Distance.Surface.Square.widen_stripe
#print axioms RenewalQEC.Distance.Surface.Square.bridge
#print axioms RenewalQEC.Distance.Surface.Square.join_runs
#print axioms RenewalQEC.Distance.Surface.Square.place_counts
#print axioms RenewalQEC.Distance.Surface.Square.mixed_placement
#print axioms RenewalQEC.Distance.Surface.Square.portion
#print axioms RenewalQEC.Distance.Surface.Square.portions
#print axioms RenewalQEC.Distance.Surface.Square.pick_rail
#print axioms RenewalQEC.Distance.Surface.Square.Splice.project
#print axioms RenewalQEC.Distance.Surface.Square.Splice.pin_cost
#print axioms RenewalQEC.Distance.Surface.Square.Splice.lock_cost
#print axioms RenewalQEC.Distance.Surface.Square.Splice.cost
#print axioms RenewalQEC.Distance.Surface.Square.Splice.above
#print axioms RenewalQEC.Distance.Surface.Square.Splice.above_read
#print axioms RenewalQEC.Distance.Surface.Square.Splice.below
#print axioms RenewalQEC.Distance.Surface.Square.Splice.below_read
#print axioms RenewalQEC.Distance.Surface.Square.Splice.middle
#print axioms RenewalQEC.Distance.Surface.Square.Splice.connector_row
#print axioms RenewalQEC.Distance.Surface.Square.upper_inj
#print axioms RenewalQEC.Distance.Surface.Square.lower_inj
#print axioms RenewalQEC.Distance.Surface.Square.paired_inj
#print axioms RenewalQEC.Distance.Surface.Square.Plan.outside_origin
#print axioms RenewalQEC.Distance.Surface.Square.Plan.outside_read
#print axioms RenewalQEC.Distance.Surface.Square.placement_of_width
#print axioms RenewalQEC.Distance.Surface.Square.Splice.placement
#print axioms RenewalQEC.Distance.Surface.Square.Splice.same_cap
#print axioms RenewalQEC.Distance.Surface.Square.Splice.paired
#print axioms RenewalQEC.Distance.Surface.Square.Splice.valid
#print axioms RenewalQEC.Distance.Surface.Square.Rail.used_size
#print axioms RenewalQEC.Distance.Surface.Square.Rail.used_band
#print axioms RenewalQEC.Distance.Surface.Square.two_pins

-- Supplement G. Physical weighted P3 and the two-law minimax exponent
#print axioms RenewalQEC.Distance.Surface.Square.radius_bound
#print axioms RenewalQEC.Distance.Surface.Square.range_total
#print axioms RenewalQEC.Distance.Surface.Square.copy_log
#print axioms RenewalQEC.Distance.Surface.Square.round_floor
#print axioms RenewalQEC.Distance.Surface.Square.small_loss
#print axioms RenewalQEC.Distance.Surface.Square.realized_lower
#print axioms RenewalQEC.Distance.Surface.Square.blend_cont
#print axioms RenewalQEC.Distance.Surface.Square.mixed_lower
#print axioms RenewalQEC.Distance.Surface.Square.physical_P3
#print axioms RenewalQEC.Distance.Surface.Square.cross_eq
#print axioms RenewalQEC.Distance.Surface.Square.cross_limit
#print axioms RenewalQEC.Distance.Surface.Square.physical_excess
#print axioms RenewalQEC.Distance.Surface.Square.weighted_pos
#print axioms RenewalQEC.Distance.Surface.Square.weighted_upper
#print axioms RenewalQEC.Distance.Surface.Square.upper_rate

-- Supplement G. Sublinear corrections and the exact positive-regime root
#print axioms RenewalQEC.Distance.Surface.Square.affinity_pos
#print axioms RenewalQEC.Distance.Surface.Square.single_small
#print axioms RenewalQEC.Distance.Surface.Square.cross_small
#print axioms RenewalQEC.Distance.Surface.Square.positive_rate
#print axioms RenewalQEC.Distance.Surface.Square.side_large
#print axioms RenewalQEC.Distance.Surface.Square.sublinear_ratio
#print axioms RenewalQEC.Distance.Surface.Square.growing

-- Supplement G. Physical continuity in recurrence and readout with conditional sign crossings
#print axioms RenewalQEC.Distance.Surface.Square.minimum_lip
#print axioms RenewalQEC.Distance.Surface.Square.affine_lip
#print axioms RenewalQEC.Distance.Surface.Square.gamma_cont_t
#print axioms RenewalQEC.Distance.Surface.Square.gamma_q
#print axioms RenewalQEC.Distance.Surface.Square.gamma_recur
#print axioms RenewalQEC.Distance.Surface.Square.gamma_q_cont
#print axioms RenewalQEC.Distance.Surface.Square.gamma_w_cont
#print axioms RenewalQEC.Distance.Surface.Square.tiny_bulk
#print axioms RenewalQEC.Distance.Surface.Square.example_continuous
#print axioms RenewalQEC.Distance.Surface.Square.physical_crossings
#print axioms RenewalQEC.Distance.Surface.Square.ratios
#print axioms RenewalQEC.Distance.Surface.Square.center_ratio
#print axioms RenewalQEC.Distance.Surface.Square.measured_ratio
#print axioms RenewalQEC.Distance.Surface.Square.recur_mass
#print axioms RenewalQEC.Distance.Surface.Square.two_sided
#print axioms RenewalQEC.Distance.Surface.Square.interior_rate
#print axioms RenewalQEC.Distance.Surface.Square.recur_moment
#print axioms RenewalQEC.Distance.Surface.Square.recur_limit

-- Supplement G. Physical line observation formula, finite-size enclosures and exact moment limit
#print axioms RenewalQEC.Distance.Surface.Line.linear_majorant
#print axioms RenewalQEC.Distance.Surface.Line.bounded_quotient
#print axioms RenewalQEC.Distance.Surface.Line.defect_limit
#print axioms RenewalQEC.Distance.Surface.Line.flip_twice
#print axioms RenewalQEC.Distance.Surface.Line.emission_range
#print axioms RenewalQEC.Distance.Surface.Line.measured_nn
#print axioms RenewalQEC.Distance.Surface.Line.weight_nn
#print axioms RenewalQEC.Distance.Surface.Line.F_pos
#print axioms RenewalQEC.Distance.Surface.Line.link_range
#print axioms RenewalQEC.Distance.Surface.Line.F_cut
#print axioms RenewalQEC.Distance.Surface.Line.H_pos
#print axioms RenewalQEC.Distance.Surface.Line.H_zero
#print axioms RenewalQEC.Distance.Surface.Line.merge_power
#print axioms RenewalQEC.Distance.Surface.Line.flip_append
#print axioms RenewalQEC.Distance.Surface.Line.emit_left
#print axioms RenewalQEC.Distance.Surface.Line.emit_right
#print axioms RenewalQEC.Distance.Surface.Line.piece
#print axioms RenewalQEC.Distance.Surface.Line.log_cut
#print axioms RenewalQEC.Distance.Surface.Line.slope_limit
#print axioms RenewalQEC.Distance.Surface.Line.line_limit
#print axioms RenewalQEC.Distance.Surface.Line.power_mono
#print axioms RenewalQEC.Distance.Surface.Line.word_cut
#print axioms RenewalQEC.Distance.Surface.Line.H_cut
#print axioms RenewalQEC.Distance.Surface.Line.test_joint
#print axioms RenewalQEC.Distance.Surface.Line.joint_limit
#print axioms RenewalQEC.Distance.Surface.Line.H_swap
#print axioms RenewalQEC.Distance.Surface.Line.slope_swap
#print axioms RenewalQEC.Distance.Surface.Line.augment_flip
#print axioms RenewalQEC.Distance.Surface.Line.F_augment
#print axioms RenewalQEC.Distance.Surface.Line.joint_pos
#print axioms RenewalQEC.Distance.Surface.Line.erase_mask
#print axioms RenewalQEC.Distance.Surface.Line.H_joint

-- Supplement G. Noisy line uniform convergence, half-tilt optimality and weighted overlap exponent
#print axioms RenewalQEC.Distance.Surface.Line.bill_lower
#print axioms RenewalQEC.Distance.Surface.Line.line_overlap
#print axioms RenewalQEC.Distance.Surface.Line.test_power
#print axioms RenewalQEC.Distance.Surface.Line.line_uniform
#print axioms RenewalQEC.Distance.Surface.Line.slope_cont
#print axioms RenewalQEC.Distance.Surface.Line.rate_at
#print axioms RenewalQEC.Distance.Surface.Line.slope_convex
#print axioms RenewalQEC.Distance.Surface.Line.half_min
#print axioms RenewalQEC.Distance.Surface.Line.repeat_test
#print axioms RenewalQEC.Distance.Surface.Line.shared_H
#print axioms RenewalQEC.Distance.Surface.Line.H_cont
#print axioms RenewalQEC.Distance.Surface.Line.test_pos
#print axioms RenewalQEC.Distance.Surface.Line.test_upper
#print axioms RenewalQEC.Distance.Surface.Line.cut_sum
#print axioms RenewalQEC.Distance.Surface.Line.test_cut
#print axioms RenewalQEC.Distance.Surface.Line.copies_lower
#print axioms RenewalQEC.Distance.Surface.Line.bill_floor
#print axioms RenewalQEC.Distance.Surface.Line.bill_limit
#print axioms RenewalQEC.Distance.Surface.Line.bill_upper

-- Supplement G. Noisy logical decision, normalization, continuity and both strict regimes
#print axioms RenewalQEC.Distance.Surface.Line.F_continuous
#print axioms RenewalQEC.Distance.Surface.Line.atSize_continuous
#print axioms RenewalQEC.Distance.Surface.Line.family_uniform
#print axioms RenewalQEC.Distance.Surface.Line.family_continuous
#print axioms RenewalQEC.Distance.Surface.Line.B_continuous
#print axioms RenewalQEC.Distance.Surface.Line.example_continuous
#print axioms RenewalQEC.Distance.Surface.Line.example_crossing
#print axioms RenewalQEC.Distance.Surface.Line.lifts_flip
#print axioms RenewalQEC.Distance.Surface.Line.test_table
#print axioms RenewalQEC.Distance.Surface.Line.twice
#print axioms RenewalQEC.Distance.Surface.Line.oracle_pos
#print axioms RenewalQEC.Distance.Surface.Line.U_eq
#print axioms RenewalQEC.Distance.Surface.Line.growth
#print axioms RenewalQEC.Distance.Surface.Line.d_pos
#print axioms RenewalQEC.Distance.Surface.Line.d_large
#print axioms RenewalQEC.Distance.Surface.Line.self_rate
#print axioms RenewalQEC.Distance.Surface.Line.oracle_limit
#print axioms RenewalQEC.Distance.Surface.Line.U_limit
#print axioms RenewalQEC.Distance.Surface.Line.relative_limit
#print axioms RenewalQEC.Distance.Surface.Line.ratio_eq
#print axioms RenewalQEC.Distance.Surface.Line.base_at
#print axioms RenewalQEC.Distance.Surface.Line.oracle_root
#print axioms RenewalQEC.Distance.Surface.Line.risk_nn
#print axioms RenewalQEC.Distance.Surface.Line.line_result
#print axioms RenewalQEC.Distance.Surface.Line.decay
#print axioms RenewalQEC.Distance.Surface.Line.source_rows
#print axioms RenewalQEC.Distance.Surface.Line.read_rows
#print axioms RenewalQEC.Distance.Surface.Line.missing_mask
#print axioms RenewalQEC.Distance.Surface.Line.edge_one
#print axioms RenewalQEC.Distance.Surface.Line.joint_one
#print axioms RenewalQEC.Distance.Surface.Line.shift_test
#print axioms RenewalQEC.Distance.Surface.Line.changing_test

-- Supplement G. Square to line comparison and the actual P9 convolution
#print axioms RenewalQEC.Distance.Surface.Square.Column.E_nn
#print axioms RenewalQEC.Distance.Surface.Square.Column.reduced_law
#print axioms RenewalQEC.Distance.Surface.Square.Column.reduced_left
#print axioms RenewalQEC.Distance.Surface.Square.Column.reversed_law
#print axioms RenewalQEC.Distance.Surface.Square.Column.reduced_right
#print axioms RenewalQEC.Distance.Surface.Square.Column.split_raw
#print axioms RenewalQEC.Distance.Surface.Square.Column.split_law
#print axioms RenewalQEC.Distance.Surface.Square.Column.ambient_nn
#print axioms RenewalQEC.Distance.Surface.Square.Column.ambient_one
#print axioms RenewalQEC.Distance.Surface.Square.Column.K_one
#print axioms RenewalQEC.Distance.Surface.Square.Column.K_nn
#print axioms RenewalQEC.Distance.Surface.Square.Column.K_mass
#print axioms RenewalQEC.Distance.Surface.Square.Column.K_reversed
#print axioms RenewalQEC.Distance.Surface.Square.Column.reference
#print axioms RenewalQEC.Distance.Surface.Square.Column.lower_H
#print axioms RenewalQEC.Distance.Surface.Square.Column.lower_limit
#print axioms RenewalQEC.Distance.Surface.Square.Column.column_marginal
#print axioms RenewalQEC.Distance.Surface.Square.Column.contact_noise
#print axioms RenewalQEC.Distance.Surface.Square.Column.mid_site
#print axioms RenewalQEC.Distance.Surface.Square.Column.other_site
#print axioms RenewalQEC.Distance.Surface.Square.Column.last_sample
#print axioms RenewalQEC.Distance.Surface.Square.Column.piece_sample
#print axioms RenewalQEC.Distance.Surface.Square.Column.ignore_hidden
#print axioms RenewalQEC.Distance.Surface.Square.Column.inflate_law
#print axioms RenewalQEC.Distance.Surface.Square.Column.observe_law
#print axioms RenewalQEC.Distance.Surface.Square.Column.observe_opposite
#print axioms RenewalQEC.Distance.Surface.Square.Column.shifted_twice
#print axioms RenewalQEC.Distance.Surface.Square.Column.shifted_opposite
#print axioms RenewalQEC.Distance.Surface.Square.Column.split_measured
#print axioms RenewalQEC.Distance.Surface.Square.Column.split_joint
#print axioms RenewalQEC.Distance.Surface.Square.Column.view_opposite
#print axioms RenewalQEC.Distance.Surface.Square.Column.outside_nn
#print axioms RenewalQEC.Distance.Surface.Square.Column.outside_one
#print axioms RenewalQEC.Distance.Surface.Square.Column.view_law
#print axioms RenewalQEC.Distance.Surface.Square.Column.forget
#print axioms RenewalQEC.Distance.Surface.Square.Column.physical_P9
#print axioms RenewalQEC.Distance.Surface.Square.Column.unshifted
#print axioms RenewalQEC.Distance.Surface.Square.Column.rest_fixed
#print axioms RenewalQEC.Distance.Surface.Square.Column.same_prior
#print axioms RenewalQEC.Distance.Surface.Square.Column.contact_exact
#print axioms RenewalQEC.Distance.Surface.Square.Column.extract_shift
#print axioms RenewalQEC.Distance.Surface.Square.Column.projected
#print axioms RenewalQEC.Distance.Surface.Square.Column.rows_exact
#print axioms RenewalQEC.Distance.Surface.Square.Column.extract_row
#print axioms RenewalQEC.Distance.Surface.Square.Column.core_center
#print axioms RenewalQEC.Distance.Surface.Square.Column.core_else
#print axioms RenewalQEC.Distance.Surface.Square.Column.row_shift
#print axioms RenewalQEC.Distance.Surface.Square.Column.shift_rows
#print axioms RenewalQEC.Distance.Surface.Square.Column.fill_in
#print axioms RenewalQEC.Distance.Surface.Square.Column.fill_out
#print axioms RenewalQEC.Distance.Surface.Square.Column.separate
#print axioms RenewalQEC.Distance.Surface.Square.Column.mid_inj
#print axioms RenewalQEC.Distance.Surface.Square.Column.touch_inj
#print axioms RenewalQEC.Distance.Surface.Square.Column.off_mid

-- Supplement G. Physical P10 via sharp bridge bounds and arbitrary overlapping row intervals
#print axioms RenewalQEC.Distance.Surface.Line.hit_add
#print axioms RenewalQEC.Distance.Surface.Line.cuts_add
#print axioms RenewalQEC.Distance.Surface.Line.constant_piece
#print axioms RenewalQEC.Distance.Surface.Line.cost_whole
#print axioms RenewalQEC.Distance.Surface.Line.sum_segment
#print axioms RenewalQEC.Distance.Surface.Line.cost_cut
#print axioms RenewalQEC.Distance.Surface.Line.cost_glue
#print axioms RenewalQEC.Distance.Surface.Line.zero_lower
#print axioms RenewalQEC.Distance.Surface.Line.dark_nn
#print axioms RenewalQEC.Distance.Surface.Line.dark_one
#print axioms RenewalQEC.Distance.Surface.Line.stay_bounds
#print axioms RenewalQEC.Distance.Surface.Line.stay_floor
#print axioms RenewalQEC.Distance.Surface.Line.cost_floor
#print axioms RenewalQEC.Distance.Surface.Line.slice_add
#print axioms RenewalQEC.Distance.Surface.Line.cost_nn
#print axioms RenewalQEC.Distance.Surface.Line.cost_one
#print axioms RenewalQEC.Distance.Surface.Line.clean_cost
#print axioms RenewalQEC.Distance.Surface.Line.bridge_range
#print axioms RenewalQEC.Distance.Surface.Line.cost_merge
#print axioms RenewalQEC.Distance.Surface.Line.bern_nn
#print axioms RenewalQEC.Distance.Surface.Line.bit_lower
#print axioms RenewalQEC.Distance.Surface.Line.edge_lower
#print axioms RenewalQEC.Distance.Surface.Line.hit_bound
#print axioms RenewalQEC.Distance.Surface.Line.endpoints
#print axioms RenewalQEC.Distance.Surface.Line.changes_bound
#print axioms RenewalQEC.Distance.Surface.Line.cuts_bound
#print axioms RenewalQEC.Distance.Surface.Line.interval_P10
#print axioms RenewalQEC.Distance.Surface.Line.pieces_nn
#print axioms RenewalQEC.Distance.Surface.Line.pieces_total
#print axioms RenewalQEC.Distance.Surface.Line.dummy_weight
#print axioms RenewalQEC.Distance.Surface.Line.link_exact
#print axioms RenewalQEC.Distance.Surface.Line.disintegrate
#print axioms RenewalQEC.Distance.Surface.Line.ends_nn
#print axioms RenewalQEC.Distance.Surface.Line.join_lower
#print axioms RenewalQEC.Distance.Surface.Line.join_total
#print axioms RenewalQEC.Distance.Surface.Line.join_upper
#print axioms RenewalQEC.Distance.Surface.Line.root_factor
#print axioms RenewalQEC.Distance.Surface.Line.cs_root
#print axioms RenewalQEC.Distance.Surface.Line.mix_root
#print axioms RenewalQEC.Distance.Surface.Line.mix_lower
#print axioms RenewalQEC.Distance.Surface.Line.cost_partition
#print axioms RenewalQEC.Distance.Surface.Line.extend_exact
#print axioms RenewalQEC.Distance.Surface.Line.real_P10
#print axioms RenewalQEC.Distance.Surface.Line.column_P10
#print axioms RenewalQEC.Distance.Surface.Line.cost_zero
#print axioms RenewalQEC.Distance.Surface.Line.augment_sub
#print axioms RenewalQEC.Distance.Surface.Line.cost_augment
#print axioms RenewalQEC.Distance.Surface.Line.cost_le_one
#print axioms RenewalQEC.Distance.Surface.Line.append_sub
#print axioms RenewalQEC.Distance.Surface.Line.flip_segment

-- Supplement G. Transfer and signs with explicit remaining inequalities
#print axioms RenewalQEC.Distance.Surface.Square.Column.half_comparison
#print axioms RenewalQEC.Distance.Surface.Square.Column.transfer
#print axioms RenewalQEC.Distance.Surface.Square.Column.trial_upper
#print axioms RenewalQEC.Distance.Surface.Square.Column.trial_lower
#print axioms RenewalQEC.Distance.Surface.Square.Column.transition

-- Supplement G. Exterior edge charges and the full contact product under independent site assignments
#print axioms RenewalQEC.Distance.Surface.Square.Column.affinity_unit
#print axioms RenewalQEC.Distance.Surface.Square.Column.remnant_total
#print axioms RenewalQEC.Distance.Surface.Square.Column.remnant_nn
#print axioms RenewalQEC.Distance.Surface.Square.Column.atom_le
#print axioms RenewalQEC.Distance.Surface.Square.Column.other_atom
#print axioms RenewalQEC.Distance.Surface.Square.Column.shift_charge
#print axioms RenewalQEC.Distance.Surface.Square.Column.pair_prob
#print axioms RenewalQEC.Distance.Surface.Square.Column.pair_bad
#print axioms RenewalQEC.Distance.Surface.Square.Column.toll_nn
#print axioms RenewalQEC.Distance.Surface.Square.Column.untouched
#print axioms RenewalQEC.Distance.Surface.Square.Column.early_zero
#print axioms RenewalQEC.Distance.Surface.Square.Column.terminal_law
#print axioms RenewalQEC.Distance.Surface.Square.Column.bulk_bounds
#print axioms RenewalQEC.Distance.Surface.Square.Column.edge_charge
#print axioms RenewalQEC.Distance.Surface.Square.Column.bulk_charge
#print axioms RenewalQEC.Distance.Surface.Square.Column.touched
#print axioms RenewalQEC.Distance.Surface.Square.Column.toll_cost
#print axioms RenewalQEC.Distance.Surface.Square.Column.localFactor_one
#print axioms RenewalQEC.Distance.Surface.Square.Column.product_charge

-- Supplement G. Exterior assignment cover, physical contact independence and weighted union bound
#print axioms RenewalQEC.Distance.Surface.Square.Column.assigned_sum
#print axioms RenewalQEC.Distance.Surface.Square.Column.mate_exists
#print axioms RenewalQEC.Distance.Surface.Square.Column.mate_off
#print axioms RenewalQEC.Distance.Surface.Square.Column.mate_group
#print axioms RenewalQEC.Distance.Surface.Square.Column.contact_pair
#print axioms RenewalQEC.Distance.Surface.Square.Column.contact_unique
#print axioms RenewalQEC.Distance.Surface.Square.Column.spoke_touches
#print axioms RenewalQEC.Distance.Surface.Square.Column.spoke_inj
#print axioms RenewalQEC.Distance.Surface.Square.Column.delta_eq
#print axioms RenewalQEC.Distance.Surface.Square.Column.pair_indicator
#print axioms RenewalQEC.Distance.Surface.Square.Column.spoke_law
#print axioms RenewalQEC.Distance.Surface.Square.Column.independent
#print axioms RenewalQEC.Distance.Surface.Square.Column.keep_nn
#print axioms RenewalQEC.Distance.Surface.Square.Column.keep_bit
#print axioms RenewalQEC.Distance.Surface.Square.Column.keep_site
#print axioms RenewalQEC.Distance.Surface.Square.Column.prior_pos
#print axioms RenewalQEC.Distance.Surface.Square.Column.terminal_interior
#print axioms RenewalQEC.Distance.Surface.Square.Column.fixedSite_prob
#print axioms RenewalQEC.Distance.Surface.Square.Column.fixedSite_none
#print axioms RenewalQEC.Distance.Surface.Square.Column.pairLaw_prob
#print axioms RenewalQEC.Distance.Surface.Square.Column.pairLaw_eq
#print axioms RenewalQEC.Distance.Surface.Square.Column.covered_here
#print axioms RenewalQEC.Distance.Surface.Square.Column.restricted_nn
#print axioms RenewalQEC.Distance.Surface.Square.Column.restricted_sum
#print axioms RenewalQEC.Distance.Surface.Square.Column.restricted_mark
#print axioms RenewalQEC.Distance.Surface.Square.Column.mark_le
#print axioms RenewalQEC.Distance.Surface.Square.Column.union_product
#print axioms RenewalQEC.Distance.Surface.Square.Column.union_root
#print axioms RenewalQEC.Distance.Surface.Square.Column.A_order
#print axioms RenewalQEC.Distance.Surface.Square.Column.A_bound
#print axioms RenewalQEC.Distance.Surface.Square.Column.covered_P9
#print axioms RenewalQEC.Distance.Surface.Square.Column.markedA_nn
#print axioms RenewalQEC.Distance.Surface.Square.Column.marked_contact_cost
#print axioms RenewalQEC.Distance.Surface.Square.Column.pattern_cost
#print axioms RenewalQEC.Distance.Surface.Square.Column.pinMass_pos
#print axioms RenewalQEC.Distance.Surface.Square.Column.keep_range
#print axioms RenewalQEC.Distance.Surface.Square.Column.selected_bounds
#print axioms RenewalQEC.Distance.Surface.Square.Column.pinned_bounds
#print axioms RenewalQEC.Distance.Surface.Square.Column.pin_split
#print axioms RenewalQEC.Distance.Surface.Square.Column.pin_contacts
#print axioms RenewalQEC.Distance.Surface.Square.Column.slide_inv
#print axioms RenewalQEC.Distance.Surface.Square.Column.marked_nn
#print axioms RenewalQEC.Distance.Surface.Square.Column.marked_sum
#print axioms RenewalQEC.Distance.Surface.Square.Column.marked_pair
#print axioms RenewalQEC.Distance.Surface.Square.Column.marked_bound
#print axioms RenewalQEC.Distance.Surface.Square.Column.prior_center
#print axioms RenewalQEC.Distance.Surface.Square.Column.prior_mate
#print axioms RenewalQEC.Distance.Surface.Square.Column.contact_half
#print axioms RenewalQEC.Distance.Surface.Square.Column.delta_mask

-- Supplement G. Construct edge-disjoint exterior trails, preserve row parities and count the candidates
#print axioms RenewalQEC.Distance.Surface.Square.Column.rim_size
#print axioms RenewalQEC.Distance.Surface.Square.Column.candidates_bound
#print axioms RenewalQEC.Distance.Surface.Square.Column.candidate_interval
#print axioms RenewalQEC.Distance.Surface.Square.Column.closed_ports
#print axioms RenewalQEC.Distance.Surface.Square.Column.level_product
#print axioms RenewalQEC.Distance.Surface.Square.Column.closed_even
#print axioms RenewalQEC.Distance.Surface.Square.Column.closed_remove
#print axioms RenewalQEC.Distance.Surface.Square.Column.disjoint_cover
#print axioms RenewalQEC.Distance.Surface.Square.Column.sites_mem
#print axioms RenewalQEC.Distance.Surface.Square.Column.sites_add
#print axioms RenewalQEC.Distance.Surface.Square.Column.disjoint_add
#print axioms RenewalQEC.Distance.Surface.Square.Column.decompose
#print axioms RenewalQEC.Distance.Surface.Square.Column.next_edge
#print axioms RenewalQEC.Distance.Surface.Square.Column.erase_balance
#print axioms RenewalQEC.Distance.Surface.Square.Column.erase_start
#print axioms RenewalQEC.Distance.Surface.Square.Column.erase_next
#print axioms RenewalQEC.Distance.Surface.Square.Column.differences_off
#print axioms RenewalQEC.Distance.Surface.Square.Column.same_check
#print axioms RenewalQEC.Distance.Surface.Square.Column.inner_factor
#print axioms RenewalQEC.Distance.Surface.Square.Column.port_product
#print axioms RenewalQEC.Distance.Surface.Square.Column.differences_balance
#print axioms RenewalQEC.Distance.Surface.Square.Column.cons_trail
#print axioms RenewalQEC.Distance.Surface.Square.Column.drain
#print axioms RenewalQEC.Distance.Surface.Square.Column.mem_ports
#print axioms RenewalQEC.Distance.Surface.Square.Column.ports_card
#print axioms RenewalQEC.Distance.Surface.Square.Column.contact_loose
#print axioms RenewalQEC.Distance.Surface.Square.Column.leaf_loose
#print axioms RenewalQEC.Distance.Surface.Square.Column.incident_level
#print axioms RenewalQEC.Distance.Surface.Square.Column.on_rim
#print axioms RenewalQEC.Distance.Surface.Square.Column.no_ports
#print axioms RenewalQEC.Distance.Surface.Square.Column.valid_span
#print axioms RenewalQEC.Distance.Surface.Square.Column.valid_size
#print axioms RenewalQEC.Distance.Surface.Square.Column.off_subset
#print axioms RenewalQEC.Distance.Surface.Square.Column.peel
#print axioms RenewalQEC.Distance.Surface.Square.Column.span_step
#print axioms RenewalQEC.Distance.Surface.Square.Column.trail_span
#print axioms RenewalQEC.Distance.Surface.Square.Column.cross_unit
#print axioms RenewalQEC.Distance.Surface.Square.Column.shift_sign
#print axioms RenewalQEC.Distance.Surface.Square.Column.cross_diff
#print axioms RenewalQEC.Distance.Surface.Square.Column.actual_shift
#print axioms RenewalQEC.Distance.Surface.Square.Column.physical_cover
#print axioms RenewalQEC.Distance.Surface.Square.Column.short_size
#print axioms RenewalQEC.Distance.Surface.Square.Column.short_mem
#print axioms RenewalQEC.Distance.Surface.Square.Column.rim_leaf
#print axioms RenewalQEC.Distance.Surface.Square.Column.rim_contact

-- Supplement G. Physical P11 and normalized comparison from the microscopic model
#print axioms RenewalQEC.Distance.Surface.Square.Column.maskSet_size
#print axioms RenewalQEC.Distance.Surface.Square.Column.terminal_site
#print axioms RenewalQEC.Distance.Surface.Square.Column.length_sum
#print axioms RenewalQEC.Distance.Surface.Square.Column.span_length
#print axioms RenewalQEC.Distance.Surface.Square.Column.in_interval
#print axioms RenewalQEC.Distance.Surface.Square.Column.covered_iff
#print axioms RenewalQEC.Distance.Surface.Square.Column.in_contact
#print axioms RenewalQEC.Distance.Surface.Square.Column.cost_choices
#print axioms RenewalQEC.Distance.Surface.Square.Column.charge_total
#print axioms RenewalQEC.Distance.Surface.Square.Column.weight_product
#print axioms RenewalQEC.Distance.Surface.Square.Column.trail_nn
#print axioms RenewalQEC.Distance.Surface.Square.Column.flip_nn
#print axioms RenewalQEC.Distance.Surface.Square.Column.charge_le
#print axioms RenewalQEC.Distance.Surface.Square.Column.family_total
#print axioms RenewalQEC.Distance.Surface.Square.Column.flip_total
#print axioms RenewalQEC.Distance.Surface.Square.Column.all_charges
#print axioms RenewalQEC.Distance.Surface.Square.Column.choice_eq
#print axioms RenewalQEC.Distance.Surface.Square.Column.choice_nn
#print axioms RenewalQEC.Distance.Surface.Square.Column.sum_choices
#print axioms RenewalQEC.Distance.Surface.Square.Column.prescribed
#print axioms RenewalQEC.Distance.Surface.Square.Column.covers_all
#print axioms RenewalQEC.Distance.Surface.Square.Column.good_off
#print axioms RenewalQEC.Distance.Surface.Square.Column.loose_count
#print axioms RenewalQEC.Distance.Surface.Square.Column.incident_count
#print axioms RenewalQEC.Distance.Surface.Square.Column.sites_size
#print axioms RenewalQEC.Distance.Surface.Square.Column.shift_support
#print axioms RenewalQEC.Distance.Surface.Square.Column.one_count
#print axioms RenewalQEC.Distance.Surface.Square.Column.long_count
#print axioms RenewalQEC.Distance.Surface.Square.Column.by_length
#print axioms RenewalQEC.Distance.Surface.Square.Column.length_budget
#print axioms RenewalQEC.Distance.Surface.Square.Column.contacts_exp
#print axioms RenewalQEC.Distance.Surface.Square.Column.physical_P11
#print axioms RenewalQEC.Distance.Surface.Square.Column.physical_transfer
#print axioms RenewalQEC.Distance.Surface.Square.Column.example_upper
#print axioms RenewalQEC.Distance.Surface.Square.Column.from_line_signs

-- Supplement G. Uniform oracle recovery on arbitrary widening strips
#print axioms RenewalQEC.Distance.Surface.Square.Strip.terminal_sign
#print axioms RenewalQEC.Distance.Surface.Square.Strip.face_mean
#print axioms RenewalQEC.Distance.Surface.Square.Strip.bias_bounds
#print axioms RenewalQEC.Distance.Surface.Square.Strip.mean_prob
#print axioms RenewalQEC.Distance.Surface.Square.Strip.separated
#print axioms RenewalQEC.Distance.Surface.Square.Strip.list_gap
#print axioms RenewalQEC.Distance.Surface.Square.Strip.far
#print axioms RenewalQEC.Distance.Surface.Square.Strip.fit
#print axioms RenewalQEC.Distance.Surface.Square.Strip.distinct
#print axioms RenewalQEC.Distance.Surface.Square.Strip.in_strip
#print axioms RenewalQEC.Distance.Surface.Square.Strip.enough
#print axioms RenewalQEC.Distance.Surface.Square.Strip.face_piece
#print axioms RenewalQEC.Distance.Surface.Square.Strip.face_value
#print axioms RenewalQEC.Distance.Surface.Square.Strip.absolute_bound
#print axioms RenewalQEC.Distance.Surface.Square.Strip.relative_bound
#print axioms RenewalQEC.Distance.Surface.Square.Strip.centered
#print axioms RenewalQEC.Distance.Surface.Square.Strip.tail_sum
#print axioms RenewalQEC.Distance.Surface.Square.Strip.both_tails
#print axioms RenewalQEC.Distance.Surface.Square.Strip.word_cost
#print axioms RenewalQEC.Distance.Surface.Square.Strip.outside_one
#print axioms RenewalQEC.Distance.Surface.Square.Strip.lower_cost
#print axioms RenewalQEC.Distance.Surface.Square.Strip.oracle_floor
#print axioms RenewalQEC.Distance.Surface.Square.Strip.law_one
#print axioms RenewalQEC.Distance.Surface.Square.Strip.noise_one
#print axioms RenewalQEC.Distance.Surface.Square.Strip.law_nn
#print axioms RenewalQEC.Distance.Surface.Square.Strip.weight_nn
#print axioms RenewalQEC.Distance.Surface.Square.Strip.table_nn
#print axioms RenewalQEC.Distance.Surface.Square.Strip.mid_law
#print axioms RenewalQEC.Distance.Surface.Square.Strip.injected_mid
#print axioms RenewalQEC.Distance.Surface.Square.Strip.injected_off
#print axioms RenewalQEC.Distance.Surface.Square.Strip.injection
#print axioms RenewalQEC.Distance.Surface.Square.Strip.apart
#print axioms RenewalQEC.Distance.Surface.Square.Strip.last_pair
#print axioms RenewalQEC.Distance.Surface.Square.Strip.early_pair
#print axioms RenewalQEC.Distance.Surface.Square.Strip.same_record
#print axioms RenewalQEC.Distance.Surface.Square.Strip.opposite_class
#print axioms RenewalQEC.Distance.Surface.Square.Strip.face_atom
#print axioms RenewalQEC.Distance.Surface.Square.Strip.push_obs
#print axioms RenewalQEC.Distance.Surface.Square.Strip.area_bound
#print axioms RenewalQEC.Distance.Surface.Square.Strip.growing
#print axioms RenewalQEC.Distance.Surface.Square.Strip.dominates
#print axioms RenewalQEC.Distance.Surface.Square.Strip.widening

-- Supplement G. Finite row certificates and interpolation for both noisy-readout examples
#print axioms RenewalQEC.Distance.Surface.Line.Grid.factors_cons
#print axioms RenewalQEC.Distance.Surface.Line.Grid.future_cons
#print axioms RenewalQEC.Distance.Surface.Line.Grid.future_nil
#print axioms RenewalQEC.Distance.Surface.Line.Grid.edge_bounds
#print axioms RenewalQEC.Distance.Surface.Line.Grid.factors_nn
#print axioms RenewalQEC.Distance.Surface.Line.Grid.forward_nn
#print axioms RenewalQEC.Distance.Surface.Line.Grid.future_nn
#print axioms RenewalQEC.Distance.Surface.Line.Grid.future_mono
#print axioms RenewalQEC.Distance.Surface.Line.Grid.value_nn
#print axioms RenewalQEC.Distance.Surface.Line.Grid.value_mono
#print axioms RenewalQEC.Distance.Surface.Line.Grid.value_scale
#print axioms RenewalQEC.Distance.Surface.Line.Grid.value_zero
#print axioms RenewalQEC.Distance.Surface.Line.Grid.flip_cons
#print axioms RenewalQEC.Distance.Surface.Line.Grid.value_next
#print axioms RenewalQEC.Distance.Surface.Line.Grid.start_flip
#print axioms RenewalQEC.Distance.Surface.Line.Grid.start_value
#print axioms RenewalQEC.Distance.Surface.Line.Grid.start_sum
#print axioms RenewalQEC.Distance.Surface.Line.Grid.initial_nn
#print axioms RenewalQEC.Distance.Surface.Line.Grid.initial_pos
#print axioms RenewalQEC.Distance.Surface.Line.Grid.compare_initial
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Graph.affine_coeff
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Graph.merge
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Graph.walk_blend
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Graph.bounds_blend
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Graph.radius_blend
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Graph.weight_shift
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Graph.positive_weight
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Graph.norm_blend
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Graph.convex
#print axioms RenewalQEC.Distance.Surface.Line.Grid.line_from_rows
#print axioms RenewalQEC.Distance.Surface.Line.Grid.square_from_rows
#print axioms RenewalQEC.Distance.Surface.Line.Grid.growth_base
#print axioms RenewalQEC.Distance.Surface.Line.Grid.quoted_growth
#print axioms RenewalQEC.Distance.Surface.Line.Grid.horizon
#print axioms RenewalQEC.Distance.Surface.Line.Grid.unit_nn
#print axioms RenewalQEC.Distance.Surface.Line.Grid.below_input
#print axioms RenewalQEC.Distance.Surface.Line.Grid.above_input
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Mesh.lower_walk
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Mesh.upper_walk
#print axioms RenewalQEC.Distance.Surface.Line.Grid.linear_future
#print axioms RenewalQEC.Distance.Surface.Line.Grid.interpolate_lower
#print axioms RenewalQEC.Distance.Surface.Line.Grid.lower_scaled
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Mesh.affine
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Mesh.action
#print axioms RenewalQEC.Distance.Surface.Line.Grid.norm_mix
#print axioms RenewalQEC.Distance.Surface.Line.Grid.norm_paired
#print axioms RenewalQEC.Distance.Surface.Line.Grid.interpolate_upper
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Graph.monotone
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Graph.linear
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Graph.walk_nn
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Graph.upper
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Graph.inhabited_bounds
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Graph.radius_le
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Graph.nonnegative
#print axioms RenewalQEC.Distance.Surface.Line.Grid.low_sound
#print axioms RenewalQEC.Distance.Surface.Line.Grid.high_sound
#print axioms RenewalQEC.Distance.Surface.Line.Grid.decay_ratio
#print axioms RenewalQEC.Distance.Surface.Line.Grid.decay_base
#print axioms RenewalQEC.Distance.Surface.Line.Grid.rows_sound
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Graph.lower
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Graph.row_bounds
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Graph.above_radius
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Mesh.lower_limit
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Mesh.power_compare
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Mesh.upper_limit
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Mesh.lower_normalized
#print axioms RenewalQEC.Distance.Surface.Line.secant_bound
#print axioms RenewalQEC.Distance.Surface.Line.noisy_secant

-- Supplement G. Certified narrow interval curvature and list versus continuum separation
#print axioms RenewalQEC.Distance.SuppG.moving_uniform
#print axioms RenewalQEC.Distance.SuppG.moving_bound
#print axioms RenewalQEC.Distance.Narrow.interiorJ
#print axioms RenewalQEC.Distance.Narrow.B.cn
#print axioms RenewalQEC.Distance.Narrow.B.widen
#print axioms RenewalQEC.Distance.Narrow.B.add
#print axioms RenewalQEC.Distance.Narrow.B.sub
#print axioms RenewalQEC.Distance.Narrow.B.mul
#print axioms RenewalQEC.Distance.Narrow.B.sqrt
#print axioms RenewalQEC.Distance.Narrow.B.div
#print axioms RenewalQEC.Distance.Narrow.curv_ff
#print axioms RenewalQEC.Distance.Narrow.curv_tf
#print axioms RenewalQEC.Distance.Narrow.curv_ft
#print axioms RenewalQEC.Distance.Narrow.curv_tt
#print axioms RenewalQEC.Distance.Narrow.curvature
#print axioms RenewalQEC.Distance.Narrow.pos_a
#print axioms RenewalQEC.Distance.Narrow.pos_b
#print axioms RenewalQEC.Distance.Narrow.pos_c
#print axioms RenewalQEC.Distance.Narrow.pos_E
#print axioms RenewalQEC.Distance.Narrow.pos_T
#print axioms RenewalQEC.Distance.Narrow.deriv_a
#print axioms RenewalQEC.Distance.Narrow.deriv_b
#print axioms RenewalQEC.Distance.Narrow.deriv_c
#print axioms RenewalQEC.Distance.Narrow.deriv_site
#print axioms RenewalQEC.Distance.Narrow.score_eq
#print axioms RenewalQEC.Distance.Narrow.deriv_score
#print axioms RenewalQEC.Distance.Narrow.prod_T
#print axioms RenewalQEC.Distance.Narrow.deriv_E
#print axioms RenewalQEC.Distance.Narrow.deriv_logP
#print axioms RenewalQEC.Distance.Narrow.exp_term
#print axioms RenewalQEC.Distance.Narrow.F_eq
#print axioms RenewalQEC.Distance.Narrow.diag_term
#print axioms RenewalQEC.Distance.Narrow.diagonal
#print axioms RenewalQEC.Distance.Narrow.balance
#print axioms RenewalQEC.Distance.Narrow.stationary
#print axioms RenewalQEC.Distance.Narrow.deriv_F
#print axioms RenewalQEC.Distance.Narrow.deriv_G
#print axioms RenewalQEC.Distance.Narrow.deriv_T
#print axioms RenewalQEC.Distance.Narrow.deriv_first
#print axioms RenewalQEC.Distance.Narrow.deriv_tilt
#print axioms RenewalQEC.Distance.Narrow.deriv_objective
#print axioms RenewalQEC.Distance.Narrow.deriv_velocity
#print axioms RenewalQEC.Distance.Narrow.deriv_term
#print axioms RenewalQEC.Distance.Narrow.taylor
#print axioms RenewalQEC.Distance.Narrow.B.exp
#print axioms RenewalQEC.Distance.Narrow.B.log
#print axioms RenewalQEC.Distance.Narrow.midJ
#print axioms RenewalQEC.Distance.Narrow.subset
#print axioms RenewalQEC.Distance.Narrow.atom_cont
#print axioms RenewalQEC.Distance.Narrow.reverse_order
#print axioms RenewalQEC.Distance.Narrow.uniform
#print axioms RenewalQEC.Distance.Narrow.supports_joint
#print axioms RenewalQEC.Distance.Narrow.interpolate
#print axioms RenewalQEC.Distance.Narrow.bill_interp
#print axioms RenewalQEC.Distance.Narrow.bill_eq
#print axioms RenewalQEC.Distance.Narrow.finite_sets
#print axioms RenewalQEC.Distance.Narrow.interval_cap
#print axioms RenewalQEC.Distance.Narrow.constant_order
#print axioms RenewalQEC.Distance.Narrow.log_a
#print axioms RenewalQEC.Distance.Narrow.log_b
#print axioms RenewalQEC.Distance.Narrow.log_c
#print axioms RenewalQEC.Distance.Narrow.menu
#print axioms RenewalQEC.Distance.Narrow.node_mem
#print axioms RenewalQEC.Distance.Narrow.bracket
#print axioms RenewalQEC.Distance.Narrow.decay_step
#print axioms RenewalQEC.Distance.Narrow.row_sum
#print axioms RenewalQEC.Distance.Narrow.deriv_augmented
#print axioms RenewalQEC.Distance.Narrow.deriv_gradient
#print axioms RenewalQEC.Distance.Narrow.mean_between
#print axioms RenewalQEC.Distance.Narrow.gradient_mono
#print axioms RenewalQEC.Distance.Narrow.upper_F
#print axioms RenewalQEC.Distance.Narrow.pair_bound
#print axioms RenewalQEC.Distance.Narrow.finite_recovery
#print axioms RenewalQEC.Distance.Narrow.score_a
#print axioms RenewalQEC.Distance.Narrow.score_b
#print axioms RenewalQEC.Distance.Narrow.score_c
#print axioms RenewalQEC.Distance.Narrow.first_box
#print axioms RenewalQEC.Distance.Narrow.second_box
#print axioms RenewalQEC.Distance.Narrow.tilt_box
#print axioms RenewalQEC.Distance.Narrow.reverse_box
#print axioms RenewalQEC.Distance.Narrow.site_a
#print axioms RenewalQEC.Distance.Narrow.site_b
#print axioms RenewalQEC.Distance.Narrow.site_c
#print axioms RenewalQEC.Distance.Narrow.box_T
#print axioms RenewalQEC.Distance.Narrow.box_E
#print axioms RenewalQEC.Distance.Narrow.active
#print axioms RenewalQEC.Distance.Narrow.law
#print axioms RenewalQEC.Distance.Narrow.model
#print axioms RenewalQEC.Distance.Narrow.positive
#print axioms RenewalQEC.Distance.Narrow.Supports.mul
#print axioms RenewalQEC.Distance.Narrow.Supports.prod
#print axioms RenewalQEC.Distance.Narrow.affine_support
#print axioms RenewalQEC.Distance.Narrow.site_support
#print axioms RenewalQEC.Distance.Narrow.mass_support
#print axioms RenewalQEC.Distance.Narrow.base_pos
#print axioms RenewalQEC.Distance.Narrow.base_support
#print axioms RenewalQEC.Distance.Narrow.bill_sandwich
#print axioms RenewalQEC.Distance.Narrow.mesh_cap
#print axioms RenewalQEC.Distance.Narrow.large
#print axioms RenewalQEC.Distance.Narrow.small
#print axioms RenewalQEC.Distance.Narrow.input_ff
#print axioms RenewalQEC.Distance.Narrow.input_tf
#print axioms RenewalQEC.Distance.Narrow.input_ft
#print axioms RenewalQEC.Distance.Narrow.input_tt
#print axioms RenewalQEC.Distance.SuppG.tilt_pos
#print axioms RenewalQEC.Distance.SuppG.tilt_center

-- Supplement G. Certified one-record exponent and the physical risk lower bound
#print axioms RenewalQEC.Distance.OneRecord.Paired.q_pos
#print axioms RenewalQEC.Distance.OneRecord.Paired.q_one
#print axioms RenewalQEC.Distance.OneRecord.Paired.left_pos
#print axioms RenewalQEC.Distance.OneRecord.Paired.right_pos
#print axioms RenewalQEC.Distance.OneRecord.Paired.split
#print axioms RenewalQEC.Distance.OneRecord.Paired.weight_pos
#print axioms RenewalQEC.Distance.OneRecord.Paired.weight_one
#print axioms RenewalQEC.Distance.OneRecord.Paired.score_check
#print axioms RenewalQEC.Distance.OneRecord.Paired.lo_box
#print axioms RenewalQEC.Distance.OneRecord.Paired.hi_box
#print axioms RenewalQEC.Distance.OneRecord.Paired.mass_eq
#print axioms RenewalQEC.Distance.OneRecord.Paired.normalize
#print axioms RenewalQEC.Distance.OneRecord.Paired.charge_bound
#print axioms RenewalQEC.Distance.OneRecord.Paired.nonflat
#print axioms RenewalQEC.Distance.OneRecord.Paired.letter_inj
#print axioms RenewalQEC.Distance.OneRecord.Paired.letter_mass
#print axioms RenewalQEC.Distance.OneRecord.Paired.randomized_sum
#print axioms RenewalQEC.Distance.OneRecord.Paired.deployment_L
#print axioms RenewalQEC.Distance.OneRecord.Paired.calibration_L
#print axioms RenewalQEC.Distance.OneRecord.Paired.compare
#print axioms RenewalQEC.Distance.OneRecord.Paired.full_floor
#print axioms RenewalQEC.Distance.OneRecord.Paired.ignore
#print axioms RenewalQEC.Distance.OneRecord.Paired.one_record_rate
#print axioms RenewalQEC.Distance.OneRecord.Paired.shift_inj
#print axioms RenewalQEC.Distance.OneRecord.Paired.embed_inj
#print axioms RenewalQEC.Distance.OneRecord.Paired.contrast
#print axioms RenewalQEC.Distance.OneRecord.Paired.loss_nn
#print axioms RenewalQEC.Distance.OneRecord.Paired.loss_total
#print axioms RenewalQEC.Distance.OneRecord.Paired.charge_nn
#print axioms RenewalQEC.Distance.OneRecord.Paired.charge_sum
#print axioms RenewalQEC.Distance.OneRecord.Paired.mean_l
#print axioms RenewalQEC.Distance.OneRecord.Paired.mean_r
#print axioms RenewalQEC.Distance.OneRecord.Paired.test_bound
#print axioms RenewalQEC.Distance.OneRecord.Paired.lower_decimal
#print axioms RenewalQEC.Distance.OneRecord.Paired.upper_decimal
#print axioms RenewalQEC.Distance.OneRecord.Paired.ends
#print axioms RenewalQEC.Distance.OneRecord.Paired.interior_min
#print axioms RenewalQEC.Distance.OneRecord.Paired.enclosure
#print axioms RenewalQEC.Distance.OneRecord.Paired.sharp
#print axioms RenewalQEC.Distance.OneRecord.Paired.deployment_R
#print axioms RenewalQEC.Distance.OneRecord.Paired.calibration_R
#print axioms RenewalQEC.Distance.OneRecord.Paired.combine
#print axioms RenewalQEC.Distance.OneRecord.Paired.dpos
#print axioms RenewalQEC.Distance.OneRecord.Paired.cpos
#print axioms RenewalQEC.Distance.OneRecord.Paired.lbox
#print axioms RenewalQEC.Distance.OneRecord.Paired.rbox
#print axioms RenewalQEC.Distance.OneRecord.Paired.all_tilts
#print axioms RenewalQEC.Distance.OneRecord.Paired.test_value

-- Supplement G. Entropy equality and strict dominance, probe deviations and risk
#print axioms RenewalQEC.Distance.Interval.small_mgf
#print axioms RenewalQEC.Distance.Interval.tail_mgf
#print axioms RenewalQEC.Distance.SuppG.Entropy.both_laws
#print axioms RenewalQEC.Distance.SuppG.Entropy.physical_gap
#print axioms RenewalQEC.Distance.SuppG.Entropy.log_mix
#print axioms RenewalQEC.Distance.SuppG.Entropy.affine
#print axioms RenewalQEC.Distance.SuppG.Entropy.optimal
#print axioms RenewalQEC.Distance.SuppG.Entropy.half_J
#print axioms RenewalQEC.Distance.SuppG.Entropy.symmetric
#print axioms RenewalQEC.Distance.Interval.ordinary_cost
#print axioms RenewalQEC.Distance.Interval.probe_deriv
#print axioms RenewalQEC.Distance.Interval.Model.probe_split
#print axioms RenewalQEC.Distance.SuppG.Entropy.value_eq
#print axioms RenewalQEC.Distance.SuppG.Entropy.normalized
#print axioms RenewalQEC.Distance.SuppG.Entropy.normalized_value
#print axioms RenewalQEC.Distance.SuppG.Entropy.strict
#print axioms RenewalQEC.Distance.SuppG.Entropy.entropy_bound
#print axioms RenewalQEC.Distance.Interval.estimatePower_pos
#print axioms RenewalQEC.Distance.Interval.weighted_moments
#print axioms RenewalQEC.Distance.Interval.far_cost

-- Supplement G. Gaussian slabs, score perturbation and exact local disagreement margins
#print axioms RenewalQEC.Distance.SuppG.Margin.two_masses
#print axioms RenewalQEC.Distance.SuppG.Margin.ratio_small
#print axioms RenewalQEC.Distance.SuppG.Margin.loss_log
#print axioms RenewalQEC.Distance.SuppG.Margin.disagreement
#print axioms RenewalQEC.Distance.SuppG.Margin.gap_pos
#print axioms RenewalQEC.Distance.SuppG.Margin.gap_floor
#print axioms RenewalQEC.Distance.SuppG.Margin.atom_pos
#print axioms RenewalQEC.Distance.SuppG.Margin.score_size
#print axioms RenewalQEC.Distance.SuppG.Margin.score_shift
#print axioms RenewalQEC.Distance.SuppG.Margin.local_gap
#print axioms RenewalQEC.Distance.SuppG.Margin.mean_positive
#print axioms RenewalQEC.Distance.SuppG.Margin.mean_exact
#print axioms RenewalQEC.Distance.SuppG.Margin.opposite_mean
#print axioms RenewalQEC.Distance.SuppG.Margin.prob_log
#print axioms RenewalQEC.Distance.SuppG.Margin.scale_log
#print axioms RenewalQEC.Distance.SuppG.Margin.nu_one
#print axioms RenewalQEC.Distance.SuppG.Margin.nu_change
#print axioms RenewalQEC.Distance.SuppG.Margin.l1_change
#print axioms RenewalQEC.Distance.SuppG.Margin.outside
#print axioms RenewalQEC.Distance.SuppG.Margin.score_eq
#print axioms RenewalQEC.Distance.SuppG.Margin.outside_cost
#print axioms RenewalQEC.Distance.SuppG.Margin.log_bound
#print axioms RenewalQEC.Distance.SuppG.Margin.physical
#print axioms RenewalQEC.Distance.SuppG.Margin.log_atom
#print axioms RenewalQEC.Distance.SuppG.Margin.log_score
#print axioms RenewalQEC.Distance.SuppG.Margin.log_tilt
#print axioms RenewalQEC.Distance.SuppG.Margin.self_weight
#print axioms RenewalQEC.Distance.SuppG.Margin.dot
#print axioms RenewalQEC.Distance.SuppG.Margin.dot_bound
#print axioms RenewalQEC.Distance.SuppG.Margin.fluct_center
#print axioms RenewalQEC.Distance.SuppG.Margin.centered
#print axioms RenewalQEC.Distance.SuppG.Margin.difference
#print axioms RenewalQEC.Distance.SuppG.Margin.perturbation
#print axioms RenewalQEC.Distance.SuppG.Margin.uniform_perturbation
#print axioms RenewalQEC.Distance.SuppG.Slab.env_pos
#print axioms RenewalQEC.Distance.SuppG.Slab.env_sum
#print axioms RenewalQEC.Distance.SuppG.Slab.env_large
#print axioms RenewalQEC.Distance.SuppG.Slab.half_env
#print axioms RenewalQEC.Distance.Law.slab_tail
#print axioms RenewalQEC.Distance.Interval.Model.slab_tail
#print axioms RenewalQEC.Distance.SuppG.Slab.unit_interval
#print axioms RenewalQEC.Distance.SuppG.Slab.pointwise
#print axioms RenewalQEC.Distance.SuppG.Slab.two_halves
#print axioms RenewalQEC.Distance.SuppG.Slab.gaussian
#print axioms RenewalQEC.Distance.SuppG.Margin.log_weight
#print axioms RenewalQEC.Distance.SuppG.Margin.log_ratio
#print axioms RenewalQEC.Distance.SuppG.Margin.product_gap
#print axioms RenewalQEC.Distance.SuppG.Margin.both_products
#print axioms RenewalQEC.Distance.SuppG.Margin.small_eventually

-- Supplement G. Exact mesh interpolation, integer updates and arithmetic error bounds
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Arithmetic.Between.nn
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Arithmetic.Between.unit
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Arithmetic.interpolate
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Arithmetic.ordinary
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Arithmetic.rationalize
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Arithmetic.powered
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Arithmetic.coeff_nn
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Arithmetic.coeff_sum
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Arithmetic.barycenter
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Arithmetic.joint_mean
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Arithmetic.ordinary_mesh
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Arithmetic.powered_mesh
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Arithmetic.blend_pos
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Arithmetic.log_blend
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Arithmetic.root_bit
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Arithmetic.run_eq
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Arithmetic.eight
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Integer.original_eq
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Integer.row_eq
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Integer.noisy_eq
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Integer.link_eq
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Integer.masks_inj
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Integer.update_eq
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Integer.original_le
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Integer.row_le
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Integer.link_le
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Integer.update_le
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Integer.update_fits
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Integer.wide_product
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Integer.chart_size
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Integer.reported
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Arithmetic.Within.exact
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Arithmetic.Within.positive
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Arithmetic.Within.zero
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Arithmetic.Within.widen
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Arithmetic.Within.trans
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Arithmetic.Within.mul
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Arithmetic.Within.add
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Arithmetic.Within.sqrt
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Arithmetic.Within.inv
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Arithmetic.Within.div
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Arithmetic.gap_error
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Arithmetic.fraction_error
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Arithmetic.ordinary_error
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Arithmetic.powered_error
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Arithmetic.rounded_div
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Arithmetic.power_error
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Arithmetic.eight_rounded
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Arithmetic.coefficient_error
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Arithmetic.row_padded
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Arithmetic.graph_padded
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Arithmetic.unit_pos
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Arithmetic.sum_error
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Arithmetic.row_error
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Arithmetic.padded
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Arithmetic.log_budget

-- Supplement G. Strict convexity, half-tilt bound and numerical examples of G.1
#print axioms RenewalQEC.Distance.OneRecord.Numerical.interval_bound
#print axioms RenewalQEC.Distance.OneRecord.Numerical.crossing
#print axioms RenewalQEC.Distance.OneRecord.Numerical.leftHigh
#print axioms RenewalQEC.Distance.OneRecord.Numerical.rightHigh
#print axioms RenewalQEC.Distance.OneRecord.Numerical.testHigh
#print axioms RenewalQEC.Distance.OneRecord.Numerical.exampleHigh
#print axioms RenewalQEC.Distance.OneRecord.Numerical.leftLarge
#print axioms RenewalQEC.Distance.OneRecord.Numerical.rightLarge
#print axioms RenewalQEC.Distance.OneRecord.Numerical.testLarge
#print axioms RenewalQEC.Distance.OneRecord.Numerical.exampleLarge
#print axioms RenewalQEC.Distance.OneRecord.Numerical.leftLow
#print axioms RenewalQEC.Distance.OneRecord.Numerical.rightLow
#print axioms RenewalQEC.Distance.OneRecord.Numerical.testLow
#print axioms RenewalQEC.Distance.OneRecord.Numerical.exampleLow
#print axioms RenewalQEC.Distance.OneRecord.Numerical.leftTen
#print axioms RenewalQEC.Distance.OneRecord.Numerical.rightTen
#print axioms RenewalQEC.Distance.OneRecord.Numerical.testTen
#print axioms RenewalQEC.Distance.OneRecord.Numerical.exampleTen
#print axioms RenewalQEC.Distance.SuppG.atom_continuous
#print axioms RenewalQEC.Distance.SuppG.pair_continuous
#print axioms RenewalQEC.Distance.Law.Physical.half_numerator
#print axioms RenewalQEC.Distance.Law.Physical.half_denominator
#print axioms RenewalQEC.Distance.Law.Physical.half_ratio
#print axioms RenewalQEC.Distance.Law.Physical.half_bound
#print axioms RenewalQEC.Distance.SuppG.strict_moment
#print axioms RenewalQEC.Distance.SuppG.opposite_atoms
#print axioms RenewalQEC.Distance.SuppG.strict_Z
#print axioms RenewalQEC.Distance.SuppG.pair_unique
#print axioms RenewalQEC.Distance.OneRecord.Numerical.inner_box
#print axioms RenewalQEC.Distance.OneRecord.Numerical.box0
#print axioms RenewalQEC.Distance.OneRecord.Numerical.box1
#print axioms RenewalQEC.Distance.OneRecord.Numerical.box2
#print axioms RenewalQEC.Distance.OneRecord.Numerical.box3
#print axioms RenewalQEC.Distance.OneRecord.Numerical.box4
#print axioms RenewalQEC.Distance.OneRecord.Numerical.taylor
#print axioms RenewalQEC.Distance.OneRecord.Numerical.score_check
#print axioms RenewalQEC.Distance.OneRecord.Numerical.atoms
#print axioms RenewalQEC.Distance.OneRecord.Numerical.Test.below
#print axioms RenewalQEC.Distance.OneRecord.Numerical.Test.above
#print axioms RenewalQEC.Distance.OneRecord.Numerical.cap_box

-- Supplement G. Raw numerical targets, orientation reduction and the exact terminal model
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Fold.nodes
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Fold.starts
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Fold.row
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Fold.ordinary
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Fold.swapped
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Fold.powered
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Fold.low
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Fold.high
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Lattice.initial_active
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Lattice.initial_inactive
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Lattice.forward_pos
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Lattice.forward_missing
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Lattice.perfect_even
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Lattice.perfect_odd
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Integer.exact_row
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Integer.exact_update
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Integer.perfect_le
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Integer.perfect_scale
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Integer.perfect_size
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Certificate.readoutGrowth_bound
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Certificate.perfectGrowth_bound
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Certificate.readout_signs
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Certificate.localized_signs
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Certificate.dyadic_pow
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Certificate.normalized
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Certificate.decay
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Certificate.readoutOne_bound
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Certificate.readoutTwo_bound
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Certificate.perfectOne_bound
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Certificate.perfectEight_bound
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Certificate.readout131
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Certificate.readout132
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Certificate.readout133
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Certificate.perfect129
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Certificate.perfect130
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Certificate.perfect131

-- Supplement G. Closed fourth-power meshes, physical starts and reachable row tests
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Mesh.reach_closed
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Mesh.reach_min
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Mesh.reach_starts
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Mesh.reach_row
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Mesh.reach_raw
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Mesh.reach_low
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Mesh.reach_high
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Mesh.restricted_nodes
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Mesh.restricted_starts
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Mesh.restricted_ordinary
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Mesh.restricted_powered
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Mesh.restricted_row
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Lattice.level_top
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Lattice.level_zero
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Lattice.level_strict
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Lattice.adjacent
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Lattice.coord_strict
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Lattice.readoutOne_rows
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Lattice.readoutTwo_rows
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Lattice.perfectOne_rows
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Lattice.perfectEight_rows
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Lattice.readoutGrowth_rows
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Lattice.perfectGrowth_rows
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Lattice.readout_signs
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Lattice.localized_signs
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Lattice.level_mem
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Lattice.coord_mono
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Lattice.grid_nodes
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Lattice.grid_starts
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Lattice.x_mean
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Lattice.y_mean
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Lattice.grid_ordinary
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Lattice.unit_eq
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Lattice.vector_le
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Lattice.vector_hit
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Lattice.vector_mass
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Lattice.prob_nn
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Lattice.prob_one
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Lattice.prob_mean
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Lattice.vector_at
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Lattice.vector_off
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Lattice.vector_nn
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Lattice.root_mean
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Lattice.grid_powered
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Lattice.grid_low
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Lattice.grid_high
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Lattice.low
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Lattice.high
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Lattice.samples

-- Supplement G. Integer row verification and physical examples on the order-14 grid
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Check.ratio_bounds
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Check.frac_scale
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Check.unique_cell
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Check.axis_mean
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Check.first_weight
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Check.row_test
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Check.ordinary_demo
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Check.powered_demo
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Check.ordinary_frac
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Check.root_frac
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Check.index_mean
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Check.index_pos
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Check.axis_eval
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Check.index_step
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Check.inside_cell
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Check.interior_bound
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Check.marginals
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Check.valid_sample
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Check.marginal_bound
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Check.scale_max
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Check.peak_attained
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Check.scale_int
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Check.phys
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Check.noisy_scale
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Check.ideal_scale
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Check.grid_mass
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Check.power_bounds
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Check.Bounds.add
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Check.Bounds.mul
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Check.Bounds.sum
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Check.Bounds.ratio
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Check.step_bounds
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Check.unit_row
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Check.start_ints
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Check.start_step
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Check.check_all
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Check.symbol_sum
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Check.first_row

-- Supplement G. Separate single-vector transition tables and one-sided half-tilt certificates
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.ordinary
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.powered
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.lower_rate
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.upper_rate
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.avg_nn
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.root_nn
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.below
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.closed
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.nodes
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.includes
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.pair_ne
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.pair_ordinary
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.pair_powered
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.pair_row
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.action_eq
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.lower
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.upper
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.raw
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.above
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.next_lower
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.next_upper
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.mono
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.linear
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.finite_lower
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.finite_upper

-- Supplement G. Kernel-checked half-tilt witnesses and the high-recurrence localized sign
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.at_pair
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.subrow
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.superrow
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.active_iff
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.Ready.limit
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.good
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.link
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.first
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.covers
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.moment
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.beta
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.update
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.prob_sum
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.avg_eq
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.root_eq
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.term_eq
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.inner_eq
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.act_eq
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.pair_eq
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.checked
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.code_lt
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.sym_code
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.code_sym
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.reverse_sym
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.sum_four
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.sum_eight
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.lower
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.upper
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.minor
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.major
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.ratio_lt
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.high_recurrence
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.low_recurrence
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.cross10L_ready
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.cross10L_mom
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.cross10R_ready
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.cross10R_mom
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.TenCross_check
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.left10_ready
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.left10_mom
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.TenLeft_check
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.ten_left
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.ten_right
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.ten_cross
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.perfect_eight
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.localized_eight
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.remaining
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.right10_ready
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.right10_mom
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.TenRight_check

-- Supplement G. Adaptive paired witnesses for both readout decay bounds and the low-recurrence square sign
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.cross01L_ready
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.cross01L_mom
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.cross01R_ready
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.cross01R_mom
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.OneCross_check
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.left01_ready
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.left01_mom
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.OneLeft_check
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.one_left
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.one_right
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.one_cross
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.perfect_one
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.localized_one
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.via_growth
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.right01_ready
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.right01_mom
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.OneRight_check
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.readOneCL_ready
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.readOneCL_mom
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.readOneCR_ready
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.readOneCR_mom
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.ReadOneC_check
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.readOneL_ready
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.readOneL_mom
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.ReadOneL_check
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.readOneR_ready
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.readOneR_mom
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.ReadOneR_check
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.at_half
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.readOne_left
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.readOne_right
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.readOne_cross
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.readOne_base
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.readTwo_left
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.readTwo_right
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.readTwo_cross
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.readTwo_base
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.via_noisy_growth
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.readTwoCL_ready
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.readTwoCL_mom
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.readTwoCR_ready
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.readTwoCR_mom
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.ReadTwoC_check
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.readTwoL_ready
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.readTwoL_mom
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.ReadTwoL_check
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.readTwoR_ready
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.readTwoR_mom
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert.ReadTwoR_check

-- Supplement G. Full-interval growth proofs, all three physical crossings and eventual minimax risks
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.Ideal129F_steps
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.Ideal129G_steps
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.Ideal129_check
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.Ideal130F_steps
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.Ideal130G_steps
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.Ideal130_check
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.Ideal131F_steps
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.Ideal131G_steps
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.Ideal131_check
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.Ideal_validL
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.Ideal_selfL
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.Ideal_validR
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.Ideal_selfR
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.Ideal_row129
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.Ideal_row130
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.Ideal_row131
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.Ideal_growth
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.IdealOracleL_ready
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.IdealOracleL_mom
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.IdealSelfL_check
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.IdealOracleR_ready
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.IdealOracleR_mom
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.IdealSelfR_check
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.IdealLeft_ready
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.IdealLeft_mom
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.IdealRight_ready
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.IdealRight_mom
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.IdealLeft_live
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.IdealRight_live
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.Late131F_steps
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.Late131G_steps
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.Late131_check
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.Late132F_steps
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.Late132G_steps
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.Late132_check
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.Late133F_steps
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.Late133G_steps
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.Late133_check
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.Late_validL
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.Late_selfL
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.Late_validR
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.Late_selfR
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.Late_row131
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.Late_row132
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.Late_row133
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.Late_growth
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.LateOracleL_ready
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.LateOracleL_mom
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.LateSelfL_check
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.LateOracleR_ready
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.LateOracleR_mom
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.LateSelfR_check
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.LateLeft_ready
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.LateLeft_mom
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.LateRight_ready
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.LateRight_mom
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.LateLeft_live
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.LateRight_live
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.wt
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.scaled_eq
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.rest
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.check_pair
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.raw
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.entry_nn
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.enclose
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.conclude
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.walk
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.normalized
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.comparison
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.square_signs
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.line_signs
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.square_risks
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.line_risks
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.square_upper
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.square_lower
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.line_upper
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.bracket
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.scalar
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.pos
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.mass_pos
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.norm_one
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.norm_dom
#print axioms RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt.cover

-- Supplement G. P4 and P5 over every height, odd width and checkerboard phase
#print axioms RenewalQEC.Distance.Surface.Square.Rect.flux_fill
#print axioms RenewalQEC.Distance.Surface.Square.Rect.read_fill
#print axioms RenewalQEC.Distance.Surface.Square.Rect.shifted_half
#print axioms RenewalQEC.Distance.Surface.Square.Rect.match_fill
#print axioms RenewalQEC.Distance.Surface.Square.Rect.lift
#print axioms RenewalQEC.Distance.Surface.Square.Rect.push
#print axioms RenewalQEC.Distance.Surface.Square.Rect.le_cut
#print axioms RenewalQEC.Distance.Surface.Square.Rect.full
#print axioms RenewalQEC.Distance.Surface.Square.Rect.full_score
#print axioms RenewalQEC.Distance.Surface.Square.Rect.full_support
#print axioms RenewalQEC.Distance.Surface.Square.Rect.whole_g
#print axioms RenewalQEC.Distance.Surface.Square.Rect.widen_g
#print axioms RenewalQEC.Distance.Surface.Square.Rect.envelope
#print axioms RenewalQEC.Distance.Surface.Square.Rect.all_rectangles_P4
#print axioms RenewalQEC.Distance.Surface.Square.Rect.Window.size
#print axioms RenewalQEC.Distance.Surface.Square.Rect.Window.cont
#print axioms RenewalQEC.Distance.Surface.Square.Rect.Window.convex
#print axioms RenewalQEC.Distance.Surface.Square.Rect.Window.sign
#print axioms RenewalQEC.Distance.Surface.Square.Rect.all_rectangles_P5
#print axioms RenewalQEC.Distance.Surface.Square.Rect.columns
#print axioms RenewalQEC.Distance.Surface.Square.Rect.expand_at
#print axioms RenewalQEC.Distance.Surface.Square.Rect.expand_odd
#print axioms RenewalQEC.Distance.Surface.Square.Rect.expand_support
#print axioms RenewalQEC.Distance.Surface.Square.Rect.shape
#print axioms RenewalQEC.Distance.Surface.Square.Rect.invol
#print axioms RenewalQEC.Distance.Surface.Square.Rect.site_swap
#print axioms RenewalQEC.Distance.Surface.Square.Rect.invariant
#print axioms RenewalQEC.Distance.Surface.Square.Rect.fresh

-- Theorem S11. Measurable observations and the stopped KL identity
#print axioms RenewalQEC.Sequential.Transcript.expected_price
#print axioms RenewalQEC.Sequential.Transcript.price_lower
#print axioms RenewalQEC.Sequential.Transcript.stopped
#print axioms RenewalQEC.Sequential.Transcript.done_meas
#print axioms RenewalQEC.Sequential.Transcript.done_past
#print axioms RenewalQEC.Sequential.Transcript.partition
#print axioms RenewalQEC.Sequential.Transcript.step_take
#print axioms RenewalQEC.Sequential.Transcript.step_done
#print axioms RenewalQEC.Sequential.Transcript.step_meas
#print axioms RenewalQEC.Sequential.Transcript.weight_meas
#print axioms RenewalQEC.Sequential.Transcript.weight_past
#print axioms RenewalQEC.Sequential.Transcript.one_event
#print axioms RenewalQEC.Sequential.Transcript.test_event
#print axioms RenewalQEC.Sequential.Transcript.binary_event
#print axioms RenewalQEC.Sequential.Transcript.distinguish
#print axioms RenewalQEC.Sequential.Transcript.S11
#print axioms RenewalQEC.Sequential.Transcript.zero_error
#print axioms RenewalQEC.Sequential.Transcript.restrict_prefix
#print axioms RenewalQEC.Sequential.Transcript.take_prefix
#print axioms RenewalQEC.Sequential.Transcript.prefixes
#print axioms RenewalQEC.Sequential.Transcript.signed
#print axioms RenewalQEC.Sequential.Transcript.mean_reward
#print axioms RenewalQEC.Sequential.Transcript.paid_fin
#print axioms RenewalQEC.Sequential.Transcript.actual_count
#print axioms RenewalQEC.Sequential.Transcript.paid_meas
#print axioms RenewalQEC.Sequential.Transcript.wald
#print axioms RenewalQEC.Sequential.Transcript.real_paid
#print axioms RenewalQEC.Sequential.Transcript.fixed
#print axioms RenewalQEC.Sequential.Transcript.union_done
#print axioms RenewalQEC.Sequential.Transcript.stopped_meas
#print axioms RenewalQEC.Sequential.Transcript.density
#print axioms RenewalQEC.Sequential.Transcript.derivative
#print axioms RenewalQEC.Sequential.Transcript.log_product
#print axioms RenewalQEC.Sequential.Transcript.stopped_log
#print axioms RenewalQEC.Sequential.Transcript.identity

-- C.3–4 and G.3–5. Suprema, exact testing, slope constants and finite-size rate
#print axioms RenewalQEC.Distance.TwoRecords.exact_curve
#print axioms RenewalQEC.Distance.TwoRecords.exact_F
#print axioms RenewalQEC.Distance.TwoRecords.exact_ratio
#print axioms RenewalQEC.Sequential.Transcript.prob_bound
#print axioms RenewalQEC.Sequential.Transcript.exact_binary
#print axioms RenewalQEC.Distance.TwoRecords.coef_range
#print axioms RenewalQEC.Distance.TwoRecords.direction
#print axioms RenewalQEC.Distance.TwoRecords.increasing_factor
#print axioms RenewalQEC.Distance.TwoRecords.factor_bound
#print axioms RenewalQEC.Distance.Surface.Square.overhead_rate
#print axioms RenewalQEC.Distance.Surface.Square.all_rectangles_upper
#print axioms RenewalQEC.Sequential.Run.bound_peak
#print axioms RenewalQEC.Sequential.Run.ville

-- C.4. Full words versus syndrome calibration and the Fourier kernel
#print axioms RenewalQEC.Distance.TwoRecords.Words.margin
#print axioms RenewalQEC.Distance.TwoRecords.Words.odds
#print axioms RenewalQEC.Distance.TwoRecords.Words.kernel_min
#print axioms RenewalQEC.Distance.TwoRecords.Words.fourier_kernel
#print axioms RenewalQEC.Distance.TwoRecords.Words.fourth_le
#print axioms RenewalQEC.Distance.TwoRecords.Words.common_support
#print axioms RenewalQEC.Distance.TwoRecords.Words.fourth_site
#print axioms RenewalQEC.Distance.TwoRecords.Words.fourth_product
#print axioms RenewalQEC.Distance.TwoRecords.Words.measured
#print axioms RenewalQEC.Distance.TwoRecords.Words.bill
#print axioms RenewalQEC.Distance.TwoRecords.Words.either_bill
#print axioms RenewalQEC.Distance.TwoRecords.Words.penalty_bound
#print axioms RenewalQEC.Distance.TwoRecords.Words.moving_pair
#print axioms RenewalQEC.Distance.TwoRecords.Words.substitution
#print axioms RenewalQEC.Distance.TwoRecords.Words.unique_lift
#print axioms RenewalQEC.Distance.TwoRecords.Words.restore_good
#print axioms RenewalQEC.Distance.TwoRecords.Words.majorize
#print axioms RenewalQEC.Distance.TwoRecords.Words.gain_bound
#print axioms RenewalQEC.Distance.TwoRecords.Words.cert_nn
#print axioms RenewalQEC.Distance.TwoRecords.Words.bias_mean
#print axioms RenewalQEC.Distance.TwoRecords.Words.mean_cert
#print axioms RenewalQEC.Distance.TwoRecords.Words.charge
#print axioms RenewalQEC.Distance.TwoRecords.Words.union_bound
#print axioms RenewalQEC.Distance.TwoRecords.Words.failure
#print axioms RenewalQEC.Distance.TwoRecords.Words.ranges
#print axioms RenewalQEC.Distance.TwoRecords.Words.site_eq
#print axioms RenewalQEC.Distance.TwoRecords.Words.oracle_cap
#print axioms RenewalQEC.Distance.TwoRecords.Words.center_floor
#print axioms RenewalQEC.Distance.TwoRecords.Words.oracle_floor
#print axioms RenewalQEC.Distance.TwoRecords.Words.other_nn
#print axioms RenewalQEC.Distance.TwoRecords.Words.scaled
#print axioms RenewalQEC.Distance.TwoRecords.Words.budget
#print axioms RenewalQEC.Distance.TwoRecords.Words.tiny
#print axioms RenewalQEC.Distance.TwoRecords.Words.swap
#print axioms RenewalQEC.Distance.TwoRecords.Words.clamp_bounds
#print axioms RenewalQEC.Distance.TwoRecords.Words.adjusted
#print axioms RenewalQEC.Distance.TwoRecords.Words.cauchy
#print axioms RenewalQEC.Distance.TwoRecords.Words.holder
#print axioms RenewalQEC.Distance.TwoRecords.Words.iid_support
#print axioms RenewalQEC.Distance.TwoRecords.Words.transfer

-- Revised C.1–2 and D.4. Complete fibers, sharp stability and finite patch corrections
#print axioms RenewalQEC.Distance.Box.scaled_bill
#print axioms RenewalQEC.Distance.Box.scaled_excess
#print axioms RenewalQEC.Distance.Interval.Model.exact_stability
#print axioms RenewalQEC.Distance.flat_lift
#print axioms RenewalQEC.Distance.Law.class_lifts
#print axioms RenewalQEC.Distance.Law.two_lifts
#print axioms RenewalQEC.Distance.Law.four_lifts
#print axioms RenewalQEC.Distance.Law.opposed_bound
#print axioms RenewalQEC.Distance.Law.localized_transfer
#print axioms RenewalQEC.Distance.Surface.Square.patch_correction

-- Revised C and D. Uniform constants, budgets, widening strip and localized column
#print axioms RenewalQEC.Distance.Interval.Model.S5
#print axioms RenewalQEC.Distance.Interval.Model.uniform_interior
#print axioms RenewalQEC.Distance.Interval.Model.ratio_bounds
#print axioms RenewalQEC.Distance.Surface.root_limsup
#print axioms RenewalQEC.Distance.Surface.Line.readout_limsup
#print axioms RenewalQEC.Distance.Surface.Square.localized_column
#print axioms RenewalQEC.Distance.Interval.prefix_independent
#print axioms RenewalQEC.Distance.Interval.Model.short_blocks
#print axioms RenewalQEC.Distance.Interval.Model.cost_monotone
#print axioms RenewalQEC.Distance.TwoRecords.diverging_records
#print axioms RenewalQEC.Distance.Surface.Square.Strip.strip_minimax
#print axioms RenewalQEC.Distance.TwoRecords.zero_records
#print axioms RenewalQEC.Distance.TwoRecords.threshold_iff
#print axioms RenewalQEC.Distance.TwoRecords.Words.oracle_chain

-- D.4. Physical box tail, outer frame and uniformity over compact parameter sets
#print axioms RenewalQEC.Distance.Surface.Square.Boxes.cont_atom
#print axioms RenewalQEC.Distance.Surface.Square.Boxes.cont_cost
#print axioms RenewalQEC.Distance.Surface.Square.Boxes.compact_tail
#print axioms RenewalQEC.Distance.Surface.Square.Boxes.starts_count
#print axioms RenewalQEC.Distance.Surface.Square.Boxes.choose_starts
#print axioms RenewalQEC.Distance.Surface.Square.Boxes.sets_count
#print axioms RenewalQEC.Distance.Surface.Square.Boxes.family_count
#print axioms RenewalQEC.Distance.Surface.Square.Boxes.indices
#print axioms RenewalQEC.Distance.Surface.Square.Boxes.axes
#print axioms RenewalQEC.Distance.Surface.Square.Boxes.rim_size
#print axioms RenewalQEC.Distance.Surface.Square.Boxes.patch_tail
#print axioms RenewalQEC.Distance.Surface.Square.Boxes.rim_mem
#print axioms RenewalQEC.Distance.Surface.Square.Boxes.connected_rim
#print axioms RenewalQEC.Distance.Surface.Square.Boxes.approach
#print axioms RenewalQEC.Distance.Surface.Square.Boxes.Joined.widen
#print axioms RenewalQEC.Distance.Surface.Square.Boxes.Joined.project
#print axioms RenewalQEC.Distance.Surface.Square.Boxes.rim_joined
#print axioms RenewalQEC.Distance.Surface.Square.Boxes.rim_covers
#print axioms RenewalQEC.Distance.Surface.Square.Boxes.family_cover
#print axioms RenewalQEC.Distance.Surface.Square.Boxes.coupled_tail
#print axioms RenewalQEC.Distance.Surface.Square.Boxes.small_step
#print axioms RenewalQEC.Distance.Surface.Square.Boxes.adjacent_tiles
#print axioms RenewalQEC.Distance.Surface.Square.Boxes.two_steps
#print axioms RenewalQEC.Distance.Surface.Square.Boxes.nearby
#print axioms RenewalQEC.Distance.Surface.Square.Boxes.separate
#print axioms RenewalQEC.Distance.Surface.Square.Boxes.area
#print axioms RenewalQEC.Distance.Surface.Square.Boxes.select
#print axioms RenewalQEC.Distance.Surface.Square.Boxes.volume_bound
#print axioms RenewalQEC.Distance.Surface.Square.Boxes.threshold
#print axioms RenewalQEC.Distance.Surface.Square.Boxes.uniform_tail
#print axioms RenewalQEC.Distance.Surface.Square.Boxes.degree
#print axioms RenewalQEC.Distance.Surface.Square.Boxes.step
#print axioms RenewalQEC.Distance.Surface.Square.Boxes.origin
#print axioms RenewalQEC.Distance.Surface.Square.Boxes.detour
#print axioms RenewalQEC.Distance.Surface.Square.Boxes.walk_count
#print axioms RenewalQEC.Distance.Surface.Square.Boxes.traverse
#print axioms RenewalQEC.Distance.Surface.Square.Boxes.box_prefix

#print axioms RenewalQEC.Burst.adjacent
#print axioms RenewalQEC.Burst.bayes
#print axioms RenewalQEC.Burst.both
#print axioms RenewalQEC.Burst.continuousAfter
#print axioms RenewalQEC.Burst.drop_first
#print axioms RenewalQEC.Burst.dual
#print axioms RenewalQEC.Burst.edge_diff
#print axioms RenewalQEC.Burst.edge_next
#print axioms RenewalQEC.Burst.edge_zero
#print axioms RenewalQEC.Burst.expand
#print axioms RenewalQEC.Burst.first
#print axioms RenewalQEC.Burst.firstOne
#print axioms RenewalQEC.Burst.flow
#print axioms RenewalQEC.Burst.goodAfter
#print axioms RenewalQEC.Burst.interior
#print axioms RenewalQEC.Burst.joint_one
#print axioms RenewalQEC.Burst.lag
#print axioms RenewalQEC.Burst.leadingZeros
#print axioms RenewalQEC.Burst.matchedMarkov
#print axioms RenewalQEC.Burst.multiple
#print axioms RenewalQEC.Burst.noFault
#print axioms RenewalQEC.Burst.nonzeroWord
#print axioms RenewalQEC.Burst.normalized
#print axioms RenewalQEC.Burst.params
#print axioms RenewalQEC.Burst.positive
#print axioms RenewalQEC.Burst.shift
#print axioms RenewalQEC.Burst.single
#print axioms RenewalQEC.Burst.stationary
#print axioms RenewalQEC.Burst.stay0
#print axioms RenewalQEC.Burst.suffix
#print axioms RenewalQEC.Burst.xorSum
#print axioms RenewalQEC.Burst.zeroStart
#print axioms RenewalQEC.DisjointCSS.bound
#print axioms RenewalQEC.DisjointCSS.css_bound
#print axioms RenewalQEC.DisjointCSS.disjoint
#print axioms RenewalQEC.DisjointCSS.example3
#print axioms RenewalQEC.DisjointCSS.example6
#print axioms RenewalQEC.DisjointCSS.family
#print axioms RenewalQEC.DisjointCSS.labels_iff
#print axioms RenewalQEC.DisjointCSS.nonneg
#print axioms RenewalQEC.DisjointCSS.normalized
#print axioms RenewalQEC.DisjointCSS.opposite
#print axioms RenewalQEC.DisjointCSS.pos_inj
#print axioms RenewalQEC.DisjointCSS.pos_range
#print axioms RenewalQEC.DisjointCSS.pulse_mask
#print axioms RenewalQEC.DisjointCSS.same
#print axioms RenewalQEC.DisjointCSS.signs
#print axioms RenewalQEC.DisjointCSS.view
#print axioms RenewalQEC.Distance.Surface.Square.Strip.Known.centerLaw
#print axioms RenewalQEC.Distance.Surface.Square.Strip.Known.independentExterior
#print axioms RenewalQEC.Distance.Surface.Square.Strip.Known.knownAbsolute_bound
#print axioms RenewalQEC.Distance.Surface.Square.Strip.Known.knownArea_bound
#print axioms RenewalQEC.Distance.Surface.Square.Strip.Known.knownFace_atom
#print axioms RenewalQEC.Distance.Surface.Square.Strip.Known.knownLower_cost
#print axioms RenewalQEC.Distance.Surface.Square.Strip.Known.knownOracle_floor
#print axioms RenewalQEC.Distance.Surface.Square.Strip.Known.knownOutside_one
#print axioms RenewalQEC.Distance.Surface.Square.Strip.Known.knownPush_obs
#print axioms RenewalQEC.Distance.Surface.Square.Strip.Known.knownRelative_bound
#print axioms RenewalQEC.Distance.Surface.Square.Strip.Known.knownTable_nn
#print axioms RenewalQEC.Distance.Surface.Square.Strip.Known.knownWeight_nn
#print axioms RenewalQEC.Distance.Surface.Square.Strip.Known.knownWidening
#print axioms RenewalQEC.Distance.Surface.Square.Strip.Known.nonnegative
#print axioms RenewalQEC.Distance.Surface.Square.Strip.Known.normalized
#print axioms RenewalQEC.Distance.Surface.Square.Strip.Known.quietCase
#print axioms RenewalQEC.PaperResults.allThreeParts
#print axioms RenewalQEC.PaperResults.channels
#print axioms RenewalQEC.PaperResults.laws
#print axioms RenewalQEC.PaperResults.manyClasses
#print axioms RenewalQEC.PaperResults.matched
#print axioms RenewalQEC.PaperResults.opposingPairs
#print axioms RenewalQEC.PaperResults.originalPair
#print axioms RenewalQEC.PaperResults.readoutMargin
#print axioms RenewalQEC.PaperResults.squareConditions
#print axioms RenewalQEC.PaperResults.stripCase
#print axioms RenewalQEC.PaperResults.twoSides
#print axioms RenewalQEC.PaperResults.zeroRecurrence
#print axioms RenewalQEC.PaperResults.calibrationBudgets
