import RenewalQEC

/-!
# Axiom audit for selected RenewalQEC declarations

Each command prints the transitive axiom dependencies of a declaration.
The allowed set is propext, Classical.choice and Quot.sound. For the scope
of Supplement F, including hypotheses of conditional results, see lean/README.md.
-/

-- 1. Reusable foundations (MathlibExt): RenewalProcess, BayesDecision (Lemma S1, Thm. S8, Prop. S4), FiniteHoeffding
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
#print axioms RenewalQEC.theorem_S8_weak_or_d3_invariance
#print axioms RenewalQEC.theorem_S8_d5_lambdaR_survival
#print axioms RenewalQEC.combined_bayesRisk_le_union
#print axioms RenewalQEC.combined_witness_leading_limit
#print axioms RenewalQEC.theorem_S8_combined_relative_minimax
#print axioms RenewalQEC.rep5_quadratic_exact_invariance

-- 10. Proposition S1 (prop:supp_linear_pairs): Linear-Rate Correlated Pair Geometric Trichotomy (SI Section A.6)
#print axioms RenewalQEC.prop_S4_pair_syndrome_ne_single
#print axioms RenewalQEC.prop_S4_d_eff3_bayesRisk_le
#print axioms RenewalQEC.prop_S4_distance_preserving_pairs
#print axioms RenewalQEC.linearPairs_bayesRisk_linear
#print axioms RenewalQEC.single_round_flip_floor
#print axioms RenewalQEC.linearPairs_collapse_rate
#print axioms RenewalQEC.prop_S4_distance_reducing_witness_collapse
#print axioms RenewalQEC.linearPairs_end_masses
#print axioms RenewalQEC.linearPairs_two_record_bound
#print axioms RenewalQEC.prop_S4_distance_reducing_order_p_counterexample
#print axioms RenewalQEC.rep3_linear_pair_counterexample_exact

-- 11. Propositions S2 & S3 (SI Section B.1), SI Section B.2 Admissibility, & SI Section E.1 Spitz Identity
#print axioms RenewalQEC.prop_identification
#print axioms RenewalQEC.prop_identification_unique
#print axioms RenewalQEC.witnessLaws_lag2_moments
#print axioms RenewalQEC.prop_noisy_readout_cancellation
#print axioms RenewalQEC.prop_noisy_readout_unique
#print axioms RenewalQEC.admissible_three_round_iff
#print axioms RenewalQEC.admissible_three_round_cone_iff
#print axioms RenewalQEC.non_admissible_counterexample
#print axioms RenewalQEC.spitz_parity_inversion

-- 12. Theorem S5 (thm:supp_interval, SI Section B.3) & SI Section B.2 Sharp Budget (22,112)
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

-- Supplement F, DistanceDecision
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

-- Supplement F, DistanceCounts
#print axioms RenewalQEC.Distance.leading_objective
#print axioms RenewalQEC.Distance.leading_minimax
#print axioms RenewalQEC.Distance.S9_three
#print axioms RenewalQEC.Distance.S9_larger
#print axioms RenewalQEC.Distance.S9_decay
#print axioms RenewalQEC.Distance.sandwich
#print axioms RenewalQEC.Distance.split_limit

-- Supplement F, DistanceExponents
#print axioms RenewalQEC.Distance.affinity_deficit
#print axioms RenewalQEC.Distance.base_gap_iff
#print axioms RenewalQEC.Distance.markov_exception
#print axioms RenewalQEC.Distance.lawB_base
#print axioms RenewalQEC.Distance.lawB_log_ratio
#print axioms RenewalQEC.Distance.low_rate_then_distance

-- Supplement F, DistanceTransfer
#print axioms RenewalQEC.Distance.cross_oracle
#print axioms RenewalQEC.Distance.cross_minimax
#print axioms RenewalQEC.Distance.walk_nonneg
#print axioms RenewalQEC.Distance.walk_bound
#print axioms RenewalQEC.Distance.weighted_path_bound
#print axioms RenewalQEC.Distance.transfer_decay
#print axioms RenewalQEC.Distance.edge_sum
#print axioms RenewalQEC.Distance.walk_edge_sum

-- Supplement F, DistanceCertificate
#print axioms RenewalQEC.Distance.cross4_enclosure
#print axioms RenewalQEC.Distance.kernel4_bound
#print axioms RenewalQEC.Distance.kernel4_step
#print axioms RenewalQEC.Distance.oracle4_lower
#print axioms RenewalQEC.Distance.certified_decay

-- Supplement F, DistanceMoments
#print axioms RenewalQEC.Distance.fractional_sum
#print axioms RenewalQEC.Distance.fractional_product
#print axioms RenewalQEC.Distance.iid_moment
#print axioms RenewalQEC.Distance.cost_nonneg
#print axioms RenewalQEC.Distance.path_partition
#print axioms RenewalQEC.Distance.noisy_moment
#print axioms RenewalQEC.Distance.iid_one
#print axioms RenewalQEC.Distance.clean_loss
#print axioms RenewalQEC.Distance.moment_decay

-- Supplement F, DistanceTilt
#print axioms RenewalQEC.Distance.moment_below_one
#print axioms RenewalQEC.Distance.common_tilt
#print axioms RenewalQEC.Distance.small_readout

-- Supplement F, DistanceGap
#print axioms RenewalQEC.Distance.exponential_gap
#print axioms RenewalQEC.Distance.tilted_gap

-- Supplement F, DistanceBoundary
#print axioms RenewalQEC.Distance.sample_one
#print axioms RenewalQEC.Distance.sample_pos
#print axioms RenewalQEC.Distance.endpoint_signs
#print axioms RenewalQEC.Distance.change_sign
#print axioms RenewalQEC.Distance.boundary_choice
#print axioms RenewalQEC.Distance.sample_change
#print axioms RenewalQEC.Distance.clean_mass
#print axioms RenewalQEC.Distance.lawB_noisy_gap

-- Supplement F, DistanceHistories
#print axioms RenewalQEC.Distance.readout_floor
#print axioms RenewalQEC.Distance.hidden_root
#print axioms RenewalQEC.Distance.cross_histories
#print axioms RenewalQEC.Distance.readout_edge
#print axioms RenewalQEC.Distance.oracle_paths

-- Supplement F, DistanceOverlap
#print axioms RenewalQEC.Distance.overlap_upper
#print axioms RenewalQEC.Distance.tilt_norm
#print axioms RenewalQEC.Distance.tilt_swap
#print axioms RenewalQEC.Distance.tilt_test
#print axioms RenewalQEC.Distance.test_lower
#print axioms RenewalQEC.Distance.overlap_lower
#print axioms RenewalQEC.Distance.sandwich_root
#print axioms RenewalQEC.Distance.overlap_root
#print axioms RenewalQEC.Distance.oracle_root

-- Supplement F, DistanceChain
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

-- Supplement F, DistancePairing
#print axioms RenewalQEC.Distance.bond_factor
#print axioms RenewalQEC.Distance.channel_affinity
#print axioms RenewalQEC.Distance.prior_affinity
#print axioms RenewalQEC.Distance.pair_paths
#print axioms RenewalQEC.Distance.path_recursion
#print axioms RenewalQEC.Distance.chain_transfer

-- Supplement F, DistanceChainFloor
#print axioms RenewalQEC.Distance.constant_diff
#print axioms RenewalQEC.Distance.chain_floor
#print axioms RenewalQEC.Distance.oracle_positive
#print axioms RenewalQEC.Distance.oracle_eventual
#print axioms RenewalQEC.Distance.chain_oracle_upper

-- Supplement F, DistanceSiteLaw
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

-- Supplement F, DistanceDecoder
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

-- Supplement F, DistanceMarkov
#print axioms RenewalQEC.Distance.boundary_injective
#print axioms RenewalQEC.Distance.boundary_B
#print axioms RenewalQEC.Distance.markov_nn
#print axioms RenewalQEC.Distance.markov_boundary
#print axioms RenewalQEC.Distance.first_flipped
#print axioms RenewalQEC.Distance.competitor_pos
#print axioms RenewalQEC.Distance.classify_even
#print axioms RenewalQEC.Distance.noisy_markov_gap

-- Supplement F, DistanceFourState
#print axioms RenewalQEC.Distance.single_four
#print axioms RenewalQEC.Distance.four_formula
#print axioms RenewalQEC.Distance.cross_four
#print axioms RenewalQEC.Distance.four_pair
#print axioms RenewalQEC.Distance.four_floor
#print axioms RenewalQEC.Distance.four_state_convergence

-- Supplement F, DistanceSpectral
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

-- Supplement F, DistanceIdeal
#print axioms RenewalQEC.Distance.noiseless
#print axioms RenewalQEC.Distance.ideal_score
#print axioms RenewalQEC.Distance.ideal_loss_sum
#print axioms RenewalQEC.Distance.ideal_union

-- Supplement F, DistanceScore
#print axioms RenewalQEC.Distance.score_sum
#print axioms RenewalQEC.Distance.ratio_power
#print axioms RenewalQEC.Distance.reciprocal_test
#print axioms RenewalQEC.Distance.endpoint_test
#print axioms RenewalQEC.Distance.balanced_value
#print axioms RenewalQEC.Distance.score_bound
#print axioms RenewalQEC.Distance.markov_upper

-- Supplement F, DistanceTiltedSite
#print axioms RenewalQEC.Distance.tiltedSite_one
#print axioms RenewalQEC.Distance.tiltedSite_pos
#print axioms RenewalQEC.Distance.general_signs
#print axioms RenewalQEC.Distance.tilted_change_sign
#print axioms RenewalQEC.Distance.choose_sample
#print axioms RenewalQEC.Distance.site_change
#print axioms RenewalQEC.Distance.ideal_lower
#print axioms RenewalQEC.Distance.markov_root
#print axioms RenewalQEC.Distance.exact_B_log_ratio

-- Supplement F, DistanceEndpoints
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

-- Supplement F, DistanceReadoutTable
#print axioms RenewalQEC.Distance.joint_nn
#print axioms RenewalQEC.Distance.joint_push
#print axioms RenewalQEC.Distance.joint_loss
#print axioms RenewalQEC.Distance.logical_floor
#print axioms RenewalQEC.Distance.data_one
#print axioms RenewalQEC.Distance.data_split
#print axioms RenewalQEC.Distance.join_left
#print axioms RenewalQEC.Distance.join_right

-- Supplement F, DistanceDisjoint
#print axioms RenewalQEC.Distance.raw_nn
#print axioms RenewalQEC.Distance.block_split
#print axioms RenewalQEC.Distance.block_push
#print axioms RenewalQEC.Distance.support_floor

-- Supplement F, DistanceSpatial
#print axioms RenewalQEC.Distance.source_pulse
#print axioms RenewalQEC.Distance.endpoint_probability
#print axioms RenewalQEC.Distance.source_regime
#print axioms RenewalQEC.Distance.spatial_bound
#print axioms RenewalQEC.Distance.checkerboard_injective

-- Supplement F, DistancePatterns
#print axioms RenewalQEC.Distance.two_prod
#print axioms RenewalQEC.Distance.mixed_prod
#print axioms RenewalQEC.Distance.moved_score
#print axioms RenewalQEC.Distance.sum_flats
#print axioms RenewalQEC.Distance.flat_mx
#print axioms RenewalQEC.Distance.flat_bad
#print axioms RenewalQEC.Distance.mixed_scores
#print axioms RenewalQEC.Distance.penalty_equivalent

-- Supplement F, DistanceSplitLimit
#print axioms RenewalQEC.Distance.split_coeff
#print axioms RenewalQEC.Distance.split_AB

-- Supplement F, DistanceIndex
#print axioms RenewalQEC.Distance.singleOn_unique
#print axioms RenewalQEC.Distance.split_index
#print axioms RenewalQEC.Distance.mixed_single
#print axioms RenewalQEC.Distance.split_injective
#print axioms RenewalQEC.Distance.split_count

-- Supplement F, DistanceConflict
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

-- Supplement F, DistanceSmall
#print axioms RenewalQEC.Distance.single_scale
#print axioms RenewalQEC.Distance.heavy_mass
#print axioms RenewalQEC.Distance.negligible

-- Supplement F, DistanceUniformRows
#print axioms RenewalQEC.Distance.two_single
#print axioms RenewalQEC.Distance.uni_injective
#print axioms RenewalQEC.Distance.uni_disjoint
#print axioms RenewalQEC.Distance.frac_limit
#print axioms RenewalQEC.Distance.two_limit

-- Supplement F, DistanceGroups
#print axioms RenewalQEC.Distance.sum_frac
#print axioms RenewalQEC.Distance.sum_groups
#print axioms RenewalQEC.Distance.combo_nn

-- Supplement F, DistanceMixture
#print axioms RenewalQEC.Distance.combo_limit

-- Supplement F, DistanceDual
#print axioms RenewalQEC.Distance.reg_nn
#print axioms RenewalQEC.Distance.mix_diff
#print axioms RenewalQEC.Distance.dual_lower
#print axioms RenewalQEC.Distance.blend_reg
#print axioms RenewalQEC.Distance.dual_upper

-- Supplement F, DistanceReduction
#print axioms RenewalQEC.Distance.dual_filter
#print axioms RenewalQEC.Distance.dual_limit
#print axioms RenewalQEC.Distance.scale_relative
#print axioms RenewalQEC.Distance.coeff_pos
#print axioms RenewalQEC.Distance.table_limits
#print axioms RenewalQEC.Distance.charge_limit
#print axioms RenewalQEC.Distance.full_limit
#print axioms RenewalQEC.Distance.S9

-- Supplement F, DistanceWaiting
#print axioms RenewalQEC.Distance.faults_injective
#print axioms RenewalQEC.Distance.support_injective
#print axioms RenewalQEC.Distance.boundary_support
#print axioms RenewalQEC.Distance.step_support
#print axioms RenewalQEC.Distance.word_law
#print axioms RenewalQEC.Distance.waiting_source

-- Supplement F, DistanceTheorems
#print axioms RenewalQEC.Distance.H_max
#print axioms RenewalQEC.Distance.S10
#print axioms RenewalQEC.Distance.S11
#print axioms RenewalQEC.Distance.S12
#print axioms RenewalQEC.Distance.S5

-- Supplement F, DistanceWalsh
#print axioms RenewalQEC.Distance.char_flip
#print axioms RenewalQEC.Distance.char_kernel
#print axioms RenewalQEC.Distance.char_mask
#print axioms RenewalQEC.Distance.exact_transform
#print axioms RenewalQEC.Distance.categorical_factor

-- Supplement F, DistancePolicies
#print axioms RenewalQEC.Distance.policy_loss
#print axioms RenewalQEC.Distance.optimal_zero
#print axioms RenewalQEC.Distance.average_optimal
#print axioms RenewalQEC.Distance.average_margin
#print axioms RenewalQEC.Distance.rescale_policies
#print axioms RenewalQEC.Distance.risk_from_numerators
#print axioms RenewalQEC.Distance.selector_excess

-- Supplement F, DistancePersistence
#print axioms RenewalQEC.Distance.split_ratio
#print axioms RenewalQEC.Distance.enduring_disagreement
#print axioms RenewalQEC.Distance.distance_first

-- Supplement F, DistanceSlopes
#print axioms RenewalQEC.Distance.slope_right
#print axioms RenewalQEC.Distance.endpoint_slope
#print axioms RenewalQEC.Distance.eta_slope
#print axioms RenewalQEC.Distance.log_slope
#print axioms RenewalQEC.Distance.ideal_log_slope
#print axioms RenewalQEC.Distance.ratio_slope
#print axioms RenewalQEC.Distance.crossover_base

-- Supplement F, DistancePatch
#print axioms RenewalQEC.Distance.small_floor
#print axioms RenewalQEC.Distance.eta_positive
#print axioms RenewalQEC.Distance.patch_rate
#print axioms RenewalQEC.Distance.sparse_patch

-- Supplement F, DistanceOrbit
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

-- Supplement F, DistanceSpoke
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

-- Supplement F, DistanceEdgeRows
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

-- Supplement F, DistanceFree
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

-- Supplement F, DistanceShared
#print axioms RenewalQEC.Distance.decision_sum
#print axioms RenewalQEC.Distance.boundary_inj
#print axioms RenewalQEC.Distance.opposite_edges
#print axioms RenewalQEC.Distance.Law.winner_le
#print axioms RenewalQEC.Distance.Law.best_support
#print axioms RenewalQEC.Distance.Law.excess_le
#print axioms RenewalQEC.Distance.Law.common_tracks
#print axioms RenewalQEC.Distance.Law.competing

-- Supplement F, DistanceMarked
#print axioms RenewalQEC.Distance.marked_sum
#print axioms RenewalQEC.Distance.Law.charge_nn
#print axioms RenewalQEC.Distance.Law.charge_le_total
#print axioms RenewalQEC.Distance.Law.charge_sum
#print axioms RenewalQEC.Distance.Law.fee_symm
#print axioms RenewalQEC.Distance.Law.common_excess

-- Supplement F, DistanceMaj
#print axioms RenewalQEC.Distance.rows_pos
#print axioms RenewalQEC.Distance.central_max
#print axioms RenewalQEC.Distance.central_lower
#print axioms RenewalQEC.Distance.top_pos
#print axioms RenewalQEC.Distance.major_constant
#print axioms RenewalQEC.Distance.top_le_maj
#print axioms RenewalQEC.Distance.maj_le_top

-- Supplement F, DistancePartition
#print axioms RenewalQEC.Distance.losing_iff
#print axioms RenewalQEC.Distance.index_ne
#print axioms RenewalQEC.Distance.index_recover
#print axioms RenewalQEC.Distance.interiorLoss_inj
#print axioms RenewalQEC.Distance.index_not_edge
#print axioms RenewalQEC.Distance.Law.loss_nn
#print axioms RenewalQEC.Distance.Law.partition_loss
#print axioms RenewalQEC.Distance.Law.index_loss

-- Supplement F, DistanceInterior
#print axioms RenewalQEC.Distance.minority_bound
#print axioms RenewalQEC.Distance.Law.split_risk
#print axioms RenewalQEC.Distance.Law.split_bayes
#print axioms RenewalQEC.Distance.Law.floor

-- Supplement F, DistanceEnvelope
#print axioms RenewalQEC.Distance.envelope_zero
#print axioms RenewalQEC.Distance.envelope_mono
#print axioms RenewalQEC.Distance.normalized_fee
#print axioms RenewalQEC.Distance.Law.rho_nn
#print axioms RenewalQEC.Distance.Law.fee_nn
#print axioms RenewalQEC.Distance.Law.u_le
#print axioms RenewalQEC.Distance.Law.uniform_ideal

-- Supplement F, DistanceUniform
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

-- Supplement F, DistanceAxisBound
#print axioms RenewalQEC.Distance.sum_maj
#print axioms RenewalQEC.Distance.pair_sqrt_bound
#print axioms RenewalQEC.Distance.Law.mixed_oracle
#print axioms RenewalQEC.Distance.Law.boundary_oracle

-- Supplement F, DistanceMajorities
#print axioms RenewalQEC.Distance.bit_order
#print axioms RenewalQEC.Distance.constant_bit
#print axioms RenewalQEC.Distance.Law.factored
#print axioms RenewalQEC.Distance.Law.markov_decision

-- Supplement F, DistanceEndpointLoss
#print axioms RenewalQEC.Distance.end_symm
#print axioms RenewalQEC.Distance.end_nn
#print axioms RenewalQEC.Distance.marginal
#print axioms RenewalQEC.Distance.majority_xor
#print axioms RenewalQEC.Distance.exp_marginal
#print axioms RenewalQEC.Distance.both_chernoff
#print axioms RenewalQEC.Distance.endpoint_risk

-- Supplement F, DistanceRateBounds
#print axioms RenewalQEC.Distance.tail_twice
#print axioms RenewalQEC.Distance.minority_small
#print axioms RenewalQEC.Distance.both_small
#print axioms RenewalQEC.Distance.oracleCost_zero
#print axioms RenewalQEC.Distance.Law.self_rho
#print axioms RenewalQEC.Distance.Law.boundary_small

-- Supplement F, DistanceExactRisks
#print axioms RenewalQEC.Distance.near_low
#print axioms RenewalQEC.Distance.Low.space
#print axioms RenewalQEC.Distance.Low.positive
#print axioms RenewalQEC.Distance.Low.identities

-- Supplement F, DistanceVanishing
#print axioms RenewalQEC.Distance.tail_equiv
#print axioms RenewalQEC.Distance.bases_one
#print axioms RenewalQEC.Distance.normalized_zero
#print axioms RenewalQEC.Distance.simultaneous_small
#print axioms RenewalQEC.Distance.minority_negligible
#print axioms RenewalQEC.Distance.oracle_remainder
#print axioms RenewalQEC.Distance.oracle_joint
#print axioms RenewalQEC.Distance.excess_joint

-- Supplement F, DistanceJoint
#print axioms RenewalQEC.Distance.joint_equivalent
#print axioms RenewalQEC.Distance.joint_crossover

-- Supplement F, DistanceCoincidence
#print axioms RenewalQEC.Distance.endpoint_source
#print axioms RenewalQEC.Distance.active_ends
#print axioms RenewalQEC.Distance.both_leading
#print axioms RenewalQEC.Distance.diagonal_limit
#print axioms RenewalQEC.Distance.both_pointwise
#print axioms RenewalQEC.Distance.both_fixed

-- Supplement F, DistanceOrders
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

-- Supplement F, DistanceNumericalTilt
#print axioms RenewalQEC.Distance.Numerical.log32
#print axioms RenewalQEC.Distance.Numerical.t_bounds
#print axioms RenewalQEC.Distance.Numerical.change_negative
#print axioms RenewalQEC.Distance.Numerical.sampling_base
#print axioms RenewalQEC.Distance.Numerical.oracle_lt

-- Supplement F, DistanceNumericalRate
#print axioms RenewalQEC.Distance.Numerical.cutoff_pos
#print axioms RenewalQEC.Distance.Numerical.cutoff_le
#print axioms RenewalQEC.Distance.Numerical.decimal_power
#print axioms RenewalQEC.Distance.Numerical.fractional_small
#print axioms RenewalQEC.Distance.Numerical.moment_test
#print axioms RenewalQEC.Distance.Numerical.exponent_test

-- Supplement F, DistanceNumericalShifts
#print axioms RenewalQEC.Distance.Numerical.ν_pos
#print axioms RenewalQEC.Distance.Numerical.ν_one
#print axioms RenewalQEC.Distance.Numerical.pow_bounds
#print axioms RenewalQEC.Distance.Numerical.coarse
#print axioms RenewalQEC.Distance.Numerical.quiet_gap
#print axioms RenewalQEC.Distance.Numerical.moment

-- Supplement F, DistanceNumericalGap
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

-- Supplement F, DistanceExpansion
#print axioms RenewalQEC.Distance.Expansion.endpoints
#print axioms RenewalQEC.Distance.Expansion.origin
#print axioms RenewalQEC.Distance.Expansion.smooth
#print axioms RenewalQEC.Distance.Expansion.separation

-- Supplement F, DistanceRemainder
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

-- Supplement B.2, MethodsTangent
#print axioms RenewalQEC.Methods.Fit.neighborhood
#print axioms RenewalQEC.Methods.Fit.tangent

-- Supplement B.2, MethodsProjection
#print axioms RenewalQEC.Methods.Fit.MetricData.normal_positive
#print axioms RenewalQEC.Methods.Fit.MetricData.coordinate
#print axioms RenewalQEC.Methods.Fit.MetricData.in_half
#print axioms RenewalQEC.Methods.Fit.MetricData.project_zero
#print axioms RenewalQEC.Methods.Fit.MetricData.continuous
#print axioms RenewalQEC.Methods.Fit.MetricData.separation
#print axioms RenewalQEC.Methods.Fit.MetricData.unique_min
#print axioms RenewalQEC.Methods.Fit.MetricData.stability

-- Supplement B.2, MethodsBoundaryLaw
#print axioms RenewalQEC.Methods.Fit.gaussian_half
#print axioms RenewalQEC.Methods.Fit.projected_atom
#print axioms RenewalQEC.Methods.Fit.active_limit

-- Supplement B.2, MethodsFitLimit
#print axioms RenewalQEC.Methods.Fit.close
#print axioms RenewalQEC.Methods.Fit.fit_limit
#print axioms RenewalQEC.Methods.Fit.active_iff

-- Supplement B.2, MethodsScoreCLT
#print axioms RenewalQEC.Methods.Fit.directions
#print axioms RenewalQEC.Methods.Fit.score_clt
#print axioms RenewalQEC.Methods.Fit.iid_fit

-- Supplement B.2, MethodsCells
#print axioms RenewalQEC.Methods.Fit.sum_classes
#print axioms RenewalQEC.Methods.Fit.expect
#print axioms RenewalQEC.Methods.Fit.sum_flips
#print axioms RenewalQEC.Methods.Fit.factor
#print axioms RenewalQEC.Methods.Fit.normalized
#print axioms RenewalQEC.Methods.Fit.smooth_cell

-- Supplement B.2, MethodsBoundaryMoments
#print axioms RenewalQEC.Methods.Fit.attenuation
#print axioms RenewalQEC.Methods.Fit.left_value
#print axioms RenewalQEC.Methods.Fit.cross_value
#print axioms RenewalQEC.Methods.Fit.identities

-- Supplement B.2, MethodsRecover
#print axioms RenewalQEC.Methods.Fit.formulas
#print axioms RenewalQEC.Methods.Fit.recover
#print axioms RenewalQEC.Methods.Fit.open_box
#print axioms RenewalQEC.Methods.Fit.smooth_inverse
#print axioms RenewalQEC.Methods.Fit.injective_derivative

-- Supplement B.2, MethodsSupport
#print axioms RenewalQEC.Methods.Fit.realize
#print axioms RenewalQEC.Methods.Fit.at_source
#print axioms RenewalQEC.Methods.Fit.raw_positive
#print axioms RenewalQEC.Methods.Fit.positive

-- Supplement B.2, MethodsFisher
#print axioms RenewalQEC.Methods.Fit.definite
#print axioms RenewalQEC.Methods.Fit.invertible
#print axioms RenewalQEC.Methods.Fit.solve_eq
#print axioms RenewalQEC.Methods.Fit.uniform

-- Supplement B.2, MethodsInfluence
#print axioms RenewalQEC.Methods.Fit.cell_deriv
#print axioms RenewalQEC.Methods.Fit.score_value
#print axioms RenewalQEC.Methods.Fit.zero_mean
#print axioms RenewalQEC.Methods.Fit.information
#print axioms RenewalQEC.Methods.Fit.reciprocity
#print axioms RenewalQEC.Methods.Fit.centered
#print axioms RenewalQEC.Methods.Fit.inverse_covariance
#print axioms RenewalQEC.Methods.Fit.local_variance

-- Supplement B.2, MethodsScores
#print axioms RenewalQEC.Methods.Fit.Shots.integral
#print axioms RenewalQEC.Methods.Fit.Shots.mean
#print axioms RenewalQEC.Methods.Fit.Shots.moment
#print axioms RenewalQEC.Methods.Fit.Shots.var
#print axioms RenewalQEC.Methods.Fit.positive_variance
#print axioms RenewalQEC.Methods.Fit.three_round_fit

-- Supplement B.2, MethodsLocalExpansion
#print axioms RenewalQEC.Methods.Fit.derivative_path
#print axioms RenewalQEC.Methods.Fit.delta_path
#print axioms RenewalQEC.Methods.Fit.log_path

-- Supplement B.2, MethodsLikelihood
#print axioms RenewalQEC.Methods.Fit.location_cont
#print axioms RenewalQEC.Methods.Fit.pairing
#print axioms RenewalQEC.Methods.Fit.completed
#print axioms RenewalQEC.Methods.Fit.limit_cont
#print axioms RenewalQEC.Methods.Fit.decompose
#print axioms RenewalQEC.Methods.Fit.expansion

-- Supplement B.2, MethodsUniformLikelihood
#print axioms RenewalQEC.Methods.Fit.on_compact
#print axioms RenewalQEC.Methods.Fit.uniform_expansion
#print axioms RenewalQEC.Methods.Fit.continuous_projected
#print axioms RenewalQEC.Methods.Fit.shrink

-- Supplement B.2, MethodsDeviance
#print axioms RenewalQEC.Methods.Fit.dev_upper
#print axioms RenewalQEC.Methods.Fit.dev_lower
#print axioms RenewalQEC.Methods.Fit.dev_contrast

-- Supplement B.2, MethodsTableBound
#print axioms RenewalQEC.Methods.Fit.full_cells
#print axioms RenewalQEC.Methods.Fit.full_near
#print axioms RenewalQEC.Methods.Fit.full_frequencies
#print axioms RenewalQEC.Methods.Fit.div_bound
#print axioms RenewalQEC.Methods.Fit.table_bound

-- Supplement B.2, MethodsLocalize
#print axioms RenewalQEC.Methods.Fit.center_ok
#print axioms RenewalQEC.Methods.Fit.at_center
#print axioms RenewalQEC.Methods.Fit.near_ok
#print axioms RenewalQEC.Methods.Fit.inside
#print axioms RenewalQEC.Methods.Fit.localization
#print axioms RenewalQEC.Methods.Fit.unscale
#print axioms RenewalQEC.Methods.Fit.bounded

-- Supplement B.2, MethodsOptimizer
#print axioms RenewalQEC.Methods.Fit.rescaled_half
#print axioms RenewalQEC.Methods.Fit.local_region
#print axioms RenewalQEC.Methods.Fit.attained
#print axioms RenewalQEC.Methods.Fit.optimal_close

-- Supplement B.2, MethodsFrequencies
#print axioms RenewalQEC.Methods.Fit.step_pos
#print axioms RenewalQEC.Methods.Fit.step_limit
#print axioms RenewalQEC.Methods.Fit.observed_eq
#print axioms RenewalQEC.Methods.Fit.location_dev
#print axioms RenewalQEC.Methods.Fit.fluctuation_score

-- Supplement B.2, MethodsTight
#print axioms RenewalQEC.Methods.Fit.Shots.entry_mean
#print axioms RenewalQEC.Methods.Fit.Shots.entry_lp
#print axioms RenewalQEC.Methods.Fit.Shots.chebyshev
#print axioms RenewalQEC.Methods.Fit.Shots.tight

-- Supplement B.2, MethodsMLE
#print axioms RenewalQEC.Methods.Fit.relative
#print axioms RenewalQEC.Methods.Fit.optimal_iff
#print axioms RenewalQEC.Methods.Fit.mle_selects
#print axioms RenewalQEC.Methods.Fit.Shots.measurable_fit
#print axioms RenewalQEC.Methods.Fit.Shots.transfer
#print axioms RenewalQEC.Methods.Fit.Shots.attainment
#print axioms RenewalQEC.Methods.Fit.Shots.approximation

-- Supplement B.2, MethodsGaussian
#print axioms RenewalQEC.Methods.Fit.gaussian_cont
#print axioms RenewalQEC.Methods.Fit.form_sum
#print axioms RenewalQEC.Methods.Fit.gaussian_law

-- Supplement B.2, MethodsConstrained
#print axioms RenewalQEC.Methods.Fit.Shots.clt
#print axioms RenewalQEC.Methods.Fit.gaussian_atom
#print axioms RenewalQEC.Methods.Fit.half_mass
#print axioms RenewalQEC.Methods.Fit.Shots.constrained
#print axioms RenewalQEC.Methods.Fit.Shots.boundary_mle

-- Supplement B.2, MethodsResidual
#print axioms RenewalQEC.Methods.Fit.interior_score
#print axioms RenewalQEC.Methods.Fit.slope_path
#print axioms RenewalQEC.Methods.Fit.residual_path

-- Supplement B.2, MethodsActive
#print axioms RenewalQEC.Methods.Fit.uniform_score
#print axioms RenewalQEC.Methods.Fit.local_side
#print axioms RenewalQEC.Methods.Fit.sign_control

-- Supplement B.2, MethodsHits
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

-- Supplement F.5, DistanceAverageGap
#print axioms RenewalQEC.Distance.Plateau.mix_control
#print axioms RenewalQEC.Distance.Plateau.scale_mix
#print axioms RenewalQEC.Distance.Plateau.average_limit
#print axioms RenewalQEC.Distance.Plateau.average_strict

-- Supplement F, DistanceClassPenalty
#print axioms RenewalQEC.Distance.Law.damage_symm
#print axioms RenewalQEC.Distance.Law.mix_damage
#print axioms RenewalQEC.Distance.Law.full_mass

-- Supplement F, DistanceClassCharge
#print axioms RenewalQEC.Distance.Law.winner_nn
#print axioms RenewalQEC.Distance.Law.cost_nn
#print axioms RenewalQEC.Distance.Law.cost_sum
#print axioms RenewalQEC.Distance.Law.live_winner
#print axioms RenewalQEC.Distance.Law.cost_disputed
#print axioms RenewalQEC.Distance.Law.damage_sum

-- Supplement F, DistanceClassUniform
#print axioms RenewalQEC.Distance.Law.average_relative
#print axioms RenewalQEC.Distance.average_bound
#print axioms RenewalQEC.Distance.Regime.average_geometric
#print axioms RenewalQEC.Distance.average_uniform
