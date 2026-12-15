import RenewalQEC

/-!
# Axiom & Sorry Audit for `RenewalQEC` (All Formalized Manuscript Theorems)

Running `lake env lean Audit/RenewalQECAxiomAudit.lean` verifies that EVERY formal theorem,
lemma, proposition, and corollary in *"Temporal fault memory and the limits of local noise
calibration in quantum error correction"* depends strictly on Lean's standard logical axioms
(`propext`, `Classical.choice`, `Quot.sound`) with ZERO `sorryAx` and ZERO custom axioms.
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
#print axioms RenewalQEC.prop_S4_distance_reducing_witness_collapse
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
