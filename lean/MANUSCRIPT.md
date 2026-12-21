# Manuscript coverage

This index tracks the [LaTeX source at 34331a3](https://github.com/Aurelien-Pelissier/renewal-quantum-error-latex/tree/34331a371ab058a03533dc44b3c4fe2241761f93). The [proof map](README.md) describes the mathematical models. The label is the stable identifier because some Lean names predate the journal numbering. Each proof name below omits the namespace `RenewalQEC.`.

Run `python scripts/check_manuscript.py` here to check the index against the axiom ledger. Pass the LaTeX checkout as an argument to check the inventory of theorem environments, equation labels and source hashes. The script checks names and source drift. Comparing the meaning of the statements with their Lean types requires mathematical review.

## Numbered mathematical results

| Source label | Reference | Audited declarations | Coverage |
| --- | --- | --- | --- |
| thm:general_d | Theorem 1 | horizon_k_theorem1_waitingTimeLaws horizon_k_indistinguishable horizon_bayesRisk_asymptotics horizon_k_minimax_relative_risk horizon_exists_minimax_decoder | Arbitrary calibration horizon on the three-site model. |
| thm:css_universal | Theorem 2 | CSSCode.exists_witnessPartition cssWitnessMass_uniform_expansion css_universal_crossing css_universal_reversal | Crossing and reversal proved. The proof in A.3 needs the corrected compact-interval estimate below. |
| lem:common_minimax | Lemma S1 | minimax_single_record_two_law lemma_S1_asymptotic_relative_risk | Randomized rules, single-record floor and relative limit. |
| cor:minimax_regret | Corollary S1 | witnessLaws_two_round_identical witnessLaws_allZero_exact_values three_round_minimax_regret_floor | Exact rational three-round floor. |
| thm:switch | Theorem S1 | existsUnique_two_round_switch_threshold two_round_switch_sign_regime switchThreshold_small_p_asymptotic switchThreshold_half_distance_tendsto theorem_S1_waitingTimeLaw_realization splitBurstThreshold_tendsto table_S1_exact_rational_examples | Thresholds, realizations and examples. |
| cor:css_relative_risk | Corollary S2 | css_bayesRisk_le_union css_bayesRisk_pos css_relative_risk_waitingTimeLaws | Finite-code lower bound and attainment. |
| thm:supp_noisy_css | Theorem S2 | noisy_k_round_indistinguishability muMin_ge_one existsUnique_noisy_crossing noisy_witness_leading_limit noisy_terminal_bayesRisk_le_union theorem_S6_noisy_relative_minimax | Independent intermediate check flips with ideal boundaries. |
| cor:supp_joint_scaling_dichotomy | Corollary S3 | corollary_S3_universal_scaling corollary_S3_supercritical_witness_disappearance corollary_S3_fixed_q_global_disappearance | Separate hypotheses for each of the three regimes. |
| thm:supp_terminal_readout | Theorem S3 | noisyTerm_k_round_indistinguishability term_muMin_barrier term_lead_class_separation term_boundary_signs term_witness_leading_limit term_bayesRisk_le_union theorem_S7_terminal_readout_relative_minimax | Terminal data flips and intermediate readout. |
| thm:supp_spatial_corr | Theorem S4 | combined_k_round_indistinguishability deadtime_exclusivity_ineq combined_witness_leading_limit theorem_S8_weak_or_d3_invariance theorem_S8_d5_lambdaR_survival rep5_quadratic_exact_invariance theorem_S8_combined_relative_minimax | Common spatial background with the specified rate bounds. |
| prop:supp_linear_pairs | Proposition S1 | prop_S4_distance_preserving_pairs linearPairs_collapse_rate prop_S4_distance_reducing_order_p_counterexample Distance.LinearPair.bayes_limits Distance.LinearPair.pair_limit Methods.PairFloors.single Methods.PairFloors.both | Both boundary records. See the leading-coefficient qualification below. |
| prop:identification | Proposition S2 | prop_identification prop_identification_unique sum_wordProb_filter_subset witnessLaws_lag2_moments | Independent stationary sites and overlapping checks. |
| prop:noisy_readout | Proposition S3 | prop_noisy_readout_cancellation prop_noisy_readout_unique forwardMoments_eq_noisyMoments | Identifiable regime with independent classical readout. |
| thm:supp_interval | Theorem S5 | isCompact_feasibleSet certBounds_attained finite_sample_certified_decision_interval finite_sample_certified_waitingTimeLaw finite_sample_certified_noisy_margin | True parameters and all decision margins on one coverage event. |
| thm:supp_sequential_cert | Theorem S6 | Sequential.Run.test_ratio Sequential.Run.S6_coverage Sequential.Run.S6_stopping | Countable observation alphabet and a finite candidate family. |
| thm:supp_cost_lb | Theorem S7 | Sequential.S7 Sequential.impossible_zero Sequential.Tape.no_false_positive Sequential.S7_zero | Discrete kernels, common policy and private random tape. Zero error and abstention below one are impossible at finite expected counts. |
| thm:supp_uncertain_risk | Theorem S8 | Sequential.Run.S8_paired Sequential.Run.S8_marginal Sequential.Run.paired_counts Sequential.Run.marginal_counts | Joint-event results and separately preselected binomial constructions. |
| prop:supp_ref_guard | Proposition S4 | prop_S4_reference_disagreement_bound Sequential.Counts.iid Sequential.S4_deployment | Frozen decoders with independent validation shots. |
| thm:distance_count | Theorem S9 | Distance.waiting_source Distance.S9 Distance.penalty_equivalent Distance.enduring_disagreement | Odd distances, including distance three, and the large-distance equivalent. |
| prop:distance_css | Proposition S5 | Distance.S5 Distance.checkerboard_injective Distance.patch_rate Distance.sparse_patch | Requires the record and logical-support properties in Geometry. |
| thm:distance_exponent | Theorem S10 | Distance.S10 Distance.exact_B_log_ratio | Full-sequence root limits and equality condition. |
| thm:noisy_compare | Theorem S11 | Distance.S11 Distance.four_state_convergence | Transfer bound and concrete cross-law convergence at readout up to 0.0001. |
| thm:noisy_gap | Theorem S12 | Distance.S12 Distance.Numerical.S12_explicit | Eventual positive lower bound, including the stated illustrative interval. |

## Additional results and equation labels

The second column gives the source location or interpretation. The third lists proof entry points. An equation defining a procedure or statistic can have no proof obligation, marked with a dash. The label column groups equations with shared proof dependencies.

| Source labels or anchor | Topic | Audited declarations | Coverage |
| --- | --- | --- | --- |
| eq:rev_three_round_witness_weights eq:minimax_floor | Minimal witness | three_round_allZero_weights three_round_minimax_regret_floor | Exact weights and lower bound. |
| eq:horizon_k_minimax | Horizon | horizon_k_minimax_relative_risk | Arbitrary K. |
| eq:css_threshold | CSS crossing | css_universal_crossing | Full support multiplicities. |
| eq:css_relative_risk_main eq:css_absolute_risk eq:css_relative_risk_bound | CSS excess risk | css_relative_risk_corollary css_exists_minimax_decoders | Fixed code. |
| eq:main_joint_noise_scaling eq:supp_kappa_subcrit eq:supp_noisy_leading eq:supp_noisy_rel_minimax | Noisy scaling | noisy_witness_leading_limit theorem_S6_noisy_relative_minimax | Independent readout. |
| eq:rev_truncation_regret | Truncation | truncation_regret_nonneg truncation_regret_pos_iff | Optimality and strict regret. |
| eq:main_decision_regret eq:supp_posterior_decoder eq:supp_expected_regret | Mixture | exists_bayesOptimal_decoder expected_bayes_regret_identity_nonneg Methods.Acquisition.zero_iff Methods.Acquisition.filter_disagreement | Jensen gap for finite laws. |
| eq:main_stop eq:supp_eprocess eq:supp_conf_set eq:supp_risk_bound | Anytime | Sequential.Run.test_ratio Sequential.Run.S6_stopping | Correct likelihood on observed prefixes. |
| eq:main_cost_bound eq:supp_cost_lb | Sequential cost | Sequential.S7 | See theorem assumptions above. |
| eq:common_minimax | Tradeoff | max_linear_tradeoff_ge max_linear_tradeoff_eq minimax_single_record_two_law | Single record. |
| eq:cubic_switch | Switching | repeated_syndrome_exact_weights existsUnique_two_round_switch_threshold | Odd distance. |
| eq:common_terminal_risk eq:supp_term_bayes_ub | Terminal union | noisy_terminal_bayesRisk_le_union | Renewal application with ideal terminal syndrome. |
| eq:supp_phenom_syndrome eq:supp_noisy_witness_rec eq:supp_mu_min eq:supp_Q_ro | Noise definitions | muMin_ge_one Q_ro_zero_pos noisy_witness_leading_limit | Definitions used in Theorem S2. |
| eq:supp_fixed_q_zero | Fixed readout | corollary_S3_fixed_q_global_disappearance | Stated even-stabilizer setting. |
| eq:supp_term_witness_rec eq:supp_term_leading eq:supp_term_boundary_signs eq:supp_term_data_bayes_ub eq:supp_term_data_rel_minimax | Terminal data | term_witness_leading_limit term_boundary_signs term_bayesRisk_le_union theorem_S7_terminal_readout_relative_minimax | Destructive readout. |
| eq:supp_bg_superposition eq:supp_bg_critical eq:supp_corr_polys eq:supp_corr_limits | Spatial background | combined_k_round_indistinguishability combined_witness_leading_limit | Common channel. |
| eq:supp_deadtime_exclusivity eq:supp_rep5_quad_invariance | Spatial special cases | deadtime_exclusivity_ineq rep5_quadratic_exact_invariance | Five-site threshold. |
| eq:supp_linear_pair_window eq:supp_linear_pair_order_p eq:supp_linear_pair_rel_minimax | Pair obstruction | linearPairs_end_masses Methods.Reversal.class_masses Methods.Reversal.both_masses Methods.Reversal.twice linearPairs_two_record_bound Distance.LinearPair.pair_limit | Combining the two boundary increments doubles the general relative lower bound. |
| eq:parity_moments eq:moment_inversion eq:supp_inclusion_exclusion eq:noisy_cancellation | Identification | prop_identification prop_noisy_readout_cancellation wordProb_eq_exactRenewalSetPMF | Finite words and moment inversion. |
| eq:supp_renewal_cone | Admissibility | admissible_three_round_cone_iff non_admissible_counterexample wordProb_three | Three rounds. |
| eq:supp_uncertain_risk_bound eq:supp_alpha_total | Estimated risks | Sequential.Run.S8_paired Sequential.Run.S8_marginal | Both error budgets. |
| eq:supp_ref_disagreement | Validation | Sequential.S4_deployment | Exact upper tail inversion. |
| eq:supp_cost_model eq:supp_acquisition | Acquisition | Methods.Acquisition.unchanged Methods.Acquisition.no_gain Methods.Acquisition.batch_zero Methods.Acquisition.gain_identity Methods.Acquisition.decision_value Methods.Acquisition.best_action | A finite batch has positive gain exactly when some record has no common optimal class across its possible posterior tables. Costs are supplied positive numbers. |
| eq:supp_delta_reset | Empirical definition | - | Difference of measured gains. |
| A.3 | Compact-interval correction | rep5_leading_pairs Methods.CompactCSS.peak_expansion Methods.CompactCSS.corrected Methods.CompactCSS.counts Methods.CompactCSS.endpoint_test Methods.CompactCSS.peak_limit Methods.CompactCSS.refutation | Original estimate refuted on the five-site repetition code. Corrected estimate proved for arbitrary admissible CSS codes. |
| A.6 | Finite-rate qualification | Methods.PairFloors.advantage_deriv Methods.PairFloors.below_single Methods.PairFloors.below_both | For K = 2, q = √p, a common randomized rule beats the literal per-record and combined boundary floors for all sufficiently small positive p. |
| A.6 | Global absolute minimax excess | Methods.PairFloors.absolute_limit Methods.PairFloors.below_global Methods.PairFloors.strict_minimax | Exact leading coefficient 1/3 for all fixed K ≥ 2. The full-table optimum approaches it strictly from below along K = 2, q = √p. |
| A.7 | Proportional plateau | Distance.Plateau.all_records Distance.Plateau.group_counts Distance.Plateau.proportional_plateau | All 64 records for c ≥ 1. The next row refines the 12 collisions. |
| A.7 | Readout-assisted collisions I–III | Distance.Plateau.partition Distance.Plateau.both_classes Distance.Plateau.collision_table Distance.Plateau.first_reversal | Four records in each family. All six individual losing-class coefficients for every fixed nonnegative c. Family I reverses strictly for 1/4 < c < 1. |
| B.2 | Constrained likelihood | Methods.Fit.tangent Methods.Fit.MetricData.unique_min Methods.Fit.MetricData.stability Methods.Fit.score_clt Methods.Fit.iid_fit Methods.Fit.projected_atom Methods.Fit.active_iff Methods.Fit.active_limit | Exact positive tangent cone at both laws. General projection and transfer lemmas. The exact likelihood satisfies the required sign condition as shown below. |
| B.2 | Ideal endpoints and Fisher information | Methods.Fit.sum_classes Methods.Fit.normalized Methods.Fit.smooth_cell Methods.Fit.positive Methods.Fit.identities Methods.Fit.recover Methods.Fit.injective_derivative Methods.Fit.definite Methods.Fit.invertible Methods.Fit.inverse_covariance Methods.Fit.local_variance Methods.Fit.three_round_fit | Exact information and covariance for 64 records at both sources. The following row discharges the local fit conditions. |
| B.2 | Exact constrained estimator | Methods.Fit.uniform_expansion Methods.Fit.table_bound Methods.Fit.localization Methods.Fit.attained Methods.Fit.optimal_close Methods.Fit.observed_eq Methods.Fit.fluctuation_score Methods.Fit.Shots.tight Methods.Fit.Shots.attainment Methods.Fit.Shots.approximation Methods.Fit.gaussian_law Methods.Fit.Shots.constrained Methods.Fit.Shots.boundary_mle | Global maximum likelihood with probability tending to one. Weak convergence to the Fisher projection of a centered Gaussian with covariance equal to the inverse information. The limit has an atom of mass one half in the immediate-return coordinate. |
| B.2 | Exact zeros | Methods.Fit.interior_score Methods.Fit.residual_path Methods.Fit.sign_control Methods.Fit.Shots.sign_approx Methods.Fit.Shots.hit_limit | The probability of an exact zero immediate-return estimate tends to 1/2 for every fixed choice of a global maximizer when one exists. |
| B.1–3 | Numerical calibration | witnessLaws_noisy_margins_exact noiseless_hoeffding_budget_22112 Sequential.NoisyBox.noisy_budget | Independent proofs of both sufficient sample sizes. |
| C.1 | Capped renewal and stationary projection | Methods.Age.exact_mixture Methods.Age.pair_marginals Methods.Age.pair_nonneg Methods.Markov.preserves | Exact finite-word contraction and stationary block laws. |
| C.4 | Cross-decoding matrix | Methods.Acquisition.library_identity Methods.Acquisition.library_optimum Methods.Acquisition.library_gain | Finite-library posterior optimizer and exact value criterion, relative to the best library member. |
| C.2/C.4 | Binary near ties | Methods.LP.symmetric_optimal Methods.LP.posterior_optimal Methods.LP.tolerance_bound Methods.LP.numerical_tie | With exact normalized inputs, splitting relative ties at 10⁻¹³ adds at most 5×10⁻¹⁴ absolute risk under the same law. |
| C.3 | Temporal inference | Methods.Trellis.backward_eq Methods.Trellis.cut Methods.Trellis.bridge Methods.Trellis.compressed Methods.Trellis.baseline Methods.Trellis.path_message Methods.Trellis.rescale Methods.Trellis.independent_input Methods.Trellis.cavity | Finite lifted trellises in exact arithmetic, positive baseline symbol mass and normalizers. Input clipping and numerical fallback excluded. |
| C.4 | One-shot stopping | Methods.Acquisition.example_valid Methods.Acquisition.two_shots | A single calibration shot has zero gain in this example. Two conditionally independent shots have gain 1/16. |
| C.2 | Binary minimax program | Methods.LP.optimal Methods.LP.subset_bound Methods.LP.nonadditive | Both global oracle risks positive. |
| E.1 | Microscopic parity | spitz_parity_inversion | Three independent binary mechanisms. |
| F.2–3 | Logarithmic expansions | Distance.Expansion.log_coefficient Distance.Expansion.log_remainder Distance.Expansion.ratio_quadratic Distance.Expansion.ratio_remainder | The p^(3/2) coefficient for the negative log affinity is −w√(3w)/2. |
| F.2 | Uniform repetition estimate | Distance.uniform_bound Distance.uniform_convergence Distance.joint_penalty Distance.Law.mix_damage Distance.Law.damage_sum Distance.average_bound Distance.average_uniform | Both inequalities hold for the manuscript’s equal-prior rule and hence for minimax. |
| F.3 | Joint and iterated limits | Distance.joint_equivalent Distance.joint_crossover Distance.fixed_ratio Distance.low_first Distance.odd_distance_first | Positive rates tending to zero at arbitrary speed. |
| F.4 | Explicit noisy test | Distance.Numerical.sampling_base Distance.Numerical.moment Distance.Numerical.moment_test Distance.Numerical.exponent_test | Exact real inequalities. |
| A.7/F.5 | Mixture versus minimax | Distance.Plateau.average_limit Distance.Plateau.average_strict | For every fixed c ≥ 1, equal-prior worst-case relative excess tends to 5/18 and minimax excess to 10/71. |
| C.2/F.5 | Detector signatures | Distance.categorical_factor Distance.exact_transform Distance.average_optimal Distance.risk_from_numerators Distance.selector_excess | Algebra for supplied categorical probabilities and binary signatures. |
| F.5 | Labelled record count | Methods.AuditF.histogram_count Methods.AuditF.same_record Methods.AuditF.free Methods.AuditF.record_count Methods.AuditF.orbit_records Methods.AuditF.overlap_iff | The exact clean observation on boundary histories of odd length. Each distinct count orbit gives a disjoint set of records. |
| F.5 | Fractional tradeoff | Methods.AuditF.sorted_plan Methods.AuditF.crossing_value Methods.AuditF.best Methods.AuditF.realized Methods.AuditF.lower Methods.AuditF.sorted_optimal Methods.AuditF.sorted_exists Methods.AuditF.no_conflict Methods.AuditF.compress Methods.AuditF.grouped_optimal | Positive oracle risks, strict disagreements and arbitrary tied priorities. Grouped version assumes proportional margins. |

## Scope and open checks

- In the [proof of Theorem 2, line 862](https://github.com/Aurelien-Pelissier/renewal-quantum-error-latex/blob/34331a371ab058a03533dc44b3c4fe2241761f93/main.tex#L862), the leading constant is too large. For distance five, both multiplicities are one and the threshold is 1/2. At ε = 0.1 and v = 0.9 the limiting maximum is 0.009, strictly below 0.0729. No fixed O(p) allowance closes this gap. With A and B the two multiplicities, use ε^m AB/(A+B) − Mp instead. This is eventually positive and suffices for the crossing proof.

- In the three-site example of Proposition S1(iii), interpret the two absolute floors as leading coefficients. For every constant strictly below 1/6 for a single record or 1/3 for both, the corresponding multiple of p is an eventual absolute floor uniformly over all randomized rules. The literal per-record and global inequalities fail even arbitrarily close to zero. For the global absolute minimax excess the precise replacement is p/3 + o(p).
- B.2 uses iid observed records, the two specified sources and positive model probabilities. Full empirical support and existence of a global maximizer hold with probability tending to one. Finite-difference efficiency estimates and the numerical optimizer are outside this proof.
- The source uses probability masses. The sequential results cover discrete observations. They do not extend to arbitrary continuous observation densities by this proof.
- Circuit extraction, graph fitting, run times, numerical precision, simulation and hardware outcomes are empirical or implementation claims. They are not certified by a theorem over abstract tables. See [the reproduction guide](../REPRODUCIBILITY.md).
