# From the paper to the code

[Zenodo preprint](https://doi.org/10.5281/zenodo.25506464) · [Manuscript PDF](renewal_qec_manuscript.pdf) · [LaTeX revision 716ae6d](https://github.com/Aurelien-Pelissier/renewal-quantum-error-latex/tree/716ae6d742ca446e3d4888a2927dcb7ea997f3ab) · [Replication guide](../REPRODUCIBILITY.md) · [File digests](paper.json)

Run `python scripts/check_paper.py` in the repository root. Add `--latex PATH` for a comparison with the pinned source and its committed PDF. A new local TeX build can have different PDF metadata.

## Figures

The [figure guide](../figures/README.md) lists captions and source filenames. The PDFs are the original artwork. Use [main](../scripts/make_main_figures.py) or [supplementary](../scripts/make_supplementary_figures.py) with `--figures NUMBER` as printed. Replots go to `figures_reproduced/` and can differ in typography and layout. Figure 1 recomputes the [rational witness](../src/renewal_qec/exact.py) directly. Figure 3 uses the distance CSV for a–b, experiment 04 for c–d and experiment 05 for e–h. S11 crops a single file on pages 97 and 98.

Figure | Page | Artwork | Results and upstream scripts
---|---|---|---
1 | [3](renewal_qec_manuscript.pdf#page=3) | [fig1_witness.pdf](../figures/fig1_witness.pdf) | [exact_theory_verification](../results/exact_theory_verification.json) · [Exp. 01](../experiments/01_exact_theory_and_witness.py)
2 | [5](renewal_qec_manuscript.pdf#page=5) | [fig2_general_theory.pdf](../figures/fig2_general_theory.pdf) | [general_theory_and_calibration](../results/general_theory_and_calibration.json) · [noisy_and_correlated_theory](../results/noisy_and_correlated_theory.json) · [spatial_mechanism_transition](../results/spatial_mechanism_transition.json) · [circuit_level_robustness](../results/circuit_level_robustness.json) · [Exp. 02](../experiments/02_general_theory_and_mle.py) · [Exp. 20](../experiments/20_noisy_and_correlated_theory.py) · [Exp. 21](../experiments/21_circuit_level_robustness.py) · [Exp. 22](../experiments/22_spatial_mechanism_transition.py)
3 | [9](renewal_qec_manuscript.pdf#page=9) | [fig3_memory_hierarchy.pdf](../figures/fig3_memory_hierarchy.pdf) | [truncation_risks](../results/truncation_risks.csv) · [exact_bayes_d3_validation](../results/exact_bayes_d3_validation.json) · [memory_hierarchy_summary](../results/memory_hierarchy_summary.json) · [check_truncation](../experiments/check_truncation.py) · [Exp. 04](../experiments/04_exact_bayes_d3_surface.py) · [Exp. 05](../experiments/05_memory_hierarchy.py)
4 | [10](renewal_qec_manuscript.pdf#page=10) | [fig4_scaling_phase_diagram.pdf](../figures/fig4_scaling_phase_diagram.pdf) | [scaling_phase_diagram](../results/scaling_phase_diagram.json) · [threshold_fss_validation](../results/threshold_fss_validation.json) · [Exp. 06](../experiments/06_scaling_and_fss_thresholds.py)
5 | [13](renewal_qec_manuscript.pdf#page=13) | [fig5_decision_calibration.pdf](../figures/fig5_decision_calibration.pdf) | [adaptive_repetition](../results/adaptive_repetition.json) · [robust_adaptive_calibration](../results/robust_adaptive_calibration.json) · [adaptive_surface_code](../results/adaptive_surface_code.json) · [risk_matrix_and_info_bounds](../results/risk_matrix_and_info_bounds.json) · [Exp. 10](../experiments/10_adaptive_repetition.py) · [Exp. 11](../experiments/11_adaptive_surface_code.py) · [Exp. 15](../experiments/15_robust_adaptive_calibration.py) · [Exp. 16](../experiments/16_risk_matrix_and_info_lower_bound.py)
6 | [15](renewal_qec_manuscript.pdf#page=15) | [fig6_experimental_hardware.pdf](../figures/fig6_experimental_hardware.pdf) | [nested_cross_hardware](../results/nested_cross_hardware.json) · [rigetti_reset_intervention](../results/rigetti_reset_intervention.json) · [hardware_readout_degradation](../results/hardware_readout_degradation.json) · [hardware_geometry_selection](../results/hardware_geometry_selection.json) · [Exp. 17](../experiments/17_nested_cross_hardware.py) · [Exp. 18](../experiments/18_rigetti_reset_intervention.py) · [Exp. 23](../experiments/23_hardware_readout_degradation.py) · [Exp. 24](../experiments/24_hardware_geometry_selection.py)
S1 | [29](renewal_qec_manuscript.pdf#page=29) | [figS1_recurrence_switching.pdf](../figures/figS1_recurrence_switching.pdf) | [general_theory_and_calibration](../results/general_theory_and_calibration.json) · [Exp. 02](../experiments/02_general_theory_and_mle.py)
S2 | [46](renewal_qec_manuscript.pdf#page=46) | [figS2_css_verification.pdf](../figures/figS2_css_verification.pdf) | [validation_css_burst_bootstrap](../results/validation_css_burst_bootstrap.json) · [multilogical_css_qldpc](../results/multilogical_css_qldpc.json) · [general_theory_and_calibration](../results/general_theory_and_calibration.json) · [Exp. 03](../experiments/03_css_and_qldpc_verification.py) · [Exp. 02](../experiments/02_general_theory_and_mle.py)
S3 | [49](renewal_qec_manuscript.pdf#page=49), [50](renewal_qec_manuscript.pdf#page=50) | [figS3_noisy_and_correlated_theory.pdf](../figures/figS3_noisy_and_correlated_theory.pdf) | [noisy_and_correlated_theory](../results/noisy_and_correlated_theory.json) · [Exp. 20](../experiments/20_noisy_and_correlated_theory.py)
S4 | [51](renewal_qec_manuscript.pdf#page=51), [52](renewal_qec_manuscript.pdf#page=52) | [figS4_circuit_and_spatial_transition.pdf](../figures/figS4_circuit_and_spatial_transition.pdf) | [circuit_level_robustness](../results/circuit_level_robustness.json) · [spatial_mechanism_transition](../results/spatial_mechanism_transition.json) · [Exp. 21](../experiments/21_circuit_level_robustness.py) · [Exp. 22](../experiments/22_spatial_mechanism_transition.py)
S5 | [64](renewal_qec_manuscript.pdf#page=64) | [figS5_calibration_reliability.pdf](../figures/figS5_calibration_reliability.pdf) | [validation_css_burst_bootstrap](../results/validation_css_burst_bootstrap.json) · [general_theory_and_calibration](../results/general_theory_and_calibration.json) · [Exp. 02](../experiments/02_general_theory_and_mle.py) · [Exp. 03](../experiments/03_css_and_qldpc_verification.py)
S6 | [80](renewal_qec_manuscript.pdf#page=80) | [figS6_threshold_robustness.pdf](../figures/figS6_threshold_robustness.pdf) | [threshold_fss_validation](../results/threshold_fss_validation.json) · [Exp. 06](../experiments/06_scaling_and_fss_thresholds.py)
S7 | [81](renewal_qec_manuscript.pdf#page=81) | [figS7_geometry_and_suppression.pdf](../figures/figS7_geometry_and_suppression.pdf) | [scaling_phase_diagram](../results/scaling_phase_diagram.json) · [threshold_fss_validation](../results/threshold_fss_validation.json) · [Exp. 06](../experiments/06_scaling_and_fss_thresholds.py)
S8 | [83](renewal_qec_manuscript.pdf#page=83) | [figS8_matched_memory_models.pdf](../figures/figS8_matched_memory_models.pdf) | [expanded_replay_summary](../results/expanded_replay_summary.json) · [Exp. 07](../experiments/07_matched_replay_and_mismatch.py)
S9 | [89](renewal_qec_manuscript.pdf#page=89) | [figS9_calibration_reliability_and_robustness.pdf](../figures/figS9_calibration_reliability_and_robustness.pdf) | [adaptive_robustness](../results/adaptive_robustness.json) · [robust_adaptive_calibration](../results/robust_adaptive_calibration.json) · [Exp. 13](../experiments/13_adaptive_robustness.py) · [Exp. 15](../experiments/15_robust_adaptive_calibration.py)
S10 | [90](renewal_qec_manuscript.pdf#page=90) | [figS10_calibration_cost_and_risk_bounds.pdf](../figures/figS10_calibration_cost_and_risk_bounds.pdf) | [adaptive_repetition](../results/adaptive_repetition.json) · [risk_matrix_and_info_bounds](../results/risk_matrix_and_info_bounds.json) · [Exp. 10](../experiments/10_adaptive_repetition.py) · [Exp. 16](../experiments/16_risk_matrix_and_info_lower_bound.py)
S11 | [97](renewal_qec_manuscript.pdf#page=97), [98](renewal_qec_manuscript.pdf#page=98) | [figS11_hardware_readout_and_geometry.pdf](../figures/figS11_hardware_readout_and_geometry.pdf) | [hardware_readout_degradation](../results/hardware_readout_degradation.json) · [hardware_geometry_selection](../results/hardware_geometry_selection.json) · [Exp. 23](../experiments/23_hardware_readout_degradation.py) · [Exp. 24](../experiments/24_hardware_geometry_selection.py)
S12 | [101](renewal_qec_manuscript.pdf#page=101) | [figS12_hardware_transfer.pdf](../figures/figS12_hardware_transfer.pdf) | [hardware_joint_temporal](../results/hardware_joint_temporal.json) · [extended_hardware_summary](../results/extended_hardware_summary.json) · [hardware_transfer_summary](../results/hardware_transfer_summary.json) · [validation_css_burst_bootstrap](../results/validation_css_burst_bootstrap.json) · [Exp. 08](../experiments/08_hardware_transfer_and_bursts.py) · [Exp. 09](../experiments/09_hardware_raw_willow.py)
S13 | [102](renewal_qec_manuscript.pdf#page=102) | [figS13_cross_hardware_characterization.pdf](../figures/figS13_cross_hardware_characterization.pdf) | [cross_hardware_validation](../results/cross_hardware_validation.json) · [conditional_hardware_prediction](../results/conditional_hardware_prediction.json) · [hardware_geometry_selection](../results/hardware_geometry_selection.json) · [Exp. 14](../experiments/14_cross_hardware_benchmark.py) · [Exp. 19](../experiments/19_conditional_hardware_prediction.py) · [Exp. 24](../experiments/24_hardware_geometry_selection.py)

## Tables

The linked TeX blocks preserve the manuscript rows, captions and labels with normalized whitespace. They use the manuscript preamble. The [analysis script](../scripts/make_supplementary_tables.py) calculates separate summaries from archived data. Run it with `--tables S2 --out-dir tables --latex` or omit `--tables S2` to generate all 15. Only the numerical comparisons named below are automated.

Table | Page | Results and scripts | Scope
---|---|---|---
[1](../manuscript/tables/table_1.tex) | [21](renewal_qec_manuscript.pdf#page=21) | [Exp. 14](../experiments/14_cross_hardware_benchmark.py) | Six source DOIs. Raw device files remain at their origin.
[S1](../manuscript/tables/table_S1.tex) | [47](renewal_qec_manuscript.pdf#page=47) | [multilogical_css_qldpc](../results/multilogical_css_qldpc.json) · [Exp. 03](../experiments/03_css_and_qldpc_verification.py) | Seven named codes checked for rates, weights, counts and thresholds. Print adds a random-code aggregate. The export lists 12 canonical codes.
[S2](../manuscript/tables/table_S2.tex) | [59](renewal_qec_manuscript.pdf#page=59) | [distance_readout](../results/distance_readout.json) · [Exp. 25](../experiments/25_distance_readout.py) | All 16 code and condition rows, including all 96 policy entries, checked at printed precision.
[S3](../manuscript/tables/table_S3.tex) | [63](renewal_qec_manuscript.pdf#page=63) | [general_theory_and_calibration](../results/general_theory_and_calibration.json) · [Exp. 02](../experiments/02_general_theory_and_mle.py) | All four sample-size rows checked. The Hoeffding bound is sufficient, the Fisher values are local.
[S4](../manuscript/tables/table_S4.tex) | [77](renewal_qec_manuscript.pdf#page=77) | [exact_bayes_d3_validation](../results/exact_bayes_d3_validation.json) · [Exp. 04](../experiments/04_exact_bayes_d3_surface.py) | Checked 11 paired comparisons and three exact-only T=5 rows. The export also gives inference diagnostics.
[S5](../manuscript/tables/table_S5.tex) | [78](renewal_qec_manuscript.pdf#page=78) | [memory_hierarchy_summary](../results/memory_hierarchy_summary.json) · [Exp. 05](../experiments/05_memory_hierarchy.py) | All 12 printed rows checked at d = 3, 7, 11. Figure 3 includes the intermediate distances.
[S6](../manuscript/tables/table_S6.tex) | [79](renewal_qec_manuscript.pdf#page=79) | [threshold_fss_validation](../results/threshold_fss_validation.json) · [Exp. 06](../experiments/06_scaling_and_fss_thresholds.py) | Twelve rows checked with paired bootstrap intervals. The export adds polynomial fits.
[S7](../manuscript/tables/table_S7.tex) | [85](renewal_qec_manuscript.pdf#page=85) | [adaptive_repetition](../results/adaptive_repetition.json) · [Exp. 10](../experiments/10_adaptive_repetition.py) | All 12 rows checked, including the unknown-readout cases.
[S8](../manuscript/tables/table_S8.tex) | [86](renewal_qec_manuscript.pdf#page=86) | [adaptive_surface_code](../results/adaptive_surface_code.json) · [Exp. 11](../experiments/11_adaptive_surface_code.py) | All 19 rows checked. The d=11 shared lag-two fixed-full cost differs. See below.
[S9](../manuscript/tables/table_S9.tex) | [87](renewal_qec_manuscript.pdf#page=87) | [risk_matrix_and_info_bounds](../results/risk_matrix_and_info_bounds.json) · [witness_tolerance_check](../results/witness_tolerance_check.json) · [Exp. 16](../experiments/16_risk_matrix_and_info_lower_bound.py) · [witness_tolerance_check](../experiments/witness_tolerance_check.py) | Checked the witness at 2% tolerance, zero-information row and multi-lag bounds at 10%.
[S10](../manuscript/tables/table_S10.tex) | [87](renewal_qec_manuscript.pdf#page=87) | [risk_matrix_and_info_bounds](../results/risk_matrix_and_info_bounds.json) · [Exp. 16](../experiments/16_risk_matrix_and_info_lower_bound.py) | All eight rows checked. Median rounds use 32k at d=5 and 8k at d=7.
[S11](../manuscript/tables/table_S11.tex) | [88](renewal_qec_manuscript.pdf#page=88) | [robust_adaptive_calibration](../results/robust_adaptive_calibration.json) · [Exp. 15](../experiments/15_robust_adaptive_calibration.py) | Checked V0–V3 spurious rates and numeric V2 relative excess. The export adds fallback and gain fields.
[S12](../manuscript/tables/table_S12.tex) | [93](renewal_qec_manuscript.pdf#page=93) | [nested_cross_hardware](../results/nested_cross_hardware.json) · [Exp. 17](../experiments/17_nested_cross_hardware.py) | Checked both frozen policies, intervals and oracle for nine IBM configurations. The print table adds device aggregates.
[S13](../manuscript/tables/table_S13.tex) | [95](renewal_qec_manuscript.pdf#page=95) | [rigetti_reset_intervention](../results/rigetti_reset_intervention.json) · [Exp. 18](../experiments/18_rigetti_reset_intervention.py) | All matched rows and the mean checked. The unpaired 26-round row is separate.
[S14](../manuscript/tables/table_S14.tex) | [96](renewal_qec_manuscript.pdf#page=96) | [hardware_geometry_selection](../results/hardware_geometry_selection.json) · [Exp. 24](../experiments/24_hardware_geometry_selection.py) | The printed 10% mean contrast is 0.091 pp. The unrounded inputs give 0.090 pp. See below.
[S15](../manuscript/tables/table_S15.tex) | [99](renewal_qec_manuscript.pdf#page=99) | [validation_css_burst_bootstrap](../results/validation_css_burst_bootstrap.json) · [extended_hardware_summary](../results/extended_hardware_summary.json) · [Exp. 08](../experiments/08_hardware_transfer_and_bursts.py) | Twelve bootstrap contrasts checked for differences, intervals, p-values and z scores. The print table also gives three non-bootstrap rows.

### Table S8 fixed-full cost

For d=11, lag2_shared, the paper reports 960 rounds in the FF column. The [experiment 11 archive](../results/adaptive_surface_code.json) gives a median of 640 for `fixed_full` and 960 for `fixed_full_param_stop`. These are different stopping rules. The export consistently uses `fixed_full`. The DO median is 640 rounds in both sources. There is no median cost saving versus FF in this row using the archived results.

### Table S14 precision

At the 10% budget, subtracting the displayed IBM configuration means gives 0.427 − 0.336 = 0.091 percentage points. The difference using full precision is 0.09030493586446815 pp, which rounds to 0.090. The printed note specifies unrounded inputs. The reference table preserves the printed value and the analysis export uses full precision. The sign and the individual intervals are unaffected.

## Mathematical results

The [Lean coverage map](../lean/MANUSCRIPT.md) lists all contributing declarations, hypotheses and limits of each proof. Below, the first declaration is an entry point. The Lean proofs address the mathematical statements, not empirical estimates, model fit or simulation code.

Use source labels for stable references. The former distance supplement F is now B. Distance.S9, S5, S10, S11 and S12 correspond respectively to Theorem S5, Proposition S2 and Theorems S6–S8. Earlier supplements B–E are now C–F. The former Theorems S5–S8 are now S9–S12 and former Propositions S2–S4 are now S3–S5. Some Lean names and historical comments retain the earlier numbering.

Statement | Page | TeX label | Lean entry under RenewalQEC
---|---|---|---
Theorem 1 | [4](renewal_qec_manuscript.pdf#page=4) | `thm:general_d` | `horizon_k_theorem1_waitingTimeLaws`
Theorem 2 | [4](renewal_qec_manuscript.pdf#page=4) | `thm:css_universal` | `CSSCode.exists_witnessPartition`
Theorem 3 | [7](renewal_qec_manuscript.pdf#page=7) | `thm:distance_separation` | `Distance.distance_separation`
Lemma S1 | [27](renewal_qec_manuscript.pdf#page=27) | `lem:common_minimax` | `minimax_single_record_two_law`
Corollary S1 | [28](renewal_qec_manuscript.pdf#page=28) | `cor:minimax_regret` | `witnessLaws_two_round_identical`
Theorem S1 | [28](renewal_qec_manuscript.pdf#page=28) | `thm:switch` | `existsUnique_two_round_switch_threshold`
Corollary S2 | [34](renewal_qec_manuscript.pdf#page=34) | `cor:css_relative_risk` | `css_bayesRisk_le_union`
Theorem S2 | [35](renewal_qec_manuscript.pdf#page=35) | `thm:supp_noisy_css` | `noisy_k_round_indistinguishability`
Corollary S3 | [37](renewal_qec_manuscript.pdf#page=37) | `cor:supp_joint_scaling_dichotomy` | `corollary_S3_universal_scaling`
Theorem S3 | [38](renewal_qec_manuscript.pdf#page=38) | `thm:supp_terminal_readout` | `noisyTerm_k_round_indistinguishability`
Theorem S4 | [40](renewal_qec_manuscript.pdf#page=40) | `thm:supp_spatial_corr` | `combined_k_round_indistinguishability`
Proposition S1 | [42](renewal_qec_manuscript.pdf#page=42) | `prop:supp_linear_pairs` | `prop_S4_distance_preserving_pairs`
Theorem S5 | [53](renewal_qec_manuscript.pdf#page=53) | `thm:distance_count` | `Distance.waiting_source`
Proposition S2 | [54](renewal_qec_manuscript.pdf#page=54) | `prop:distance_css` | `Distance.S5`
Theorem S6 | [55](renewal_qec_manuscript.pdf#page=55) | `thm:distance_exponent` | `Distance.S10`
Theorem S7 | [57](renewal_qec_manuscript.pdf#page=57) | `thm:noisy_compare` | `Distance.S11`
Theorem S8 | [57](renewal_qec_manuscript.pdf#page=57) | `thm:noisy_gap` | `Distance.S12`
Proposition S3 | [61](renewal_qec_manuscript.pdf#page=61) | `prop:identification` | `prop_identification`
Proposition S4 | [61](renewal_qec_manuscript.pdf#page=61) | `prop:noisy_readout` | `prop_noisy_readout_cancellation`
Theorem S9 | [65](renewal_qec_manuscript.pdf#page=65) | `thm:supp_interval` | `isCompact_feasibleSet`
Theorem S10 | [65](renewal_qec_manuscript.pdf#page=65) | `thm:supp_sequential_cert` | `Sequential.Run.test_ratio`
Theorem S11 | [67](renewal_qec_manuscript.pdf#page=67) | `thm:supp_cost_lb` | `Sequential.S7`
Theorem S12 | [67](renewal_qec_manuscript.pdf#page=67) | `thm:supp_uncertain_risk` | `Sequential.Run.S8_paired`
Proposition S5 | [68](renewal_qec_manuscript.pdf#page=68) | `prop:supp_ref_guard` | `prop_S4_reference_disagreement_bound`

## Equations

Equation | Page | TeX label
---|---|---
1 | [3](renewal_qec_manuscript.pdf#page=3) | `eq:rev_three_round_witness_weights`
2 | [4](renewal_qec_manuscript.pdf#page=4) | `eq:horizon_k_minimax`
3 | [4](renewal_qec_manuscript.pdf#page=4) | `eq:css_threshold`
4 | [5](renewal_qec_manuscript.pdf#page=5) | `eq:css_relative_risk_main`
5 | [6](renewal_qec_manuscript.pdf#page=6) | `eq:main_joint_noise_scaling`
6 | [8](renewal_qec_manuscript.pdf#page=8) | `eq:rev_truncation_regret`
7 | [11](renewal_qec_manuscript.pdf#page=11) | `eq:main_decision_regret`
8 | [11](renewal_qec_manuscript.pdf#page=11) | `eq:main_stop`
9 | [11](renewal_qec_manuscript.pdf#page=11) | `eq:main_cost_bound`
S1 | [28](renewal_qec_manuscript.pdf#page=28) | `eq:common_minimax`
S2 | [28](renewal_qec_manuscript.pdf#page=28) | `eq:minimax_floor`
S3 | [28](renewal_qec_manuscript.pdf#page=28) | `eq:cubic_switch`
S14 | [34](renewal_qec_manuscript.pdf#page=34) | `eq:css_absolute_risk`
S15 | [34](renewal_qec_manuscript.pdf#page=34) | `eq:css_relative_risk_bound`
S16 | [34](renewal_qec_manuscript.pdf#page=34) | `eq:common_terminal_risk`
S17 | [35](renewal_qec_manuscript.pdf#page=35) | `eq:supp_phenom_syndrome`
S18 | [35](renewal_qec_manuscript.pdf#page=35) | `eq:supp_noisy_witness_rec`
S19 | [35](renewal_qec_manuscript.pdf#page=35) | `eq:supp_mu_min`
S20 | [35](renewal_qec_manuscript.pdf#page=35) | `eq:supp_Q_ro`
S21 | [36](renewal_qec_manuscript.pdf#page=36) | `eq:supp_kappa_subcrit`
S22 | [36](renewal_qec_manuscript.pdf#page=36) | `eq:supp_noisy_leading`
S23 | [36](renewal_qec_manuscript.pdf#page=36) | `eq:supp_noisy_rel_minimax`
S24 | [37](renewal_qec_manuscript.pdf#page=37) | `eq:supp_term_bayes_ub`
S25 | [37](renewal_qec_manuscript.pdf#page=37) | `eq:supp_fixed_q_zero`
S26 | [38](renewal_qec_manuscript.pdf#page=38) | `eq:supp_term_witness_rec`
S27 | [38](renewal_qec_manuscript.pdf#page=38) | `eq:supp_term_leading`
S28 | [38](renewal_qec_manuscript.pdf#page=38) | `eq:supp_term_boundary_signs`
S29 | [38](renewal_qec_manuscript.pdf#page=38) | `eq:supp_term_data_bayes_ub`
S30 | [39](renewal_qec_manuscript.pdf#page=39) | `eq:supp_term_data_rel_minimax`
S31 | [39](renewal_qec_manuscript.pdf#page=39) | `eq:supp_bg_superposition`
S32 | [39](renewal_qec_manuscript.pdf#page=39) | `eq:supp_bg_critical`
S33 | [40](renewal_qec_manuscript.pdf#page=40) | `eq:supp_corr_polys`
S34 | [40](renewal_qec_manuscript.pdf#page=40) | `eq:supp_deadtime_exclusivity`
S35 | [40](renewal_qec_manuscript.pdf#page=40) | `eq:supp_corr_limits`
S36 | [41](renewal_qec_manuscript.pdf#page=41) | `eq:supp_rep5_quad_invariance`
S37 | [42](renewal_qec_manuscript.pdf#page=42) | `eq:supp_linear_pair_window`
S38 | [42](renewal_qec_manuscript.pdf#page=42) | `eq:supp_linear_pair_order_p`
S39 | [42](renewal_qec_manuscript.pdf#page=42) | `eq:supp_linear_pair_rel_minimax`
S40 | [61](renewal_qec_manuscript.pdf#page=61) | `eq:parity_moments`
S41 | [61](renewal_qec_manuscript.pdf#page=61) | `eq:moment_inversion`
S42 | [61](renewal_qec_manuscript.pdf#page=61) | `eq:supp_inclusion_exclusion`
S43 | [62](renewal_qec_manuscript.pdf#page=62) | `eq:noisy_cancellation`
S44 | [62](renewal_qec_manuscript.pdf#page=62) | `eq:supp_renewal_cone`
S45 | [65](renewal_qec_manuscript.pdf#page=65) | `eq:supp_eprocess`
S46 | [66](renewal_qec_manuscript.pdf#page=66) | `eq:supp_conf_set`
S47 | [66](renewal_qec_manuscript.pdf#page=66) | `eq:supp_risk_bound`
S48 | [67](renewal_qec_manuscript.pdf#page=67) | `eq:supp_cost_lb`
S49 | [67](renewal_qec_manuscript.pdf#page=67) | `eq:supp_uncertain_risk_bound`
S50 | [68](renewal_qec_manuscript.pdf#page=68) | `eq:supp_alpha_total`
S51 | [68](renewal_qec_manuscript.pdf#page=68) | `eq:supp_ref_disagreement`
S52 | [71](renewal_qec_manuscript.pdf#page=71) | `eq:supp_posterior_decoder`
S53 | [72](renewal_qec_manuscript.pdf#page=72) | `eq:supp_expected_regret`
S54 | [72](renewal_qec_manuscript.pdf#page=72) | `eq:supp_cost_model`
S55 | [72](renewal_qec_manuscript.pdf#page=72) | `eq:supp_acquisition`
S56 | [94](renewal_qec_manuscript.pdf#page=94) | `eq:supp_delta_reset`
