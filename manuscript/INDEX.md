# From the paper to the code

[Zenodo preprint](https://doi.org/10.5281/zenodo.25506464) · [Manuscript PDF](renewal_qec_manuscript.pdf) · [LaTeX revision 1f51a05](https://github.com/Aurelien-Pelissier/renewal-quantum-error-latex/tree/1f51a0538f310233ffa85db6169e5cbb5a808abd) · [Replication guide](../REPRODUCIBILITY.md) · [File digests](paper.json)

Run `python scripts/check_paper.py` in the repository root. Add `--latex PATH` for a comparison with the pinned source, tables and artwork. The bundled PDF is compiled from that source.

## Figures

The [figure guide](../figures/README.md) lists captions and source filenames. The PDFs are the original artwork. Use [main](../scripts/make_main_figures.py) or [supplementary](../scripts/make_supplementary_figures.py) with `--figures NUMBER` as printed. Replots go to `figures_reproduced/` and can differ in typography and layout.

Figure | Page | Artwork | Results and upstream scripts
---|---|---|---
1 | [3](renewal_qec_manuscript.pdf#page=3) | [fig1_witness.pdf](../figures/fig1_witness.pdf) | [make_main_figures](../scripts/make_main_figures.py) · [plot_calibration_limits](../scripts/plot_calibration_limits.py) · [general_theory_and_calibration](../results/general_theory_and_calibration.json) · [Exp. 01](../experiments/01_exact_theory_and_witness.py) · [Exp. 02](../experiments/02_general_theory_and_mle.py)
2 | [5](renewal_qec_manuscript.pdf#page=5) | [fig2_general_theory.pdf](../figures/fig2_general_theory.pdf) | [make_main_figures](../scripts/make_main_figures.py) · [plot_calibration_limits](../scripts/plot_calibration_limits.py) · [burst_results](../results/burst_results.csv) · [noisy_and_correlated_theory](../results/noisy_and_correlated_theory.json) · [spatial_mechanism_transition](../results/spatial_mechanism_transition.json) · [circuit_level_robustness](../results/circuit_level_robustness.json) · [burst_control](../experiments/burst_control.py) · [Exp. 20](../experiments/20_noisy_and_correlated_theory.py) · [Exp. 21](../experiments/21_circuit_level_robustness.py) · [Exp. 22](../experiments/22_spatial_mechanism_transition.py)
3 | [8](renewal_qec_manuscript.pdf#page=8) | [fig3_memory_hierarchy.pdf](../figures/fig3_memory_hierarchy.pdf) | [make_main_figures](../scripts/make_main_figures.py) · [plot_theorem3](../scripts/plot_theorem3.py) · [interval](../results/theorem3/interval.csv) · [budgets](../results/theorem3/budgets.csv) · [pairs](../results/theorem3/pairs.csv) · [truncation_risks](../results/truncation_risks.csv) · [memory_hierarchy_summary](../results/memory_hierarchy_summary.json) · [interval](../experiments/theorem3/interval.py) · [budgets](../experiments/theorem3/budgets.py) · [check_truncation](../experiments/check_truncation.py) · [Exp. 05](../experiments/05_memory_hierarchy.py)
4 | [11](renewal_qec_manuscript.pdf#page=11) | [fig4_scaling_phase_diagram.pdf](../figures/fig4_scaling_phase_diagram.pdf) | [make_main_figures](../scripts/make_main_figures.py) · [scaling_phase_diagram](../results/scaling_phase_diagram.json) · [threshold_fss_validation](../results/threshold_fss_validation.json) · [Exp. 06](../experiments/06_scaling_and_fss_thresholds.py)
5 | [12](renewal_qec_manuscript.pdf#page=12) | [fig5_decision_calibration.pdf](../figures/fig5_decision_calibration.pdf) | [make_main_figures](../scripts/make_main_figures.py) · [adaptive_repetition](../results/adaptive_repetition.json) · [robust_adaptive_calibration](../results/robust_adaptive_calibration.json) · [adaptive_surface_code](../results/adaptive_surface_code.json) · [risk_matrix_and_info_bounds](../results/risk_matrix_and_info_bounds.json) · [Exp. 10](../experiments/10_adaptive_repetition.py) · [Exp. 11](../experiments/11_adaptive_surface_code.py) · [Exp. 15](../experiments/15_robust_adaptive_calibration.py) · [Exp. 16](../experiments/16_risk_matrix_and_info_lower_bound.py)
6 | [14](renewal_qec_manuscript.pdf#page=14) | [fig6_experimental_hardware.pdf](../figures/fig6_experimental_hardware.pdf) | [make_main_figures](../scripts/make_main_figures.py) · [nested_cross_hardware](../results/nested_cross_hardware.json) · [rigetti_reset_intervention](../results/rigetti_reset_intervention.json) · [hardware_readout_degradation](../results/hardware_readout_degradation.json) · [hardware_geometry_selection](../results/hardware_geometry_selection.json) · [ibm_transfer](../results/ibm_transfer/ibm_transfer.json) · [Exp. 17](../experiments/17_nested_cross_hardware.py) · [Exp. 18](../experiments/18_rigetti_reset_intervention.py) · [Exp. 23](../experiments/23_hardware_readout_degradation.py) · [Exp. 24](../experiments/24_hardware_geometry_selection.py) · [ibm_transfer](../experiments/ibm_transfer.py)
S1 | [29](renewal_qec_manuscript.pdf#page=29) | [figS1_recurrence_switching.pdf](../figures/figS1_recurrence_switching.pdf) | [make_supplementary_figures](../scripts/make_supplementary_figures.py) · [general_theory_and_calibration](../results/general_theory_and_calibration.json) · [Exp. 02](../experiments/02_general_theory_and_mle.py)
S2 | [45](renewal_qec_manuscript.pdf#page=45) | [figS2_css_verification.pdf](../figures/figS2_css_verification.pdf) | [make_supplementary_figures](../scripts/make_supplementary_figures.py) · [validation_css_burst_bootstrap](../results/validation_css_burst_bootstrap.json) · [multilogical_css_qldpc](../results/multilogical_css_qldpc.json) · [general_theory_and_calibration](../results/general_theory_and_calibration.json) · [Exp. 03](../experiments/03_css_and_qldpc_verification.py) · [Exp. 02](../experiments/02_general_theory_and_mle.py)
S3 | [47](renewal_qec_manuscript.pdf#page=47) | [figS3_noisy_and_correlated_theory.pdf](../figures/figS3_noisy_and_correlated_theory.pdf) | [make_supplementary_figures](../scripts/make_supplementary_figures.py) · [noisy_and_correlated_theory](../results/noisy_and_correlated_theory.json) · [Exp. 20](../experiments/20_noisy_and_correlated_theory.py)
S4 | [48](renewal_qec_manuscript.pdf#page=48) | [figS4_circuit_and_spatial_transition.pdf](../figures/figS4_circuit_and_spatial_transition.pdf) | [make_supplementary_figures](../scripts/make_supplementary_figures.py) · [circuit_level_robustness](../results/circuit_level_robustness.json) · [spatial_mechanism_transition](../results/spatial_mechanism_transition.json) · [Exp. 21](../experiments/21_circuit_level_robustness.py) · [Exp. 22](../experiments/22_spatial_mechanism_transition.py)
S5 | [66](renewal_qec_manuscript.pdf#page=66) | [figS5_uniform_controls.pdf](../figures/figS5_uniform_controls.pdf) | [make_supplementary_figures](../scripts/make_supplementary_figures.py) · [plot_theorem3](../scripts/plot_theorem3.py) · [interval](../results/theorem3/interval.csv) · [budgets](../results/theorem3/budgets.csv) · [interval](../experiments/theorem3/interval.py) · [budgets](../experiments/theorem3/budgets.py)
S6 | [82](renewal_qec_manuscript.pdf#page=82) | [figS6_calibration_reliability.pdf](../figures/figS6_calibration_reliability.pdf) | [make_supplementary_figures](../scripts/make_supplementary_figures.py) · [validation_css_burst_bootstrap](../results/validation_css_burst_bootstrap.json) · [general_theory_and_calibration](../results/general_theory_and_calibration.json) · [Exp. 02](../experiments/02_general_theory_and_mle.py) · [Exp. 03](../experiments/03_css_and_qldpc_verification.py)
S7 | [92](renewal_qec_manuscript.pdf#page=92) | [figS7_exact_bayes_validation.pdf](../figures/figS7_exact_bayes_validation.pdf) | [make_supplementary_figures](../scripts/make_supplementary_figures.py) · [plot_theorem3](../scripts/plot_theorem3.py) · [exact_bayes_d3_validation](../results/exact_bayes_d3_validation.json) · [Exp. 04](../experiments/04_exact_bayes_d3_surface.py)
S8 | [96](renewal_qec_manuscript.pdf#page=96) | [figS8_threshold_robustness.pdf](../figures/figS8_threshold_robustness.pdf) | [make_supplementary_figures](../scripts/make_supplementary_figures.py) · [threshold_fss_validation](../results/threshold_fss_validation.json) · [Exp. 06](../experiments/06_scaling_and_fss_thresholds.py)
S9 | [97](renewal_qec_manuscript.pdf#page=97) | [figS9_geometry_and_suppression.pdf](../figures/figS9_geometry_and_suppression.pdf) | [make_supplementary_figures](../scripts/make_supplementary_figures.py) · [scaling_phase_diagram](../results/scaling_phase_diagram.json) · [threshold_fss_validation](../results/threshold_fss_validation.json) · [Exp. 06](../experiments/06_scaling_and_fss_thresholds.py)
S10 | [98](renewal_qec_manuscript.pdf#page=98) | [figS10_matched_memory_models.pdf](../figures/figS10_matched_memory_models.pdf) | [make_supplementary_figures](../scripts/make_supplementary_figures.py) · [expanded_replay_summary](../results/expanded_replay_summary.json) · [Exp. 07](../experiments/07_matched_replay_and_mismatch.py)
S11 | [103](renewal_qec_manuscript.pdf#page=103) | [figS11_calibration_reliability_and_robustness.pdf](../figures/figS11_calibration_reliability_and_robustness.pdf) | [make_supplementary_figures](../scripts/make_supplementary_figures.py) · [adaptive_robustness](../results/adaptive_robustness.json) · [robust_adaptive_calibration](../results/robust_adaptive_calibration.json) · [Exp. 13](../experiments/13_adaptive_robustness.py) · [Exp. 15](../experiments/15_robust_adaptive_calibration.py)
S12 | [103](renewal_qec_manuscript.pdf#page=103) | [figS12_calibration_cost_and_risk_bounds.pdf](../figures/figS12_calibration_cost_and_risk_bounds.pdf) | [make_supplementary_figures](../scripts/make_supplementary_figures.py) · [adaptive_repetition](../results/adaptive_repetition.json) · [risk_matrix_and_info_bounds](../results/risk_matrix_and_info_bounds.json) · [Exp. 10](../experiments/10_adaptive_repetition.py) · [Exp. 16](../experiments/16_risk_matrix_and_info_lower_bound.py)
S13 | [109](renewal_qec_manuscript.pdf#page=109) | [figS13_hardware_readout_and_geometry.pdf](../figures/figS13_hardware_readout_and_geometry.pdf) | [make_supplementary_figures](../scripts/make_supplementary_figures.py) · [hardware_readout_degradation](../results/hardware_readout_degradation.json) · [hardware_geometry_selection](../results/hardware_geometry_selection.json) · [Exp. 23](../experiments/23_hardware_readout_degradation.py) · [Exp. 24](../experiments/24_hardware_geometry_selection.py)
S14 | [113](renewal_qec_manuscript.pdf#page=113) | [figS14_hardware_transfer.pdf](../figures/figS14_hardware_transfer.pdf) | [make_supplementary_figures](../scripts/make_supplementary_figures.py) · [hardware_joint_temporal](../results/hardware_joint_temporal.json) · [extended_hardware_summary](../results/extended_hardware_summary.json) · [hardware_transfer_summary](../results/hardware_transfer_summary.json) · [validation_css_burst_bootstrap](../results/validation_css_burst_bootstrap.json) · [Exp. 08](../experiments/08_hardware_transfer_and_bursts.py) · [Exp. 09](../experiments/09_hardware_raw_willow.py)
S15 | [114](renewal_qec_manuscript.pdf#page=114) | [figS15_cross_hardware_characterization.pdf](../figures/figS15_cross_hardware_characterization.pdf) | [make_supplementary_figures](../scripts/make_supplementary_figures.py) · [cross_hardware_validation](../results/cross_hardware_validation.json) · [conditional_hardware_prediction](../results/conditional_hardware_prediction.json) · [hardware_geometry_selection](../results/hardware_geometry_selection.json) · [Exp. 14](../experiments/14_cross_hardware_benchmark.py) · [Exp. 19](../experiments/19_conditional_hardware_prediction.py) · [Exp. 24](../experiments/24_hardware_geometry_selection.py)
S16 | [115](renewal_qec_manuscript.pdf#page=115) | [figS16_companion_chains.pdf](../figures/figS16_companion_chains.pdf) | [make_supplementary_figures](../scripts/make_supplementary_figures.py) · [plot_theorem3](../scripts/plot_theorem3.py) · [ibm_paired](../results/theorem3/ibm_paired.csv) · [ibm_summary](../results/theorem3/ibm_summary.csv) · [ibm](../experiments/theorem3/ibm.py)

## Tables

The linked TeX blocks preserve the manuscript rows, captions and labels with normalized whitespace. They use the manuscript preamble. The [analysis script](../scripts/make_supplementary_tables.py) calculates separate summaries from archived data. Run it with `--tables S2 --out-dir tables --latex` or omit `--tables S2` to generate all 16. Only the numerical comparisons named below are automated.

Table | Page | Results and scripts | Scope
---|---|---|---
[1](../manuscript/tables/table_1.tex) | [20](renewal_qec_manuscript.pdf#page=20) | [Exp. 14](../experiments/14_cross_hardware_benchmark.py) | Six source DOIs. Raw device files remain at their origin.
[S1](../manuscript/tables/table_S1.tex) | [46](renewal_qec_manuscript.pdf#page=46) | [multilogical_css_qldpc](../results/multilogical_css_qldpc.json) · [Exp. 03](../experiments/03_css_and_qldpc_verification.py) | Seven named codes checked for rates, weights, counts and thresholds. Print adds a random-code aggregate. The export lists 12 canonical codes.
[S2](../manuscript/tables/table_S2.tex) | [56](renewal_qec_manuscript.pdf#page=56) | [distance_readout](../results/distance_readout.json) · [Exp. 25](../experiments/25_distance_readout.py) | All 16 code and condition rows, including all 96 policy entries, checked at printed precision.
[S3](../manuscript/tables/table_S3.tex) | [81](renewal_qec_manuscript.pdf#page=81) | [general_theory_and_calibration](../results/general_theory_and_calibration.json) · [Exp. 02](../experiments/02_general_theory_and_mle.py) | All four sample-size rows checked. The Hoeffding bound is sufficient, the Fisher values are local.
[S4](../manuscript/tables/table_S4.tex) | [93](renewal_qec_manuscript.pdf#page=93) | [exact_bayes_d3_validation](../results/exact_bayes_d3_validation.json) · [Exp. 04](../experiments/04_exact_bayes_d3_surface.py) | Checked 11 paired comparisons and three exact-only T=5 rows. The export also gives inference diagnostics.
[S5](../manuscript/tables/table_S5.tex) | [94](renewal_qec_manuscript.pdf#page=94) | [memory_hierarchy_summary](../results/memory_hierarchy_summary.json) · [Exp. 05](../experiments/05_memory_hierarchy.py) | All 12 printed rows checked at d = 3, 7, 11. Figure 3 includes the intermediate distances.
[S6](../manuscript/tables/table_S6.tex) | [95](renewal_qec_manuscript.pdf#page=95) | [threshold_fss_validation](../results/threshold_fss_validation.json) · [Exp. 06](../experiments/06_scaling_and_fss_thresholds.py) | Twelve rows checked with paired bootstrap intervals. The export adds polynomial fits.
[S7](../manuscript/tables/table_S7.tex) | [100](renewal_qec_manuscript.pdf#page=100) | [adaptive_repetition](../results/adaptive_repetition.json) · [Exp. 10](../experiments/10_adaptive_repetition.py) | All 12 rows checked, including the unknown-readout cases.
[S8](../manuscript/tables/table_S8.tex) | [101](renewal_qec_manuscript.pdf#page=101) | [adaptive_surface_code](../results/adaptive_surface_code.json) · [Exp. 11](../experiments/11_adaptive_surface_code.py) | All 19 rows checked, including the fixed-full and decision-oriented medians.
[S9](../manuscript/tables/table_S9.tex) | [101](renewal_qec_manuscript.pdf#page=101) | [risk_matrix_and_info_bounds](../results/risk_matrix_and_info_bounds.json) · [witness_tolerance_check](../results/witness_tolerance_check.json) · [Exp. 16](../experiments/16_risk_matrix_and_info_lower_bound.py) · [witness_tolerance_check](../experiments/witness_tolerance_check.py) | Checked the witness at 2% tolerance, zero-information row and multi-lag bounds at 10%.
[S10](../manuscript/tables/table_S10.tex) | [102](renewal_qec_manuscript.pdf#page=102) | [risk_matrix_and_info_bounds](../results/risk_matrix_and_info_bounds.json) · [Exp. 16](../experiments/16_risk_matrix_and_info_lower_bound.py) | All eight rows checked. Median rounds use 32k at d=5 and 8k at d=7.
[S11](../manuscript/tables/table_S11.tex) | [104](renewal_qec_manuscript.pdf#page=104) | [robust_adaptive_calibration](../results/robust_adaptive_calibration.json) · [Exp. 15](../experiments/15_robust_adaptive_calibration.py) | Checked V0–V3 spurious rates and numeric V2 relative excess. The export adds fallback and gain fields.
[S12](../manuscript/tables/table_S12.tex) | [106](renewal_qec_manuscript.pdf#page=106) | [nested_cross_hardware](../results/nested_cross_hardware.json) · [Exp. 17](../experiments/17_nested_cross_hardware.py) | Checked both frozen policies, intervals and oracle for nine IBM configurations. The print table adds device aggregates.
[S13](../manuscript/tables/table_S13.tex) | [107](renewal_qec_manuscript.pdf#page=107) | [rigetti_reset_intervention](../results/rigetti_reset_intervention.json) · [Exp. 18](../experiments/18_rigetti_reset_intervention.py) | All matched rows and the mean checked. The unpaired 26-round row is separate.
[S14](../manuscript/tables/table_S14.tex) | [108](renewal_qec_manuscript.pdf#page=108) | [hardware_geometry_selection](../results/hardware_geometry_selection.json) · [Exp. 24](../experiments/24_hardware_geometry_selection.py) | Both budgets and configuration means checked using unrounded inputs.
[S15](../manuscript/tables/table_S15.tex) | [110](renewal_qec_manuscript.pdf#page=110) | [ibm_transfer](../results/ibm_transfer/ibm_transfer.json) · [summary](../results/ibm_transfer/summary.json) · [jobs](../results/ibm_transfer/jobs.csv) · [ibm_transfer](../experiments/ibm_transfer.py) · [summarize_ibm_transfer](../experiments/summarize_ibm_transfer.py) | Nine configurations, six job intervals, three pairs of basis gaps and both weightings checked.
[S16](../manuscript/tables/table_S16.tex) | [111](renewal_qec_manuscript.pdf#page=111) | [validation_css_burst_bootstrap](../results/validation_css_burst_bootstrap.json) · [Exp. 08](../experiments/08_hardware_transfer_and_bursts.py) | Twelve bootstrap contrasts checked for differences, intervals, p-values and z scores. The print table also gives three non-bootstrap rows.

## Mathematical results

The [proof map](../lean/CURRENT.md) lists statements, hypotheses and scope. The last column gives one entry point in the RenewalQEC namespace. The A.8 burst calculation uses exact Python enumeration and a separate linear program. The [verification guide](../lean/README.md) distinguishes proofs from numerical checks.

Statement | Page | TeX label | Lean entry under RenewalQEC
---|---|---|---
Theorem 1 | [3](renewal_qec_manuscript.pdf#page=3) | `thm:general_d` | `horizon_k_theorem1_waitingTimeLaws`
Theorem 2 | [4](renewal_qec_manuscript.pdf#page=4) | `thm:css_universal` | `CSSCode.exists_witnessPartition`
Theorem 3 | [7](renewal_qec_manuscript.pdf#page=7) | `thm:distance_separation` | `Distance.Interval.theorem3`
Lemma S1 | [27](renewal_qec_manuscript.pdf#page=27) | `lem:common_minimax` | `minimax_single_record_two_law`
Corollary S1 | [28](renewal_qec_manuscript.pdf#page=28) | `cor:minimax_regret` | `witnessLaws_two_round_identical`
Theorem S1 | [28](renewal_qec_manuscript.pdf#page=28) | `thm:switch` | `existsUnique_two_round_switch_threshold`
Corollary S2 | [34](renewal_qec_manuscript.pdf#page=34) | `cor:css_relative_risk` | `css_bayesRisk_le_union`
Theorem S2 | [35](renewal_qec_manuscript.pdf#page=35) | `thm:supp_noisy_css` | `noisy_k_round_indistinguishability`
Corollary S3 | [37](renewal_qec_manuscript.pdf#page=37) | `cor:supp_joint_scaling_dichotomy` | `corollary_S3_universal_scaling`
Theorem S3 | [38](renewal_qec_manuscript.pdf#page=38) | `thm:supp_terminal_readout` | `noisyTerm_k_round_indistinguishability`
Theorem S4 | [40](renewal_qec_manuscript.pdf#page=40) | `thm:supp_spatial_corr` | `combined_k_round_indistinguishability`
Proposition S1 | [41](renewal_qec_manuscript.pdf#page=41) | `prop:supp_linear_pairs` | `prop_S4_distance_preserving_pairs`
Theorem S5 | [50](renewal_qec_manuscript.pdf#page=50) | `thm:distance_count` | `Distance.waiting_source`
Proposition S2 | [51](renewal_qec_manuscript.pdf#page=51) | `prop:distance_css` | `Distance.S5`
Theorem S6 | [52](renewal_qec_manuscript.pdf#page=52) | `thm:distance_exponent` | `Distance.S10`
Theorem S7 | [54](renewal_qec_manuscript.pdf#page=54) | `thm:noisy_compare` | `Distance.S11`
Theorem S8 | [55](renewal_qec_manuscript.pdf#page=55) | `thm:noisy_gap` | `Distance.S12`
Proposition S3 | [57](renewal_qec_manuscript.pdf#page=57) | `prop:decision_conflict` | `Methods.Rate.conflict_dual`
Lemma S2 | [58](renewal_qec_manuscript.pdf#page=58) | `lem:mechanisms` | `Transition.crossover_unique`
Lemma S3 | [58](renewal_qec_manuscript.pdf#page=58) | `lem:localization` | `Distance.Law.constant_opt`
Lemma S4 | [59](renewal_qec_manuscript.pdf#page=59) | `lem:oracle_scale` | `Distance.SuppG.sharp_at_minimum`
Theorem S9 | [59](renewal_qec_manuscript.pdf#page=59) | `thm:finite_lists` | `Distance.SuppG.finite_list`
Lemma S5 | [60](renewal_qec_manuscript.pdf#page=60) | `lem:decision_stability` | `Distance.Law.opposed_bound`
Corollary S4 | [62](renewal_qec_manuscript.pdf#page=62) | `cor:finite_interval_gap` | `Distance.Narrow.finite_sets`
Theorem S10 | [63](renewal_qec_manuscript.pdf#page=63) | `thm:calibration_budgets` | `Distance.Interval.Model.probe_iff`
Proposition S4 | [64](renewal_qec_manuscript.pdf#page=64) | `prop:two_records` | `Distance.TwoRecords.zero_records`
Proposition S5 | [68](renewal_qec_manuscript.pdf#page=68) | `prop:readout_regimes` | `Distance.Surface.Line.line_result`
Proposition S6 | [70](renewal_qec_manuscript.pdf#page=70) | `prop:widening_strip` | `Distance.Surface.Square.Strip.oracle_floor`
Theorem S11 | [71](renewal_qec_manuscript.pdf#page=71) | `thm:localized_column` | `Distance.Surface.Square.localized_column`
Corollary S5 | [72](renewal_qec_manuscript.pdf#page=72) | `cor:localized_signs` | `Distance.Surface.Line.Grid.Factor.Tilt.square_signs`
Proposition S7 | [79](renewal_qec_manuscript.pdf#page=79) | `prop:identification` | `prop_identification`
Proposition S8 | [80](renewal_qec_manuscript.pdf#page=80) | `prop:noisy_readout` | `prop_noisy_readout_cancellation`
Theorem S12 | [83](renewal_qec_manuscript.pdf#page=83) | `thm:supp_interval` | `isCompact_feasibleSet`
Theorem S13 | [83](renewal_qec_manuscript.pdf#page=83) | `thm:supp_sequential_cert` | `Sequential.Run.test_ratio`
Theorem S14 | [85](renewal_qec_manuscript.pdf#page=85) | `thm:supp_cost_lb` | `Sequential.S7`
Theorem S15 | [86](renewal_qec_manuscript.pdf#page=86) | `thm:supp_uncertain_risk` | `Sequential.Run.S8_paired`
Proposition S9 | [87](renewal_qec_manuscript.pdf#page=87) | `prop:supp_ref_guard` | `Sequential.reference_guard`

## Equations

Equation | Page | TeX label
---|---|---
1 | [3](renewal_qec_manuscript.pdf#page=3) | `eq:horizon_k_minimax`
2 | [4](renewal_qec_manuscript.pdf#page=4) | `eq:rev_three_round_witness_weights`
3 | [4](renewal_qec_manuscript.pdf#page=4) | `eq:css_threshold`
4 | [4](renewal_qec_manuscript.pdf#page=4) | `eq:css_relative_risk_main`
5 | [5](renewal_qec_manuscript.pdf#page=5) | `eq:main_joint_noise_scaling`
6 | [9](renewal_qec_manuscript.pdf#page=9) | `eq:rev_truncation_regret`
7 | [12](renewal_qec_manuscript.pdf#page=12) | `eq:main_decision_regret`
8 | [12](renewal_qec_manuscript.pdf#page=12) | `eq:main_stop`
S1 | [27](renewal_qec_manuscript.pdf#page=27) | `eq:common_minimax`
S2 | [28](renewal_qec_manuscript.pdf#page=28) | `eq:minimax_floor`
S3 | [28](renewal_qec_manuscript.pdf#page=28) | `eq:cubic_switch`
S14 | [34](renewal_qec_manuscript.pdf#page=34) | `eq:css_absolute_risk`
S15 | [34](renewal_qec_manuscript.pdf#page=34) | `eq:css_relative_risk_bound`
S16 | [34](renewal_qec_manuscript.pdf#page=34) | `eq:common_terminal_risk`
S17 | [35](renewal_qec_manuscript.pdf#page=35) | `eq:supp_phenom_syndrome`
S18 | [35](renewal_qec_manuscript.pdf#page=35) | `eq:supp_noisy_witness_rec`
S19 | [35](renewal_qec_manuscript.pdf#page=35) | `eq:supp_mu_min`
S20 | [35](renewal_qec_manuscript.pdf#page=35) | `eq:supp_Q_ro`
S21 | [35](renewal_qec_manuscript.pdf#page=35) | `eq:supp_kappa_subcrit`
S22 | [36](renewal_qec_manuscript.pdf#page=36) | `eq:supp_noisy_leading`
S23 | [36](renewal_qec_manuscript.pdf#page=36) | `eq:supp_noisy_rel_minimax`
S24 | [36](renewal_qec_manuscript.pdf#page=36) | `eq:supp_term_bayes_ub`
S25 | [37](renewal_qec_manuscript.pdf#page=37) | `eq:supp_fixed_q_zero`
S26 | [38](renewal_qec_manuscript.pdf#page=38) | `eq:supp_term_witness_rec`
S27 | [38](renewal_qec_manuscript.pdf#page=38) | `eq:supp_term_leading`
S28 | [38](renewal_qec_manuscript.pdf#page=38) | `eq:supp_term_boundary_signs`
S29 | [38](renewal_qec_manuscript.pdf#page=38) | `eq:supp_term_data_bayes_ub`
S30 | [38](renewal_qec_manuscript.pdf#page=38) | `eq:supp_term_data_rel_minimax`
S31 | [39](renewal_qec_manuscript.pdf#page=39) | `eq:supp_bg_superposition`
S32 | [39](renewal_qec_manuscript.pdf#page=39) | `eq:supp_bg_critical`
S33 | [40](renewal_qec_manuscript.pdf#page=40) | `eq:supp_corr_polys`
S34 | [40](renewal_qec_manuscript.pdf#page=40) | `eq:supp_deadtime_exclusivity`
S35 | [40](renewal_qec_manuscript.pdf#page=40) | `eq:supp_corr_limits`
S36 | [40](renewal_qec_manuscript.pdf#page=40) | `eq:supp_rep5_quad_invariance`
S37 | [42](renewal_qec_manuscript.pdf#page=42) | `eq:supp_linear_pair_window`
S38 | [42](renewal_qec_manuscript.pdf#page=42) | `eq:supp_linear_pair_order_p`
S39 | [42](renewal_qec_manuscript.pdf#page=42) | `eq:supp_linear_pair_rel_minimax`
S40 | [52](renewal_qec_manuscript.pdf#page=52) | `eq:markov_ratio_exponent`
S41 | [58](renewal_qec_manuscript.pdf#page=58) | `eq:critical_recurrence`
S42 | [60](renewal_qec_manuscript.pdf#page=60) | `eq:decision_stability`
S43 | [61](renewal_qec_manuscript.pdf#page=61) | `eq:tilted_margin_bound`
S44 | [65](renewal_qec_manuscript.pdf#page=65) | `eq:calibration_affinity`
S45 | [71](renewal_qec_manuscript.pdf#page=71) | `eq:bulk_condition`
S46 | [71](renewal_qec_manuscript.pdf#page=71) | `eq:patch_likelihood_bound`
S47 | [71](renewal_qec_manuscript.pdf#page=71) | `eq:patch_overlap`
S48 | [73](renewal_qec_manuscript.pdf#page=73) | `eq:block_moments`
S49 | [73](renewal_qec_manuscript.pdf#page=73) | `eq:block_lower_bound`
S50 | [74](renewal_qec_manuscript.pdf#page=74) | `eq:coupled_tail`
S51 | [75](renewal_qec_manuscript.pdf#page=75) | `eq:cut_upper_bound`
S52 | [75](renewal_qec_manuscript.pdf#page=75) | `eq:block_mixture`
S53 | [76](renewal_qec_manuscript.pdf#page=76) | `eq:exterior_affinities`
S54 | [77](renewal_qec_manuscript.pdf#page=77) | `eq:chain_rejoining`
S55 | [78](renewal_qec_manuscript.pdf#page=78) | `eq:patch_chain_comparison`
S56 | [79](renewal_qec_manuscript.pdf#page=79) | `eq:parity_moments`
S57 | [79](renewal_qec_manuscript.pdf#page=79) | `eq:moment_inversion`
S58 | [79](renewal_qec_manuscript.pdf#page=79) | `eq:supp_inclusion_exclusion`
S59 | [80](renewal_qec_manuscript.pdf#page=80) | `eq:noisy_cancellation`
S60 | [80](renewal_qec_manuscript.pdf#page=80) | `eq:supp_renewal_cone`
S61 | [83](renewal_qec_manuscript.pdf#page=83) | `eq:supp_eprocess`
S62 | [84](renewal_qec_manuscript.pdf#page=84) | `eq:supp_conf_set`
S63 | [84](renewal_qec_manuscript.pdf#page=84) | `eq:supp_risk_bound`
S64 | [84](renewal_qec_manuscript.pdf#page=84) | `eq:main_cost_bound`
S65 | [85](renewal_qec_manuscript.pdf#page=85) | `eq:supp_cost_lb`
S66 | [86](renewal_qec_manuscript.pdf#page=86) | `eq:supp_uncertain_risk_bound`
S67 | [86](renewal_qec_manuscript.pdf#page=86) | `eq:supp_alpha_total`
S68 | [87](renewal_qec_manuscript.pdf#page=87) | `eq:supp_ref_disagreement`
S69 | [89](renewal_qec_manuscript.pdf#page=89) | `eq:supp_posterior_decoder`
S70 | [90](renewal_qec_manuscript.pdf#page=90) | `eq:supp_expected_regret`
S71 | [90](renewal_qec_manuscript.pdf#page=90) | `eq:supp_cost_model`
S72 | [90](renewal_qec_manuscript.pdf#page=90) | `eq:supp_acquisition`
S73 | [106](renewal_qec_manuscript.pdf#page=106) | `eq:supp_delta_reset`
