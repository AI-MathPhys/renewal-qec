# From the paper to the code

[Zenodo preprint](https://doi.org/10.5281/zenodo.25613977) · [Data and LaTeX source v2.0.0](https://doi.org/10.5281/zenodo.25613849) · [Manuscript PDF](renewal_qec_manuscript.pdf) · [LaTeX revision b9100cd](https://github.com/Aurelien-Pelissier/renewal-quantum-error-latex/tree/b9100cda7228fc774ec0b08ec36bd39ae304df77) · [Replication guide](../REPRODUCIBILITY.md) · [File digests](paper.json)

Run `python scripts/check_paper.py` in the repository root. With access to the private source, add `--latex PATH` for a comparison with the pinned source, tables and artwork. The bundled PDF is compiled from that source.

## Figures

The [figure guide](../figures/README.md) lists captions and source filenames. The PDFs are the original artwork. Use [main](../scripts/make_main_figures.py) or [supplementary](../scripts/make_supplementary_figures.py) with `--figures NUMBER` as printed. Replots go to `figures_reproduced/` and can differ in typography and layout.

Figure | Page | Artwork | Results and upstream scripts
---|---|---|---
1 | [3](renewal_qec_manuscript.pdf#page=3) | [fig1_witness.pdf](../figures/fig1_witness.pdf) | [make_main_figures](../scripts/make_main_figures.py) · [plot_calibration_limits](../scripts/plot_calibration_limits.py) · [general_theory_and_calibration](../results/general_theory_and_calibration.json) · [Exp. 01](../experiments/01_exact_theory_and_witness.py) · [Exp. 02](../experiments/02_general_theory_and_mle.py)
2 | [5](renewal_qec_manuscript.pdf#page=5) | [fig2_general_theory.pdf](../figures/fig2_general_theory.pdf) | [make_main_figures](../scripts/make_main_figures.py) · [plot_calibration_limits](../scripts/plot_calibration_limits.py) · [burst_comparison](../results/burst_comparison.csv) · [burst_results](../results/burst_results.csv) · [noisy_and_correlated_theory](../results/noisy_and_correlated_theory.json) · [spatial_mechanism_transition](../results/spatial_mechanism_transition.json) · [circuit_level_robustness](../results/circuit_level_robustness.json) · [burst_control](../experiments/burst_control.py) · [Exp. 20](../experiments/20_noisy_and_correlated_theory.py) · [Exp. 21](../experiments/21_circuit_level_robustness.py) · [Exp. 22](../experiments/22_spatial_mechanism_transition.py)
3 | [9](renewal_qec_manuscript.pdf#page=9) | [fig3_memory_hierarchy.pdf](../figures/fig3_memory_hierarchy.pdf) | [make_main_figures](../scripts/make_main_figures.py) · [plot_theorem3](../scripts/plot_theorem3.py) · [interval](../results/theorem3/interval.csv) · [budgets](../results/theorem3/budgets.csv) · [pairs](../results/theorem3/pairs.csv) · [truncation_risks](../results/truncation_risks.csv) · [ibm_paired](../results/theorem3/ibm_paired.csv) · [ibm_summary](../results/theorem3/ibm_summary.csv) · [interval](../experiments/theorem3/interval.py) · [budgets](../experiments/theorem3/budgets.py) · [check_truncation](../experiments/check_truncation.py) · [ibm](../experiments/theorem3/ibm.py)
4 | [12](renewal_qec_manuscript.pdf#page=12) | [fig4_scaling_phase_diagram.pdf](../figures/fig4_scaling_phase_diagram.pdf) | [make_main_figures](../scripts/make_main_figures.py) · [scaling_phase_diagram](../results/scaling_phase_diagram.json) · [threshold_fss_validation](../results/threshold_fss_validation.json) · [Exp. 06](../experiments/06_scaling_and_fss_thresholds.py)
5 | [14](renewal_qec_manuscript.pdf#page=14) | [fig5_decision_calibration.pdf](../figures/fig5_decision_calibration.pdf) | [make_main_figures](../scripts/make_main_figures.py) · [plot_calibration_hardware](../scripts/plot_calibration_hardware.py) · [adaptive_repetition](../results/adaptive_repetition.json) · [robust_adaptive_calibration](../results/robust_adaptive_calibration.json) · [adaptive_surface_code](../results/adaptive_surface_code.json) · [risk_matrix_and_info_bounds](../results/risk_matrix_and_info_bounds.json) · [Exp. 10](../experiments/10_adaptive_repetition.py) · [Exp. 11](../experiments/11_adaptive_surface_code.py) · [Exp. 15](../experiments/15_robust_adaptive_calibration.py) · [Exp. 16](../experiments/16_risk_matrix_and_info_lower_bound.py)
6 | [16](renewal_qec_manuscript.pdf#page=16) | [fig6_experimental_hardware.pdf](../figures/fig6_experimental_hardware.pdf) | [make_main_figures](../scripts/make_main_figures.py) · [plot_calibration_hardware](../scripts/plot_calibration_hardware.py) · [nested_cross_hardware](../results/nested_cross_hardware.json) · [rigetti_reset_intervention](../results/rigetti_reset_intervention.json) · [hardware_readout_degradation](../results/hardware_readout_degradation.json) · [hardware_geometry_selection](../results/hardware_geometry_selection.json) · [ibm_transfer](../results/ibm_transfer/ibm_transfer.json) · [jobs](../results/ibm_transfer/jobs.csv) · [Exp. 17](../experiments/17_nested_cross_hardware.py) · [Exp. 18](../experiments/18_rigetti_reset_intervention.py) · [Exp. 23](../experiments/23_hardware_readout_degradation.py) · [Exp. 24](../experiments/24_hardware_geometry_selection.py) · [ibm_transfer](../experiments/ibm_transfer.py)
S1 | [31](renewal_qec_manuscript.pdf#page=31) | [figS1_recurrence_switching.pdf](../figures/figS1_recurrence_switching.pdf) | [make_supplementary_figures](../scripts/make_supplementary_figures.py) · [general_theory_and_calibration](../results/general_theory_and_calibration.json) · [Exp. 02](../experiments/02_general_theory_and_mle.py)
S2 | [48](renewal_qec_manuscript.pdf#page=48) | [figS2_css_verification.pdf](../figures/figS2_css_verification.pdf) | [make_supplementary_figures](../scripts/make_supplementary_figures.py) · [validation_css_burst_bootstrap](../results/validation_css_burst_bootstrap.json) · [multilogical_css_qldpc](../results/multilogical_css_qldpc.json) · [general_theory_and_calibration](../results/general_theory_and_calibration.json) · [Exp. 03](../experiments/03_css_and_qldpc_verification.py) · [Exp. 02](../experiments/02_general_theory_and_mle.py)
S3 | [50](renewal_qec_manuscript.pdf#page=50) | [figS3_noisy_and_correlated_theory.pdf](../figures/figS3_noisy_and_correlated_theory.pdf) | [make_supplementary_figures](../scripts/make_supplementary_figures.py) · [noisy_and_correlated_theory](../results/noisy_and_correlated_theory.json) · [Exp. 20](../experiments/20_noisy_and_correlated_theory.py)
S4 | [51](renewal_qec_manuscript.pdf#page=51) | [figS4_circuit_and_spatial_transition.pdf](../figures/figS4_circuit_and_spatial_transition.pdf) | [make_supplementary_figures](../scripts/make_supplementary_figures.py) · [circuit_level_robustness](../results/circuit_level_robustness.json) · [spatial_mechanism_transition](../results/spatial_mechanism_transition.json) · [Exp. 21](../experiments/21_circuit_level_robustness.py) · [Exp. 22](../experiments/22_spatial_mechanism_transition.py)
S5 | [68](renewal_qec_manuscript.pdf#page=68) | [figS5_uniform_controls.pdf](../figures/figS5_uniform_controls.pdf) | [make_supplementary_figures](../scripts/make_supplementary_figures.py) · [plot_theorem3](../scripts/plot_theorem3.py) · [interval](../results/theorem3/interval.csv) · [budgets](../results/theorem3/budgets.csv) · [interval](../experiments/theorem3/interval.py) · [budgets](../experiments/theorem3/budgets.py)
S6 | [86](renewal_qec_manuscript.pdf#page=86) | [figS6_calibration_reliability.pdf](../figures/figS6_calibration_reliability.pdf) | [make_supplementary_figures](../scripts/make_supplementary_figures.py) · [validation_css_burst_bootstrap](../results/validation_css_burst_bootstrap.json) · [general_theory_and_calibration](../results/general_theory_and_calibration.json) · [Exp. 02](../experiments/02_general_theory_and_mle.py) · [Exp. 03](../experiments/03_css_and_qldpc_verification.py)
S7 | [98](renewal_qec_manuscript.pdf#page=98) | [figS7_exact_bayes_validation.pdf](../figures/figS7_exact_bayes_validation.pdf) | [make_supplementary_figures](../scripts/make_supplementary_figures.py) · [plot_theorem3](../scripts/plot_theorem3.py) · [exact_bayes_d3_validation](../results/exact_bayes_d3_validation.json) · [memory_hierarchy_summary](../results/memory_hierarchy_summary.json) · [Exp. 04](../experiments/04_exact_bayes_d3_surface.py) · [Exp. 05](../experiments/05_memory_hierarchy.py)
S8 | [102](renewal_qec_manuscript.pdf#page=102) | [figS8_threshold_robustness.pdf](../figures/figS8_threshold_robustness.pdf) | [make_supplementary_figures](../scripts/make_supplementary_figures.py) · [threshold_fss_validation](../results/threshold_fss_validation.json) · [Exp. 06](../experiments/06_scaling_and_fss_thresholds.py)
S9 | [103](renewal_qec_manuscript.pdf#page=103) | [figS9_geometry_and_suppression.pdf](../figures/figS9_geometry_and_suppression.pdf) | [make_supplementary_figures](../scripts/make_supplementary_figures.py) · [scaling_phase_diagram](../results/scaling_phase_diagram.json) · [threshold_fss_validation](../results/threshold_fss_validation.json) · [Exp. 06](../experiments/06_scaling_and_fss_thresholds.py)
S10 | [104](renewal_qec_manuscript.pdf#page=104) | [figS10_matched_memory_models.pdf](../figures/figS10_matched_memory_models.pdf) | [make_supplementary_figures](../scripts/make_supplementary_figures.py) · [expanded_replay_summary](../results/expanded_replay_summary.json) · [Exp. 07](../experiments/07_matched_replay_and_mismatch.py)
S11 | [109](renewal_qec_manuscript.pdf#page=109) | [figS11_calibration_reliability_and_robustness.pdf](../figures/figS11_calibration_reliability_and_robustness.pdf) | [make_supplementary_figures](../scripts/make_supplementary_figures.py) · [adaptive_robustness](../results/adaptive_robustness.json) · [robust_adaptive_calibration](../results/robust_adaptive_calibration.json) · [Exp. 13](../experiments/13_adaptive_robustness.py) · [Exp. 15](../experiments/15_robust_adaptive_calibration.py)
S12 | [109](renewal_qec_manuscript.pdf#page=109) | [figS12_calibration_cost_and_risk_bounds.pdf](../figures/figS12_calibration_cost_and_risk_bounds.pdf) | [make_supplementary_figures](../scripts/make_supplementary_figures.py) · [adaptive_repetition](../results/adaptive_repetition.json) · [risk_matrix_and_info_bounds](../results/risk_matrix_and_info_bounds.json) · [Exp. 10](../experiments/10_adaptive_repetition.py) · [Exp. 16](../experiments/16_risk_matrix_and_info_lower_bound.py)
S13 | [116](renewal_qec_manuscript.pdf#page=116) | [figS13_hardware_readout_and_geometry.pdf](../figures/figS13_hardware_readout_and_geometry.pdf) | [make_supplementary_figures](../scripts/make_supplementary_figures.py) · [hardware_readout_degradation](../results/hardware_readout_degradation.json) · [hardware_geometry_selection](../results/hardware_geometry_selection.json) · [Exp. 23](../experiments/23_hardware_readout_degradation.py) · [Exp. 24](../experiments/24_hardware_geometry_selection.py)
S14 | [120](renewal_qec_manuscript.pdf#page=120) | [figS14_hardware_transfer.pdf](../figures/figS14_hardware_transfer.pdf) | [make_supplementary_figures](../scripts/make_supplementary_figures.py) · [hardware_joint_temporal](../results/hardware_joint_temporal.json) · [extended_hardware_summary](../results/extended_hardware_summary.json) · [hardware_transfer_summary](../results/hardware_transfer_summary.json) · [validation_css_burst_bootstrap](../results/validation_css_burst_bootstrap.json) · [Exp. 08](../experiments/08_hardware_transfer_and_bursts.py) · [Exp. 09](../experiments/09_hardware_raw_willow.py)
S15 | [121](renewal_qec_manuscript.pdf#page=121) | [figS15_cross_hardware_characterization.pdf](../figures/figS15_cross_hardware_characterization.pdf) | [make_supplementary_figures](../scripts/make_supplementary_figures.py) · [cross_hardware_validation](../results/cross_hardware_validation.json) · [conditional_hardware_prediction](../results/conditional_hardware_prediction.json) · [hardware_geometry_selection](../results/hardware_geometry_selection.json) · [Exp. 14](../experiments/14_cross_hardware_benchmark.py) · [Exp. 19](../experiments/19_conditional_hardware_prediction.py) · [Exp. 24](../experiments/24_hardware_geometry_selection.py)

## Tables

The unnumbered [burst comparison](../results/burst_comparison.csv) in A.6.2 has 36 entries. All six rows are checked against the [minimax](../results/burst_results.csv) and matched Markov calculations. Zeros must be exact.

The linked TeX blocks preserve the manuscript rows, captions and labels with normalized whitespace. They use the manuscript preamble. The [analysis script](../scripts/make_supplementary_tables.py) calculates separate summaries from archived data. Run it with `--tables S2 --out-dir tables --latex` or omit `--tables S2` to generate all 16. Only the numerical comparisons named below are automated.

Table | Page | Results and scripts | Scope
---|---|---|---
[1](../manuscript/tables/table_1.tex) | [22](renewal_qec_manuscript.pdf#page=22) | [Exp. 14](../experiments/14_cross_hardware_benchmark.py) | Six source DOIs. Raw device files remain at their origin.
[S1](../manuscript/tables/table_S1.tex) | [49](renewal_qec_manuscript.pdf#page=49) | [multilogical_css_qldpc](../results/multilogical_css_qldpc.json) · [Exp. 03](../experiments/03_css_and_qldpc_verification.py) | Seven named codes checked for rates, weights, counts and thresholds. Print adds a random-code aggregate. The export lists 12 canonical codes.
[S2](../manuscript/tables/table_S2.tex) | [87](renewal_qec_manuscript.pdf#page=87) | [general_theory_and_calibration](../results/general_theory_and_calibration.json) · [Exp. 02](../experiments/02_general_theory_and_mle.py) | All four sample-size rows checked. The Hoeffding bound is sufficient, the Fisher values are local.
[S3](../manuscript/tables/table_S3.tex) | [96](renewal_qec_manuscript.pdf#page=96) | [distance_readout](../results/distance_readout.json) · [Exp. 25](../experiments/25_distance_readout.py) | All 16 code and condition rows, including all 96 policy entries, checked at printed precision.
[S4](../manuscript/tables/table_S4.tex) | [97](renewal_qec_manuscript.pdf#page=97) | [exact_bayes_d3_validation](../results/exact_bayes_d3_validation.json) · [Exp. 04](../experiments/04_exact_bayes_d3_surface.py) | Checked 11 paired comparisons and three exact-only T=5 rows. The export also gives inference diagnostics.
[S5](../manuscript/tables/table_S5.tex) | [99](renewal_qec_manuscript.pdf#page=99) | [memory_hierarchy_summary](../results/memory_hierarchy_summary.json) · [Exp. 05](../experiments/05_memory_hierarchy.py) | All 12 printed rows checked at d = 3, 7, 11. Figure 3 includes the intermediate distances.
[S6](../manuscript/tables/table_S6.tex) | [101](renewal_qec_manuscript.pdf#page=101) | [threshold_fss_validation](../results/threshold_fss_validation.json) · [Exp. 06](../experiments/06_scaling_and_fss_thresholds.py) | Twelve rows checked with paired bootstrap intervals. The export adds polynomial fits.
[S7](../manuscript/tables/table_S7.tex) | [106](renewal_qec_manuscript.pdf#page=106) | [adaptive_repetition](../results/adaptive_repetition.json) · [Exp. 10](../experiments/10_adaptive_repetition.py) | All 12 rows checked, including the unknown-readout cases.
[S8](../manuscript/tables/table_S8.tex) | [107](renewal_qec_manuscript.pdf#page=107) | [adaptive_surface_code](../results/adaptive_surface_code.json) · [Exp. 11](../experiments/11_adaptive_surface_code.py) | All 19 rows checked, including the fixed-full and decision-oriented medians.
[S9](../manuscript/tables/table_S9.tex) | [107](renewal_qec_manuscript.pdf#page=107) | [risk_matrix_and_info_bounds](../results/risk_matrix_and_info_bounds.json) · [witness_tolerance_check](../results/witness_tolerance_check.json) · [Exp. 16](../experiments/16_risk_matrix_and_info_lower_bound.py) · [witness_tolerance_check](../experiments/witness_tolerance_check.py) | Checked the witness at 2% tolerance, zero-information row and multi-lag bounds at 10%.
[S10](../manuscript/tables/table_S10.tex) | [108](renewal_qec_manuscript.pdf#page=108) | [risk_matrix_and_info_bounds](../results/risk_matrix_and_info_bounds.json) · [Exp. 16](../experiments/16_risk_matrix_and_info_lower_bound.py) | All eight rows checked. Median rounds use 32k at d=5 and 8k at d=7.
[S11](../manuscript/tables/table_S11.tex) | [110](renewal_qec_manuscript.pdf#page=110) | [robust_adaptive_calibration](../results/robust_adaptive_calibration.json) · [Exp. 15](../experiments/15_robust_adaptive_calibration.py) | Checked V0–V3 spurious rates and numeric V2 relative excess. The export adds fallback and gain fields.
[S12](../manuscript/tables/table_S12.tex) | [113](renewal_qec_manuscript.pdf#page=113) | [nested_cross_hardware](../results/nested_cross_hardware.json) · [Exp. 17](../experiments/17_nested_cross_hardware.py) | Checked both frozen policies, intervals and oracle for nine IBM configurations. The print table adds device aggregates.
[S13](../manuscript/tables/table_S13.tex) | [114](renewal_qec_manuscript.pdf#page=114) | [rigetti_reset_intervention](../results/rigetti_reset_intervention.json) · [Exp. 18](../experiments/18_rigetti_reset_intervention.py) | All matched rows and the mean checked. The unpaired 26-round row is separate.
[S14](../manuscript/tables/table_S14.tex) | [115](renewal_qec_manuscript.pdf#page=115) | [hardware_geometry_selection](../results/hardware_geometry_selection.json) · [Exp. 24](../experiments/24_hardware_geometry_selection.py) | Both budgets and configuration means checked using unrounded inputs.
[S15](../manuscript/tables/table_S15.tex) | [117](renewal_qec_manuscript.pdf#page=117) | [ibm_transfer](../results/ibm_transfer/ibm_transfer.json) · [summary](../results/ibm_transfer/summary.json) · [jobs](../results/ibm_transfer/jobs.csv) · [ibm_transfer](../experiments/ibm_transfer.py) · [summarize_ibm_transfer](../experiments/summarize_ibm_transfer.py) | Nine configurations, six job intervals, three pairs of basis gaps and both weightings checked.
[S16](../manuscript/tables/table_S16.tex) | [118](renewal_qec_manuscript.pdf#page=118) | [validation_css_burst_bootstrap](../results/validation_css_burst_bootstrap.json) · [Exp. 08](../experiments/08_hardware_transfer_and_bursts.py) | Twelve bootstrap contrasts checked for differences, intervals, p-values and z scores. The print table also gives three non-bootstrap rows.

## Mathematical results

The [proof map](../lean/CURRENT.md) lists statements, hypotheses and scope. The last column links to one starting declaration per row in the RenewalQEC namespace. A grouped result may require several lemmas. Section A.6.2 also has [Lean proofs](../lean/RenewalQEC/Burst.lean) and [numerical cross-checks](../tests/test_burst_control.py). The [verification guide](../lean/README.md) distinguishes proofs from numerical checks.

Statement | Page | TeX label | Lean entry under RenewalQEC
---|---|---|---
Theorem 1 | [4](renewal_qec_manuscript.pdf#page=4) | `thm:general_d` | [`horizon_k_theorem1_waitingTimeLaws`](../lean/RenewalQEC/HorizonNonIdentifiability.lean#L2325)
Theorem 2 | [6](renewal_qec_manuscript.pdf#page=6) | `thm:css_universal` | [`css_universal_reversal`](../lean/RenewalQEC/CSSNonIdentifiability.lean#L2539)
Theorem 3 | [8](renewal_qec_manuscript.pdf#page=8) | `thm:distance_separation` | [`PaperResults.allThreeParts`](../lean/RenewalQEC/PaperResults.lean#L189)
Theorem 4 | [10](renewal_qec_manuscript.pdf#page=10) | `thm:calibration_budgets` | [`PaperResults.calibrationBudgets`](../lean/RenewalQEC/PaperResults.lean#L223)
Lemma S1 | [29](renewal_qec_manuscript.pdf#page=29) | `lem:common_minimax` | [`minimax_single_record_two_law`](../lean/RenewalQEC/MathlibExt/BayesDecision.lean#L261)
Proposition S1 | [30](renewal_qec_manuscript.pdf#page=30) | `prop:decision_conflict` | [`Methods.Rate.conflict_dual`](../lean/RenewalQEC/ConflictDual.lean#L34)
Corollary S1 | [30](renewal_qec_manuscript.pdf#page=30) | `cor:minimax_regret` | [`witnessLaws_two_round_identical`](../lean/RenewalQEC/ThreeRoundWitness.lean#L294)
Theorem S1 | [30](renewal_qec_manuscript.pdf#page=30) | `thm:switch` | [`existsUnique_two_round_switch_threshold`](../lean/RenewalQEC/TwoRoundSwitching.lean#L699)
Corollary S2 | [36](renewal_qec_manuscript.pdf#page=36) | `cor:css_relative_risk` | [`css_bayesRisk_le_union`](../lean/RenewalQEC/CSSRelativeRisk.lean#L467)
Theorem S2 | [38](renewal_qec_manuscript.pdf#page=38) | `thm:supp_noisy_css` | [`theorem_S6_noisy_relative_minimax`](../lean/RenewalQEC/NoisySyndromeCSS.lean#L1816)
Corollary S3 | [39](renewal_qec_manuscript.pdf#page=39) | `cor:supp_joint_scaling_dichotomy` | [`corollary_S3_universal_scaling`](../lean/RenewalQEC/NoisySyndromeCSS.lean#L2129)
Theorem S3 | [40](renewal_qec_manuscript.pdf#page=40) | `thm:supp_terminal_readout` | [`theorem_S7_terminal_readout_relative_minimax`](../lean/RenewalQEC/TerminalReadoutCSS.lean#L1559)
Theorem S4 | [42](renewal_qec_manuscript.pdf#page=42) | `thm:supp_spatial_corr` | [`theorem_S8_combined_relative_minimax`](../lean/RenewalQEC/SpatiallyCorrelatedCSS.lean#L2516)
Proposition S2 | [44](renewal_qec_manuscript.pdf#page=44) | `prop:supp_linear_pairs` | [`prop_S4_distance_preserving_pairs`](../lean/RenewalQEC/LinearCorrelatedPairsCSS.lean#L2538)
Theorem S5 | [54](renewal_qec_manuscript.pdf#page=54) | `thm:distance_count` | [`Distance.S9`](../lean/RenewalQEC/DistanceReduction.lean#L124)
Proposition S3 | [55](renewal_qec_manuscript.pdf#page=55) | `prop:distance_css` | [`DisjointCSS.css_bound`](../lean/RenewalQEC/DisjointCSS.lean#L278)
Theorem S6 | [57](renewal_qec_manuscript.pdf#page=57) | `thm:distance_exponent` | [`Distance.S10`](../lean/RenewalQEC/DistanceTheorems.lean#L31)
Lemma S2 | [57](renewal_qec_manuscript.pdf#page=57) | `lem:mechanisms` | [`Transition.crossover_unique`](../lean/RenewalQEC/Transition.lean#L31)
Lemma S3 | [58](renewal_qec_manuscript.pdf#page=58) | `lem:localization` | [`Distance.Law.constant_opt`](../lean/RenewalQEC/DistanceSpoke.lean#L87)
Lemma S4 | [58](renewal_qec_manuscript.pdf#page=58) | `lem:oracle_scale` | [`Distance.SuppG.sharp_at_minimum`](../lean/RenewalQEC/GSharp.lean#L11)
Theorem S7 | [59](renewal_qec_manuscript.pdf#page=59) | `thm:finite_lists` | [`Distance.SuppG.finite_list`](../lean/RenewalQEC/GListFloor.lean#L90)
Lemma S5 | [60](renewal_qec_manuscript.pdf#page=60) | `lem:decision_stability` | [`Distance.Interval.Model.S5`](../lean/RenewalQEC/GAllDistances.lean#L11)
Corollary S4 | [64](renewal_qec_manuscript.pdf#page=64) | `cor:finite_interval_gap` | [`Distance.Narrow.finite_sets`](../lean/RenewalQEC/GNarrowInterval.lean#L11)
Proposition S4 | [66](renewal_qec_manuscript.pdf#page=66) | `prop:two_records` | [`Distance.TwoRecords.threshold_iff`](../lean/RenewalQEC/GThresholdIff.lean#L18)
Theorem S8 | [70](renewal_qec_manuscript.pdf#page=70) | `thm:noisy_compare` | [`Distance.S11`](../lean/RenewalQEC/DistanceTheorems.lean#L46)
Theorem S9 | [70](renewal_qec_manuscript.pdf#page=70) | `thm:noisy_gap` | [`Distance.S12`](../lean/RenewalQEC/DistanceTheorems.lean#L68)
Proposition S5 | [72](renewal_qec_manuscript.pdf#page=72) | `prop:readout_regimes` | [`Distance.Surface.Line.line_result`](../lean/RenewalQEC/GLineResult.lean#L40)
Proposition S6 | [74](renewal_qec_manuscript.pdf#page=74) | `prop:widening_strip` | [`Distance.Surface.Square.Strip.Known.independentExterior`](../lean/RenewalQEC/StripExterior.lean#L221)
Theorem S10 | [75](renewal_qec_manuscript.pdf#page=75) | `thm:localized_column` | [`Distance.Surface.Square.localized_column`](../lean/RenewalQEC/GColumnTheorem.lean#L26)
Corollary S5 | [76](renewal_qec_manuscript.pdf#page=76) | `cor:localized_signs` | [`Distance.Surface.Line.Grid.Factor.Tilt.square_signs`](../lean/RenewalQEC/GTiltResult.lean#L12)
Proposition S7 | [83](renewal_qec_manuscript.pdf#page=83) | `prop:identification` | [`prop_identification`](../lean/RenewalQEC/SyndromeIdentification.lean#L207)
Proposition S8 | [84](renewal_qec_manuscript.pdf#page=84) | `prop:noisy_readout` | [`prop_noisy_readout_cancellation`](../lean/RenewalQEC/SyndromeIdentification.lean#L513)
Theorem S11 | [87](renewal_qec_manuscript.pdf#page=87) | `thm:supp_interval` | [`finite_sample_certified_decision_interval`](../lean/RenewalQEC/FiniteSampleCertification.lean#L1416)
Theorem S12 | [88](renewal_qec_manuscript.pdf#page=88) | `thm:supp_sequential_cert` | [`Sequential.Run.S6_stopping`](../lean/RenewalQEC/SequentialCoverage.lean#L156)
Theorem S13 | [89](renewal_qec_manuscript.pdf#page=89) | `thm:supp_cost_lb` | [`Sequential.Transcript.S11`](../lean/RenewalQEC/GDecisionCost.lean#L47)
Theorem S14 | [90](renewal_qec_manuscript.pdf#page=90) | `thm:supp_uncertain_risk` | [`Sequential.Run.S8_paired`](../lean/RenewalQEC/SequentialUncertain.lean#L37)
Proposition S9 | [91](renewal_qec_manuscript.pdf#page=91) | `prop:supp_ref_guard` | [`Sequential.reference_guard`](../lean/RenewalQEC/ReferenceDeployment.lean#L37)

## Equations

Equation | Page | TeX label | Lean entry under RenewalQEC
---|---|---|---
1 | [4](renewal_qec_manuscript.pdf#page=4) | `eq:horizon_k_minimax` | [`horizon_k_minimax_relative_risk`](../lean/RenewalQEC/HorizonNonIdentifiability.lean#L1870)
2 | [4](renewal_qec_manuscript.pdf#page=4) | `eq:rev_three_round_witness_weights` | [`three_round_allZero_weights`](../lean/RenewalQEC/ThreeRoundWitness.lean#L166)
3 | [6](renewal_qec_manuscript.pdf#page=6) | `eq:css_threshold` | [`css_universal_crossing`](../lean/RenewalQEC/CSSNonIdentifiability.lean#L1926)
4 | [6](renewal_qec_manuscript.pdf#page=6) | `eq:css_relative_risk_main` | [`css_relative_risk_corollary`](../lean/RenewalQEC/CSSRelativeRisk.lean#L605)
5 | [6](renewal_qec_manuscript.pdf#page=6) | `eq:main_joint_noise_scaling` | [`noisy_witness_leading_limit`](../lean/RenewalQEC/NoisySyndromeCSS.lean#L1080)
6 | [11](renewal_qec_manuscript.pdf#page=11) | `eq:rev_truncation_regret` | [`truncation_regret_nonneg`](../lean/RenewalQEC/MathlibExt/BayesDecision.lean#L131)
7 | [13](renewal_qec_manuscript.pdf#page=13) | `eq:main_decision_regret` | [`exists_bayesOptimal_decoder`](../lean/RenewalQEC/MathlibExt/BayesDecision.lean#L171)
8 | [13](renewal_qec_manuscript.pdf#page=13) | `eq:main_stop` | [`Sequential.Run.test_ratio`](../lean/RenewalQEC/SequentialCoverage.lean#L95)
S1 | [29](renewal_qec_manuscript.pdf#page=29) | `eq:common_minimax` | [`max_linear_tradeoff_ge`](../lean/RenewalQEC/MathlibExt/BayesDecision.lean#L232)
S2 | [30](renewal_qec_manuscript.pdf#page=30) | `eq:minimax_floor` | [`three_round_allZero_weights`](../lean/RenewalQEC/ThreeRoundWitness.lean#L166)
S3 | [30](renewal_qec_manuscript.pdf#page=30) | `eq:cubic_switch` | [`repeated_syndrome_exact_weights`](../lean/RenewalQEC/TwoRoundSwitching.lean#L494)
S14 | [36](renewal_qec_manuscript.pdf#page=36) | `eq:css_absolute_risk` | [`css_relative_risk_corollary`](../lean/RenewalQEC/CSSRelativeRisk.lean#L605)
S15 | [36](renewal_qec_manuscript.pdf#page=36) | `eq:css_relative_risk_bound` | [`css_relative_risk_corollary`](../lean/RenewalQEC/CSSRelativeRisk.lean#L605)
S16 | [37](renewal_qec_manuscript.pdf#page=37) | `eq:common_terminal_risk` | [`noisy_terminal_bayesRisk_le_union`](../lean/RenewalQEC/NoisySyndromeCSS.lean#L1674)
S17 | [37](renewal_qec_manuscript.pdf#page=37) | `eq:supp_phenom_syndrome` | [`muMin_ge_one`](../lean/RenewalQEC/NoisySyndromeCSS.lean#L579)
S18 | [37](renewal_qec_manuscript.pdf#page=37) | `eq:supp_noisy_witness_rec` | [`muMin_ge_one`](../lean/RenewalQEC/NoisySyndromeCSS.lean#L579)
S19 | [37](renewal_qec_manuscript.pdf#page=37) | `eq:supp_mu_min` | [`muMin_ge_one`](../lean/RenewalQEC/NoisySyndromeCSS.lean#L579)
S20 | [38](renewal_qec_manuscript.pdf#page=38) | `eq:supp_Q_ro` | [`muMin_ge_one`](../lean/RenewalQEC/NoisySyndromeCSS.lean#L579)
S21 | [38](renewal_qec_manuscript.pdf#page=38) | `eq:supp_kappa_subcrit` | [`noisy_witness_leading_limit`](../lean/RenewalQEC/NoisySyndromeCSS.lean#L1080)
S22 | [38](renewal_qec_manuscript.pdf#page=38) | `eq:supp_noisy_leading` | [`noisy_witness_leading_limit`](../lean/RenewalQEC/NoisySyndromeCSS.lean#L1080)
S23 | [38](renewal_qec_manuscript.pdf#page=38) | `eq:supp_noisy_rel_minimax` | [`noisy_witness_leading_limit`](../lean/RenewalQEC/NoisySyndromeCSS.lean#L1080)
S24 | [39](renewal_qec_manuscript.pdf#page=39) | `eq:supp_term_bayes_ub` | [`noisy_terminal_bayesRisk_le_union`](../lean/RenewalQEC/NoisySyndromeCSS.lean#L1674)
S25 | [39](renewal_qec_manuscript.pdf#page=39) | `eq:supp_fixed_q_zero` | [`corollary_S3_fixed_q_global_disappearance`](../lean/RenewalQEC/NoisySyndromeCSS.lean#L2473)
S26 | [40](renewal_qec_manuscript.pdf#page=40) | `eq:supp_term_witness_rec` | [`term_witness_leading_limit`](../lean/RenewalQEC/TerminalReadoutCSS.lean#L809)
S27 | [41](renewal_qec_manuscript.pdf#page=41) | `eq:supp_term_leading` | [`term_witness_leading_limit`](../lean/RenewalQEC/TerminalReadoutCSS.lean#L809)
S28 | [41](renewal_qec_manuscript.pdf#page=41) | `eq:supp_term_boundary_signs` | [`term_witness_leading_limit`](../lean/RenewalQEC/TerminalReadoutCSS.lean#L809)
S29 | [41](renewal_qec_manuscript.pdf#page=41) | `eq:supp_term_data_bayes_ub` | [`term_witness_leading_limit`](../lean/RenewalQEC/TerminalReadoutCSS.lean#L809)
S30 | [41](renewal_qec_manuscript.pdf#page=41) | `eq:supp_term_data_rel_minimax` | [`term_witness_leading_limit`](../lean/RenewalQEC/TerminalReadoutCSS.lean#L809)
S31 | [42](renewal_qec_manuscript.pdf#page=42) | `eq:supp_bg_superposition` | [`combined_k_round_indistinguishability`](../lean/RenewalQEC/SpatiallyCorrelatedCSS.lean#L94)
S32 | [42](renewal_qec_manuscript.pdf#page=42) | `eq:supp_bg_critical` | [`combined_k_round_indistinguishability`](../lean/RenewalQEC/SpatiallyCorrelatedCSS.lean#L94)
S33 | [42](renewal_qec_manuscript.pdf#page=42) | `eq:supp_corr_polys` | [`combined_k_round_indistinguishability`](../lean/RenewalQEC/SpatiallyCorrelatedCSS.lean#L94)
S34 | [42](renewal_qec_manuscript.pdf#page=42) | `eq:supp_deadtime_exclusivity` | [`deadtime_exclusivity_ineq`](../lean/RenewalQEC/SpatiallyCorrelatedCSS.lean#L110)
S35 | [43](renewal_qec_manuscript.pdf#page=43) | `eq:supp_corr_limits` | [`combined_k_round_indistinguishability`](../lean/RenewalQEC/SpatiallyCorrelatedCSS.lean#L94)
S36 | [43](renewal_qec_manuscript.pdf#page=43) | `eq:supp_rep5_quad_invariance` | [`deadtime_exclusivity_ineq`](../lean/RenewalQEC/SpatiallyCorrelatedCSS.lean#L110)
S37 | [44](renewal_qec_manuscript.pdf#page=44) | `eq:supp_linear_pair_window` | [`linearPairs_end_masses`](../lean/RenewalQEC/LinearCorrelatedPairsCSS.lean#L113)
S38 | [44](renewal_qec_manuscript.pdf#page=44) | `eq:supp_linear_pair_order_p` | [`linearPairs_end_masses`](../lean/RenewalQEC/LinearCorrelatedPairsCSS.lean#L113)
S39 | [45](renewal_qec_manuscript.pdf#page=45) | `eq:supp_linear_pair_rel_minimax` | [`linearPairs_end_masses`](../lean/RenewalQEC/LinearCorrelatedPairsCSS.lean#L113)
S40 | [57](renewal_qec_manuscript.pdf#page=57) | `eq:markov_ratio_exponent` | [`Distance.recurrence_log_ratio`](../lean/RenewalQEC/Transition.lean#L158)
S41 | [57](renewal_qec_manuscript.pdf#page=57) | `eq:critical_recurrence` | [`Transition.crossover_unique`](../lean/RenewalQEC/Transition.lean#L31)
S42 | [60](renewal_qec_manuscript.pdf#page=60) | `eq:decision_stability` | [`Distance.Interval.Model.G1`](../lean/RenewalQEC/GStability.lean#L9)
S43 | [61](renewal_qec_manuscript.pdf#page=61) | `eq:tilted_margin_bound` | [`Distance.Interval.Model.G2`](../lean/RenewalQEC/GStability.lean#L41)
S44 | [67](renewal_qec_manuscript.pdf#page=67) | `eq:calibration_affinity` | [`Distance.TwoRecords.active`](../lean/RenewalQEC/GThree.lean#L18)
S45 | [75](renewal_qec_manuscript.pdf#page=75) | `eq:bulk_condition` | [`Distance.Surface.measured_zero`](../lean/RenewalQEC/GPosterior.lean#L13)
S46 | [75](renewal_qec_manuscript.pdf#page=75) | `eq:patch_likelihood_bound` | [`Distance.Surface.fibre`](../lean/RenewalQEC/GSurface.lean#L42)
S47 | [75](renewal_qec_manuscript.pdf#page=75) | `eq:patch_overlap` | [`Distance.Surface.P3`](../lean/RenewalQEC/GVariational.lean#L49)
S48 | [77](renewal_qec_manuscript.pdf#page=77) | `eq:block_moments` | [`Distance.Surface.P4`](../lean/RenewalQEC/GVariational.lean#L12)
S49 | [77](renewal_qec_manuscript.pdf#page=77) | `eq:block_lower_bound` | [`Distance.Surface.Square.Rail.index_inj`](../lean/RenewalQEC/GRail.lean#L35)
S50 | [78](renewal_qec_manuscript.pdf#page=78) | `eq:coupled_tail` | [`Distance.Surface.boost_mean`](../lean/RenewalQEC/GBulk.lean#L16)
S51 | [79](renewal_qec_manuscript.pdf#page=79) | `eq:cut_upper_bound` | [`Distance.Surface.P7`](../lean/RenewalQEC/GBlock.lean#L56)
S52 | [80](renewal_qec_manuscript.pdf#page=80) | `eq:block_mixture` | [`Distance.Surface.P8`](../lean/RenewalQEC/GMenu.lean#L15)
S53 | [81](renewal_qec_manuscript.pdf#page=81) | `eq:exterior_affinities` | [`Distance.Surface.P9`](../lean/RenewalQEC/GConvolution.lean#L34)
S54 | [81](renewal_qec_manuscript.pdf#page=81) | `eq:chain_rejoining` | [`Distance.Surface.P10`](../lean/RenewalQEC/GPaths.lean#L38)
S55 | [82](renewal_qec_manuscript.pdf#page=82) | `eq:patch_chain_comparison` | [`Distance.Surface.collections`](../lean/RenewalQEC/GPaths.lean#L48)
S56 | [83](renewal_qec_manuscript.pdf#page=83) | `eq:parity_moments` | [`prop_identification`](../lean/RenewalQEC/SyndromeIdentification.lean#L207)
S57 | [83](renewal_qec_manuscript.pdf#page=83) | `eq:moment_inversion` | [`prop_identification`](../lean/RenewalQEC/SyndromeIdentification.lean#L207)
S58 | [84](renewal_qec_manuscript.pdf#page=84) | `eq:supp_inclusion_exclusion` | [`prop_identification`](../lean/RenewalQEC/SyndromeIdentification.lean#L207)
S59 | [84](renewal_qec_manuscript.pdf#page=84) | `eq:noisy_cancellation` | [`prop_identification`](../lean/RenewalQEC/SyndromeIdentification.lean#L207)
S60 | [85](renewal_qec_manuscript.pdf#page=85) | `eq:supp_renewal_cone` | [`admissible_three_round_cone_iff`](../lean/RenewalQEC/SyndromeIdentification.lean#L844)
S61 | [88](renewal_qec_manuscript.pdf#page=88) | `eq:supp_eprocess` | [`Sequential.Run.test_ratio`](../lean/RenewalQEC/SequentialCoverage.lean#L95)
S62 | [88](renewal_qec_manuscript.pdf#page=88) | `eq:supp_conf_set` | [`Sequential.Run.test_ratio`](../lean/RenewalQEC/SequentialCoverage.lean#L95)
S63 | [88](renewal_qec_manuscript.pdf#page=88) | `eq:supp_risk_bound` | [`Sequential.Run.test_ratio`](../lean/RenewalQEC/SequentialCoverage.lean#L95)
S64 | [89](renewal_qec_manuscript.pdf#page=89) | `eq:main_cost_bound` | [`Sequential.S7`](../lean/RenewalQEC/SequentialCalibration.lean#L45)
S65 | [89](renewal_qec_manuscript.pdf#page=89) | `eq:supp_cost_lb` | [`Sequential.S7`](../lean/RenewalQEC/SequentialCalibration.lean#L45)
S66 | [90](renewal_qec_manuscript.pdf#page=90) | `eq:supp_uncertain_risk_bound` | [`Sequential.Run.S8_paired`](../lean/RenewalQEC/SequentialUncertain.lean#L37)
S67 | [90](renewal_qec_manuscript.pdf#page=90) | `eq:supp_alpha_total` | [`Sequential.Run.S8_paired`](../lean/RenewalQEC/SequentialUncertain.lean#L37)
S68 | [91](renewal_qec_manuscript.pdf#page=91) | `eq:supp_ref_disagreement` | [`Sequential.S4_deployment`](../lean/RenewalQEC/SequentialValidation.lean#L23)
S69 | [94](renewal_qec_manuscript.pdf#page=94) | `eq:supp_posterior_decoder` | [`exists_bayesOptimal_decoder`](../lean/RenewalQEC/MathlibExt/BayesDecision.lean#L171)
S70 | [94](renewal_qec_manuscript.pdf#page=94) | `eq:supp_expected_regret` | [`exists_bayesOptimal_decoder`](../lean/RenewalQEC/MathlibExt/BayesDecision.lean#L171)
S71 | [94](renewal_qec_manuscript.pdf#page=94) | `eq:supp_cost_model` | [`Methods.Acquisition.unchanged`](../lean/RenewalQEC/MethodsAcquisition.lean#L67)
S72 | [94](renewal_qec_manuscript.pdf#page=94) | `eq:supp_acquisition` | [`Methods.Acquisition.unchanged`](../lean/RenewalQEC/MethodsAcquisition.lean#L67)
S73 | [113](renewal_qec_manuscript.pdf#page=113) | `eq:supp_delta_reset` | [`Methods.Scores.reset_identity`](../lean/RenewalQEC/MethodsEmpirical.lean#L108)
