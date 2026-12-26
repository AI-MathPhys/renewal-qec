# Reproduce the figures

[Main figures](#main-text) · [Supplementary figures](#supplementary-information) · [Verification](#verification) · [Paper](../manuscript/renewal_qec_manuscript.pdf) · [Tables and experiments](../REPRODUCIBILITY.md)

The PDFs in this folder are the original artwork. The commands below read the numerical results included in the repository. You can redraw every figure without downloading device records or rerunning simulations.

## Getting started

From the repository root, use a fresh Python 3.10 or later environment. Run both plotting scripts to redraw everything, or use the individual commands below.

```sh
python -m pip install -e ".[plot]"
python scripts/make_main_figures.py
python scripts/make_supplementary_figures.py
```

The scripts write six main PDFs, fifteen supplementary PDFs and a PNG preview of Figure 1 to `figures_reproduced/`. For a subset, pass several printed numbers to the same command, for example `--figures S3 S10 S15`. For the filenames used by the [LaTeX source](https://doi.org/10.5281/zenodo.25617003), add `--latex-names --out-dir latex_replots` to the supplementary command.

All six main figures and Figures S5 and S7 use the paper’s layouts. The other thirteen supplementary plots can differ in labels, typography and layout. To use the exact artwork, follow the PDF links below.

Each entry lists the data read by the plotting script. The experiment links show how those results were obtained or checked. For full reruns, see [simulation and hardware inputs](../REPRODUCIBILITY.md#processed-batches-and-raw-records).

## Main text

[1](#figure-1) · [2](#figure-2) · [3](#figure-3) · [4](#figure-4) · [5](#figure-5) · [6](#figure-6)

### Figure 1

**Relative decoding loss at low fault rates.** [PDF](fig1_witness.pdf) · [Page 3](../manuscript/renewal_qec_manuscript.pdf#page=3)

```sh
python scripts/make_main_figures.py --figures 1
```

- Plotting code — [make_main_figures.py](../scripts/make_main_figures.py) · [plot_calibration_limits.py](../scripts/plot_calibration_limits.py)
- Data — [general_theory_and_calibration.json](../results/general_theory_and_calibration.json)
- Experiments — [01_exact_theory_and_witness.py](../experiments/01_exact_theory_and_witness.py) · [02_general_theory_and_mle.py](../experiments/02_general_theory_and_mle.py)

The plotting code also evaluates the three-round example with rational arithmetic. [Run the same example](../examples/01_ambiguity.py) to see both posterior probabilities.

### Figure 2

**Temporal ambiguity with bursts, readout errors and correlated faults.** [PDF](fig2_general_theory.pdf) · [Page 5](../manuscript/renewal_qec_manuscript.pdf#page=5)

```sh
python scripts/make_main_figures.py --figures 2
```

- Plotting code — [make_main_figures.py](../scripts/make_main_figures.py) · [plot_calibration_limits.py](../scripts/plot_calibration_limits.py)
- Data — [burst_comparison.csv](../results/burst_comparison.csv) · [noisy_and_correlated_theory.json](../results/noisy_and_correlated_theory.json) · [spatial_mechanism_transition.json](../results/spatial_mechanism_transition.json) · [circuit_level_robustness.json](../results/circuit_level_robustness.json)
- Experiments — [burst_control.py](../experiments/burst_control.py) · [20_noisy_and_correlated_theory.py](../experiments/20_noisy_and_correlated_theory.py) · [21_circuit_level_robustness.py](../experiments/21_circuit_level_robustness.py) · [22_spatial_mechanism_transition.py](../experiments/22_spatial_mechanism_transition.py)

Panel b and the unnumbered table in A.6.2 share a burst calculation. Run `python experiments/burst_control.py --comparison` to print the matched comparison. The [risk grid](../results/burst_results.csv) provides an independent check.

### Figure 3

**Spatial evidence can resolve uncertainty about a temporal dependence while the decoder still needs to represent it.** [PDF](fig3_memory_hierarchy.pdf) · [Page 9](../manuscript/renewal_qec_manuscript.pdf#page=9)

```sh
python scripts/make_main_figures.py --figures 3
```

- Plotting code — [make_main_figures.py](../scripts/make_main_figures.py) · [plot_theorem3.py](../scripts/plot_theorem3.py)
- Data — [interval.csv](../results/theorem3/interval.csv) · [budgets.csv](../results/theorem3/budgets.csv) · [pairs.csv](../results/theorem3/pairs.csv) · [truncation_risks.csv](../results/truncation_risks.csv) · [ibm_paired.csv](../results/theorem3/ibm_paired.csv) · [ibm_summary.csv](../results/theorem3/ibm_summary.csv)
- Experiments — [interval.py](../experiments/theorem3/interval.py) · [budgets.py](../experiments/theorem3/budgets.py) · [check_truncation.py](../experiments/check_truncation.py) · [ibm.py](../experiments/theorem3/ibm.py)

Panels a–d use ideal repetition checks. Panels e–f add synthetic faults to archived IBM records. See the [distance and calibration calculations](../experiments/theorem3/README.md).

### Figure 4

**Retaining temporal fault information changes the scaling of logical error suppression.** [PDF](fig4_scaling_phase_diagram.pdf) · [Page 12](../manuscript/renewal_qec_manuscript.pdf#page=12)

```sh
python scripts/make_main_figures.py --figures 4
```

- Plotting code — [make_main_figures.py](../scripts/make_main_figures.py)
- Data — [scaling_phase_diagram.json](../results/scaling_phase_diagram.json) · [threshold_fss_validation.json](../results/threshold_fss_validation.json)
- Experiments — [06_scaling_and_fss_thresholds.py](../experiments/06_scaling_and_fss_thresholds.py)

### Figure 5

**How the stopping rule affects calibration cost.** [PDF](fig5_decision_calibration.pdf) · [Page 14](../manuscript/renewal_qec_manuscript.pdf#page=14)

```sh
python scripts/make_main_figures.py --figures 5
```

- Plotting code — [make_main_figures.py](../scripts/make_main_figures.py) · [plot_calibration_hardware.py](../scripts/plot_calibration_hardware.py)
- Data — [adaptive_repetition.json](../results/adaptive_repetition.json) · [robust_adaptive_calibration.json](../results/robust_adaptive_calibration.json) · [adaptive_surface_code.json](../results/adaptive_surface_code.json) · [risk_matrix_and_info_bounds.json](../results/risk_matrix_and_info_bounds.json)
- Experiments — [10_adaptive_repetition.py](../experiments/10_adaptive_repetition.py) · [11_adaptive_surface_code.py](../experiments/11_adaptive_surface_code.py) · [15_robust_adaptive_calibration.py](../experiments/15_robust_adaptive_calibration.py) · [16_risk_matrix_and_info_lower_bound.py](../experiments/16_risk_matrix_and_info_lower_bound.py)

### Figure 6

**Measurement architecture and the value of temporal edges at a fixed budget.** [PDF](fig6_experimental_hardware.pdf) · [Page 16](../manuscript/renewal_qec_manuscript.pdf#page=16)

```sh
python scripts/make_main_figures.py --figures 6
```

- Plotting code — [make_main_figures.py](../scripts/make_main_figures.py) · [plot_calibration_hardware.py](../scripts/plot_calibration_hardware.py)
- Data — [nested_cross_hardware.json](../results/nested_cross_hardware.json) · [rigetti_reset_intervention.json](../results/rigetti_reset_intervention.json) · [hardware_readout_degradation.json](../results/hardware_readout_degradation.json) · [hardware_geometry_selection.json](../results/hardware_geometry_selection.json) · [ibm_transfer.json](../results/ibm_transfer/ibm_transfer.json)
- Experiments — [17_nested_cross_hardware.py](../experiments/17_nested_cross_hardware.py) · [18_rigetti_reset_intervention.py](../experiments/18_rigetti_reset_intervention.py) · [23_hardware_readout_degradation.py](../experiments/23_hardware_readout_degradation.py) · [24_hardware_geometry_selection.py](../experiments/24_hardware_geometry_selection.py) · [ibm_transfer.py](../experiments/ibm_transfer.py)

Panel f and Table S15 use the same 53 IBM jobs. The [job counts](../results/ibm_transfer/jobs.csv) support the [independent check](../tests/test_ibm_panel.py) of the plotted summary. See the [IBM protocol](../experiments/ibm_transfer.md) for the two averaging conventions.

## Supplementary information

[S1](#figure-s1) · [S2](#figure-s2) · [S3](#figure-s3) · [S4](#figure-s4) · [S5](#figure-s5) · [S6](#figure-s6) · [S7](#figure-s7) · [S8](#figure-s8) · [S9](#figure-s9) · [S10](#figure-s10) · [S11](#figure-s11) · [S12](#figure-s12) · [S13](#figure-s13) · [S14](#figure-s14) · [S15](#figure-s15)

### Figure S1

**Suppressed immediate recurrence changes the optimal logical recovery.** [PDF](figS1_recurrence_switching.pdf) · [Page 31](../manuscript/renewal_qec_manuscript.pdf#page=31)

```sh
python scripts/make_supplementary_figures.py --figures S1
```

- Plotting code — [make_supplementary_figures.py](../scripts/make_supplementary_figures.py)
- Data — [general_theory_and_calibration.json](../results/general_theory_and_calibration.json)
- Experiments — [02_general_theory_and_mle.py](../experiments/02_general_theory_and_mle.py)

### Figure S2

**Numerical verification across single- and multi-logical CSS codes.** [PDF](figS2_css_verification.pdf) · [Page 48](../manuscript/renewal_qec_manuscript.pdf#page=48)

```sh
python scripts/make_supplementary_figures.py --figures S2
```

- Plotting code — [make_supplementary_figures.py](../scripts/make_supplementary_figures.py)
- Data — [validation_css_burst_bootstrap.json](../results/validation_css_burst_bootstrap.json) · [multilogical_css_qldpc.json](../results/multilogical_css_qldpc.json) · [general_theory_and_calibration.json](../results/general_theory_and_calibration.json)
- Experiments — [03_css_and_qldpc_verification.py](../experiments/03_css_and_qldpc_verification.py) · [02_general_theory_and_mle.py](../experiments/02_general_theory_and_mle.py)

### Figure S3

**Readout and spatial perturbations of the calibration obstruction.** [PDF](figS3_noisy_and_correlated_theory.pdf) · [Page 50](../manuscript/renewal_qec_manuscript.pdf#page=50)

```sh
python scripts/make_supplementary_figures.py --figures S3
```

- Plotting code — [make_supplementary_figures.py](../scripts/make_supplementary_figures.py)
- Data — [noisy_and_correlated_theory.json](../results/noisy_and_correlated_theory.json)
- Experiments — [20_noisy_and_correlated_theory.py](../experiments/20_noisy_and_correlated_theory.py)
- LaTeX filename — `figS14_noisy_and_correlated_theory.pdf`

### Figure S4

**Circuit noise and spatially correlated pairs.** [PDF](figS4_circuit_and_spatial_transition.pdf) · [Page 51](../manuscript/renewal_qec_manuscript.pdf#page=51)

```sh
python scripts/make_supplementary_figures.py --figures S4
```

- Plotting code — [make_supplementary_figures.py](../scripts/make_supplementary_figures.py)
- Data — [circuit_level_robustness.json](../results/circuit_level_robustness.json) · [spatial_mechanism_transition.json](../results/spatial_mechanism_transition.json)
- Experiments — [21_circuit_level_robustness.py](../experiments/21_circuit_level_robustness.py) · [22_spatial_mechanism_transition.py](../experiments/22_spatial_mechanism_transition.py)
- LaTeX filename — `figS15_circuit_and_spatial_transition.pdf`

### Figure S5

**Finite-distance costs of a fixed decoder and of limited calibration.** [PDF](figS5_uniform_controls.pdf) · [Page 68](../manuscript/renewal_qec_manuscript.pdf#page=68)

```sh
python scripts/make_supplementary_figures.py --figures S5
```

- Plotting code — [make_supplementary_figures.py](../scripts/make_supplementary_figures.py) · [plot_theorem3.py](../scripts/plot_theorem3.py)
- Data — [interval.csv](../results/theorem3/interval.csv) · [budgets.csv](../results/theorem3/budgets.csv)
- Experiments — [interval.py](../experiments/theorem3/interval.py) · [budgets.py](../experiments/theorem3/budgets.py)
- LaTeX filename — `figS_uniform_controls.pdf`

### Figure S6

**Statistical reliability of syndrome-based temporal fault identification.** [PDF](figS6_calibration_reliability.pdf) · [Page 86](../manuscript/renewal_qec_manuscript.pdf#page=86)

```sh
python scripts/make_supplementary_figures.py --figures S6
```

- Plotting code — [make_supplementary_figures.py](../scripts/make_supplementary_figures.py)
- Data — [validation_css_burst_bootstrap.json](../results/validation_css_burst_bootstrap.json) · [general_theory_and_calibration.json](../results/general_theory_and_calibration.json)
- Experiments — [02_general_theory_and_mle.py](../experiments/02_general_theory_and_mle.py) · [03_css_and_qldpc_verification.py](../experiments/03_css_and_qldpc_verification.py)
- LaTeX filename — `figS3_calibration_reliability.pdf`

### Figure S7

**Logical error under temporal truncation in rotated surface codes.** [PDF](figS7_exact_bayes_validation.pdf) · [Page 98](../manuscript/renewal_qec_manuscript.pdf#page=98)

```sh
python scripts/make_supplementary_figures.py --figures S7
```

- Plotting code — [make_supplementary_figures.py](../scripts/make_supplementary_figures.py) · [plot_theorem3.py](../scripts/plot_theorem3.py)
- Data — [exact_bayes_d3_validation.json](../results/exact_bayes_d3_validation.json) · [memory_hierarchy_summary.json](../results/memory_hierarchy_summary.json)
- Experiments — [04_exact_bayes_d3_surface.py](../experiments/04_exact_bayes_d3_surface.py) · [05_memory_hierarchy.py](../experiments/05_memory_hierarchy.py)
- LaTeX filename — `figS6_exact_bayes_validation.pdf`

The first two panels compare exact and approximate decoding. The remaining four panels show how the logical error rate changes with distance in four simulated noise regimes.

### Figure S8

**Sensitivity of the effective decoding crossover to scaling assumptions.** [PDF](figS8_threshold_robustness.pdf) · [Page 102](../manuscript/renewal_qec_manuscript.pdf#page=102)

```sh
python scripts/make_supplementary_figures.py --figures S8
```

- Plotting code — [make_supplementary_figures.py](../scripts/make_supplementary_figures.py)
- Data — [threshold_fss_validation.json](../results/threshold_fss_validation.json)
- Experiments — [06_scaling_and_fss_thresholds.py](../experiments/06_scaling_and_fss_thresholds.py)
- LaTeX filename — `figS4_threshold_robustness.pdf`

### Figure S9

**Memory-dependent logical error suppression across code geometries and noise regimes.** [PDF](figS9_geometry_and_suppression.pdf) · [Page 103](../manuscript/renewal_qec_manuscript.pdf#page=103)

```sh
python scripts/make_supplementary_figures.py --figures S9
```

- Plotting code — [make_supplementary_figures.py](../scripts/make_supplementary_figures.py)
- Data — [scaling_phase_diagram.json](../results/scaling_phase_diagram.json) · [threshold_fss_validation.json](../results/threshold_fss_validation.json)
- Experiments — [06_scaling_and_fss_thresholds.py](../experiments/06_scaling_and_fss_thresholds.py)
- LaTeX filename — `figS5_geometry_and_suppression.pdf`

### Figure S10

**Temporal information improves logical recovery in both renewal and hidden Markov representations.** [PDF](figS10_matched_memory_models.pdf) · [Page 104](../manuscript/renewal_qec_manuscript.pdf#page=104)

```sh
python scripts/make_supplementary_figures.py --figures S10
```

- Plotting code — [make_supplementary_figures.py](../scripts/make_supplementary_figures.py)
- Data — [expanded_replay_summary.json](../results/expanded_replay_summary.json)
- Experiments — [07_matched_replay_and_mismatch.py](../experiments/07_matched_replay_and_mismatch.py)
- LaTeX filename — `figS6_matched_memory_models.pdf`

### Figure S11

**Sequential calibration under model uncertainty.** [PDF](figS11_calibration_reliability_and_robustness.pdf) · [Page 109](../manuscript/renewal_qec_manuscript.pdf#page=109)

```sh
python scripts/make_supplementary_figures.py --figures S11
```

- Plotting code — [make_supplementary_figures.py](../scripts/make_supplementary_figures.py)
- Data — [adaptive_robustness.json](../results/adaptive_robustness.json) · [robust_adaptive_calibration.json](../results/robust_adaptive_calibration.json)
- Experiments — [13_adaptive_robustness.py](../experiments/13_adaptive_robustness.py) · [15_robust_adaptive_calibration.py](../experiments/15_robust_adaptive_calibration.py)
- LaTeX filename — `figS9_calibration_reliability_and_robustness.pdf`

### Figure S12

**Calibration costs and uncertainty in logical risk.** [PDF](figS12_calibration_cost_and_risk_bounds.pdf) · [Page 109](../manuscript/renewal_qec_manuscript.pdf#page=109)

```sh
python scripts/make_supplementary_figures.py --figures S12
```

- Plotting code — [make_supplementary_figures.py](../scripts/make_supplementary_figures.py)
- Data — [adaptive_repetition.json](../results/adaptive_repetition.json) · [risk_matrix_and_info_bounds.json](../results/risk_matrix_and_info_bounds.json)
- Experiments — [10_adaptive_repetition.py](../experiments/10_adaptive_repetition.py) · [16_risk_matrix_and_info_lower_bound.py](../experiments/16_risk_matrix_and_info_lower_bound.py)
- LaTeX filename — `figS10_calibration_cost_and_risk_bounds.pdf`

### Figure S13

**Readout perturbations and sparse graph selection.** [PDF](figS13_hardware_readout_and_geometry.pdf) · [Page 116](../manuscript/renewal_qec_manuscript.pdf#page=116)

```sh
python scripts/make_supplementary_figures.py --figures S13
```

- Plotting code — [make_supplementary_figures.py](../scripts/make_supplementary_figures.py)
- Data — [hardware_readout_degradation.json](../results/hardware_readout_degradation.json) · [hardware_geometry_selection.json](../results/hardware_geometry_selection.json)
- Experiments — [23_hardware_readout_degradation.py](../experiments/23_hardware_readout_degradation.py) · [24_hardware_geometry_selection.py](../experiments/24_hardware_geometry_selection.py)
- LaTeX filename — `figS16_hardware_readout_and_geometry.pdf`

### Figure S14

**The value of temporal information in experimental quantum memories depends on the logical task and existing noise model.** [PDF](figS14_hardware_transfer.pdf) · [Page 120](../manuscript/renewal_qec_manuscript.pdf#page=120)

```sh
python scripts/make_supplementary_figures.py --figures S14
```

- Plotting code — [make_supplementary_figures.py](../scripts/make_supplementary_figures.py)
- Data — [hardware_joint_temporal.json](../results/hardware_joint_temporal.json) · [extended_hardware_summary.json](../results/extended_hardware_summary.json) · [hardware_transfer_summary.json](../results/hardware_transfer_summary.json) · [validation_css_burst_bootstrap.json](../results/validation_css_burst_bootstrap.json)
- Experiments — [08_hardware_transfer_and_bursts.py](../experiments/08_hardware_transfer_and_bursts.py) · [09_hardware_raw_willow.py](../experiments/09_hardware_raw_willow.py)
- LaTeX filename — `fig5_hardware_transfer.pdf`

### Figure S15

**Circuit-aware statistical and decision-sensitive characterization of temporal information.** [PDF](figS15_cross_hardware_characterization.pdf) · [Page 121](../manuscript/renewal_qec_manuscript.pdf#page=121)

```sh
python scripts/make_supplementary_figures.py --figures S15
```

- Plotting code — [make_supplementary_figures.py](../scripts/make_supplementary_figures.py)
- Data — [cross_hardware_validation.json](../results/cross_hardware_validation.json) · [conditional_hardware_prediction.json](../results/conditional_hardware_prediction.json) · [hardware_geometry_selection.json](../results/hardware_geometry_selection.json)
- Experiments — [14_cross_hardware_benchmark.py](../experiments/14_cross_hardware_benchmark.py) · [19_conditional_hardware_prediction.py](../experiments/19_conditional_hardware_prediction.py) · [24_hardware_geometry_selection.py](../experiments/24_hardware_geometry_selection.py)
- LaTeX filename — `figS11_cross_hardware_characterization.pdf`

## Verification

To check the original PDFs against the graphics embedded in the manuscript and test the calculations behind Figures 2, 3, 6, S5 and S7, run these commands from the repository root.

```sh
python -m pip install -e ".[all]"
python scripts/check_paper.py --embedded
python -m pytest -q tests/test_burst_control.py tests/test_ibm_panel.py tests/test_theorem3_figures.py
```

The embedded check compares the reference artwork with the paper. A regenerated PDF can have different bytes across plotting environments.
