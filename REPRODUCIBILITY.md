# Reproducing the paper

[Manuscript](manuscript/renewal_qec_manuscript.pdf) · [Source b9100cd](https://github.com/Aurelien-Pelissier/renewal-quantum-error-latex/tree/b9100cda7228fc774ec0b08ec36bd39ae304df77) · [Page index](manuscript/INDEX.md) · [Library examples](src/renewal_qec/README.md) · [Lean coverage](lean/CURRENT.md)

The 123-page PDF was built from the pinned `main.tex` using pdfLaTeX and both BibTeX units. The source repository’s committed `main.pdf` and `generate_figures.py` do not track that TeX. Use this checkout for the paper and plotting commands. The PDF, 21 figures, 17 typeset table extracts and 52 JSON or CSV inputs are in this checkout. No hardware access or downloads are needed to inspect them, redraw the figures or generate the analysis tables. The [manifest](manuscript/paper.json) records hashes, LaTeX labels, PDF destinations and printed numbers.

## Zenodo data release

[Version 2.0.0](https://doi.org/10.5281/zenodo.25613849) preserves [commit 88766f5](https://github.com/AI-MathPhys/renewal-qec/tree/88766f58daaef6655fe301f74703bc3c79a77155). Start with the main ZIP. Add the other archives only for the experiments you want to replay.

| File | Contents |
| --- | --- |
| [renewal-qec-data-v2.0.0.zip](https://zenodo.org/records/25613849/files/renewal-qec-data-v2.0.0.zip) | Paper and LaTeX build inputs, figures, proofs, software distributions, results and processed batches |
| [renewal-qec-replay-v2.0.0.zip](https://zenodo.org/records/25613849/files/renewal-qec-replay-v2.0.0.zip) | Circuit records, fits, predictions and original decoder implementation |
| [Hardware ZIP parts .001–.030](https://doi.org/10.5281/zenodo.25613849) | Selected Google, IBM and Rigetti inputs, about 3 GB in total |

Download [SHA256SUMS.txt](https://zenodo.org/records/25613849/files/SHA256SUMS.txt) and [ZENODO_README.md](https://zenodo.org/records/25613849/files/ZENODO_README.md) alongside the archives. Run `sha256sum -c --ignore-missing SHA256SUMS.txt` in that directory and check that each downloaded file reports OK. For hardware replay, download all 30 numbered parts and [join_hardware.py](https://zenodo.org/records/25613849/files/join_hardware.py) alongside SHA256SUMS.txt. Run `python join_hardware.py` with Python 3.10 or later. The script checks each part and the reconstructed ZIP. Allow an additional 3 GB of disk space. Extract the main, replay and reconstructed hardware ZIPs as needed into one new directory. Run `make -C latex` there to build the paper. The [concept DOI](https://doi.org/10.5281/zenodo.25070104) covers all versions.

## Installation

Use Python 3.10 or later. From the repository root create and activate a virtual environment, then install the project.

```sh
python -m venv .venv
# Linux or macOS
source .venv/bin/activate
# Windows PowerShell users run .\.venv\Scripts\Activate.ps1 instead
python -m pip install -e ".[all]"
renewal-qec info
```

The `plot` extra suffices for plots. The `dev` extra includes the PDF checker, pandas and pytest. The `circuit` extra adds Stim and the decoder backends. `all` combines the three. [requirements-lock.txt](requirements-lock.txt) records the original batch environment. Use the separate [numerics instructions](experiments/theorem3/README.md#reproduce) for the recorded interval scan environment. Exact arithmetic and independently checked table entries are distinguished from floating-point estimates.

## Figures and tables

```sh
python scripts/check_paper.py --embedded
python scripts/make_main_figures.py
python scripts/make_supplementary_figures.py
python scripts/make_supplementary_tables.py --out-dir tables_reproduced --latex
```

The PDF check compares the graphics streams of the 21 [reference PDFs](figures/README.md) with their embedded forms and checks destination pages. It also checks the README title and abstract, source pins, input hashes, table comparisons and proof links. The unnumbered table in A.6.2 has a separate check of all 36 displayed percentages, including exact zeros. Omit `--embedded` for the lightweight checks.

The plotting commands draw independent plots from the numerical inputs. They write six main and fifteen supplementary PDFs plus a PNG preview into `figures_reproduced/`. All main figures and S5 and S7 use the manuscript plotting layouts. The other thirteen supplementary figures are independent replots with differences in labeling, annotations and layout. PDF bytes can vary across software versions. Use `figures/` for exact copies. To supply the supplementary filenames used by `main.tex`, add `--latex-names --out-dir latex_replots` to the supplementary command. The [gallery](figures/README.md) maps both naming conventions.

For selected panels or tables, use the printed numbers. Table S2 gives the calibration ladder and S3 compares deployment rules. The supplementary figure sequence ends at S15. The optional standalone IBM panels can be drawn with `python scripts/plot_theorem3.py --figures S16`.

```sh
python scripts/make_main_figures.py --figures 1 4
python scripts/make_supplementary_figures.py --figures S3 S10 S15
python scripts/make_supplementary_tables.py --tables S2 S15 --out-dir tables_reproduced --latex
```

The [table extracts](manuscript/tables) preserve the paper’s TeX blocks and require its preamble. The [analysis exporter](scripts/make_supplementary_tables.py) generates Markdown and LaTeX for S1–S16. Several exports include extra diagnostics or subsets. The [index](manuscript/INDEX.md#tables) states which printed fields are compared. Table 1 lists original data sources.

## Figure inputs

The first script in each row is the plotting command. Helper modules implement individual panels. The experiment scripts in the last column produce or analyze the inputs. Some require processed batches or raw records as described below.

Figure | Plotting scripts | Inputs | Experiments
---|---|---|---
| **Fig. 1** | [make_main_figures](scripts/make_main_figures.py) · [plot_calibration_limits](scripts/plot_calibration_limits.py) | [general_theory_and_calibration](results/general_theory_and_calibration.json) | [01_exact_theory_and_witness](experiments/01_exact_theory_and_witness.py) · [02_general_theory_and_mle](experiments/02_general_theory_and_mle.py) |
| **Fig. 2** | [make_main_figures](scripts/make_main_figures.py) · [plot_calibration_limits](scripts/plot_calibration_limits.py) | [burst_comparison](results/burst_comparison.csv) · [burst_results](results/burst_results.csv) · [noisy_and_correlated_theory](results/noisy_and_correlated_theory.json) · [spatial_mechanism_transition](results/spatial_mechanism_transition.json) · [circuit_level_robustness](results/circuit_level_robustness.json) | [burst_control](experiments/burst_control.py) · [20_noisy_and_correlated_theory](experiments/20_noisy_and_correlated_theory.py) · [21_circuit_level_robustness](experiments/21_circuit_level_robustness.py) · [22_spatial_mechanism_transition](experiments/22_spatial_mechanism_transition.py) |
| **Fig. 3** | [make_main_figures](scripts/make_main_figures.py) · [plot_theorem3](scripts/plot_theorem3.py) | [interval](results/theorem3/interval.csv) · [budgets](results/theorem3/budgets.csv) · [pairs](results/theorem3/pairs.csv) · [truncation_risks](results/truncation_risks.csv) · [ibm_paired](results/theorem3/ibm_paired.csv) · [ibm_summary](results/theorem3/ibm_summary.csv) | [interval](experiments/theorem3/interval.py) · [budgets](experiments/theorem3/budgets.py) · [check_truncation](experiments/check_truncation.py) · [ibm](experiments/theorem3/ibm.py) |
| **Fig. 4** | [make_main_figures](scripts/make_main_figures.py) | [scaling_phase_diagram](results/scaling_phase_diagram.json) · [threshold_fss_validation](results/threshold_fss_validation.json) | [06_scaling_and_fss_thresholds](experiments/06_scaling_and_fss_thresholds.py) |
| **Fig. 5** | [make_main_figures](scripts/make_main_figures.py) · [plot_calibration_hardware](scripts/plot_calibration_hardware.py) | [adaptive_repetition](results/adaptive_repetition.json) · [robust_adaptive_calibration](results/robust_adaptive_calibration.json) · [adaptive_surface_code](results/adaptive_surface_code.json) · [risk_matrix_and_info_bounds](results/risk_matrix_and_info_bounds.json) | [10_adaptive_repetition](experiments/10_adaptive_repetition.py) · [11_adaptive_surface_code](experiments/11_adaptive_surface_code.py) · [15_robust_adaptive_calibration](experiments/15_robust_adaptive_calibration.py) · [16_risk_matrix_and_info_lower_bound](experiments/16_risk_matrix_and_info_lower_bound.py) |
| **Fig. 6** | [make_main_figures](scripts/make_main_figures.py) · [plot_calibration_hardware](scripts/plot_calibration_hardware.py) | [nested_cross_hardware](results/nested_cross_hardware.json) · [rigetti_reset_intervention](results/rigetti_reset_intervention.json) · [hardware_readout_degradation](results/hardware_readout_degradation.json) · [hardware_geometry_selection](results/hardware_geometry_selection.json) · [ibm_transfer](results/ibm_transfer/ibm_transfer.json) · [jobs](results/ibm_transfer/jobs.csv) | [17_nested_cross_hardware](experiments/17_nested_cross_hardware.py) · [18_rigetti_reset_intervention](experiments/18_rigetti_reset_intervention.py) · [23_hardware_readout_degradation](experiments/23_hardware_readout_degradation.py) · [24_hardware_geometry_selection](experiments/24_hardware_geometry_selection.py) · [ibm_transfer](experiments/ibm_transfer.py) |
| **Fig. S1** | [make_supplementary_figures](scripts/make_supplementary_figures.py) | [general_theory_and_calibration](results/general_theory_and_calibration.json) | [02_general_theory_and_mle](experiments/02_general_theory_and_mle.py) |
| **Fig. S2** | [make_supplementary_figures](scripts/make_supplementary_figures.py) | [validation_css_burst_bootstrap](results/validation_css_burst_bootstrap.json) · [multilogical_css_qldpc](results/multilogical_css_qldpc.json) · [general_theory_and_calibration](results/general_theory_and_calibration.json) | [03_css_and_qldpc_verification](experiments/03_css_and_qldpc_verification.py) · [02_general_theory_and_mle](experiments/02_general_theory_and_mle.py) |
| **Fig. S3** | [make_supplementary_figures](scripts/make_supplementary_figures.py) | [noisy_and_correlated_theory](results/noisy_and_correlated_theory.json) | [20_noisy_and_correlated_theory](experiments/20_noisy_and_correlated_theory.py) |
| **Fig. S4** | [make_supplementary_figures](scripts/make_supplementary_figures.py) | [circuit_level_robustness](results/circuit_level_robustness.json) · [spatial_mechanism_transition](results/spatial_mechanism_transition.json) | [21_circuit_level_robustness](experiments/21_circuit_level_robustness.py) · [22_spatial_mechanism_transition](experiments/22_spatial_mechanism_transition.py) |
| **Fig. S5** | [make_supplementary_figures](scripts/make_supplementary_figures.py) · [plot_theorem3](scripts/plot_theorem3.py) | [interval](results/theorem3/interval.csv) · [budgets](results/theorem3/budgets.csv) | [interval](experiments/theorem3/interval.py) · [budgets](experiments/theorem3/budgets.py) |
| **Fig. S6** | [make_supplementary_figures](scripts/make_supplementary_figures.py) | [validation_css_burst_bootstrap](results/validation_css_burst_bootstrap.json) · [general_theory_and_calibration](results/general_theory_and_calibration.json) | [02_general_theory_and_mle](experiments/02_general_theory_and_mle.py) · [03_css_and_qldpc_verification](experiments/03_css_and_qldpc_verification.py) |
| **Fig. S7** | [make_supplementary_figures](scripts/make_supplementary_figures.py) · [plot_theorem3](scripts/plot_theorem3.py) | [exact_bayes_d3_validation](results/exact_bayes_d3_validation.json) · [memory_hierarchy_summary](results/memory_hierarchy_summary.json) | [04_exact_bayes_d3_surface](experiments/04_exact_bayes_d3_surface.py) · [05_memory_hierarchy](experiments/05_memory_hierarchy.py) |
| **Fig. S8** | [make_supplementary_figures](scripts/make_supplementary_figures.py) | [threshold_fss_validation](results/threshold_fss_validation.json) | [06_scaling_and_fss_thresholds](experiments/06_scaling_and_fss_thresholds.py) |
| **Fig. S9** | [make_supplementary_figures](scripts/make_supplementary_figures.py) | [scaling_phase_diagram](results/scaling_phase_diagram.json) · [threshold_fss_validation](results/threshold_fss_validation.json) | [06_scaling_and_fss_thresholds](experiments/06_scaling_and_fss_thresholds.py) |
| **Fig. S10** | [make_supplementary_figures](scripts/make_supplementary_figures.py) | [expanded_replay_summary](results/expanded_replay_summary.json) | [07_matched_replay_and_mismatch](experiments/07_matched_replay_and_mismatch.py) |
| **Fig. S11** | [make_supplementary_figures](scripts/make_supplementary_figures.py) | [adaptive_robustness](results/adaptive_robustness.json) · [robust_adaptive_calibration](results/robust_adaptive_calibration.json) | [13_adaptive_robustness](experiments/13_adaptive_robustness.py) · [15_robust_adaptive_calibration](experiments/15_robust_adaptive_calibration.py) |
| **Fig. S12** | [make_supplementary_figures](scripts/make_supplementary_figures.py) | [adaptive_repetition](results/adaptive_repetition.json) · [risk_matrix_and_info_bounds](results/risk_matrix_and_info_bounds.json) | [10_adaptive_repetition](experiments/10_adaptive_repetition.py) · [16_risk_matrix_and_info_lower_bound](experiments/16_risk_matrix_and_info_lower_bound.py) |
| **Fig. S13** | [make_supplementary_figures](scripts/make_supplementary_figures.py) | [hardware_readout_degradation](results/hardware_readout_degradation.json) · [hardware_geometry_selection](results/hardware_geometry_selection.json) | [23_hardware_readout_degradation](experiments/23_hardware_readout_degradation.py) · [24_hardware_geometry_selection](experiments/24_hardware_geometry_selection.py) |
| **Fig. S14** | [make_supplementary_figures](scripts/make_supplementary_figures.py) | [hardware_joint_temporal](results/hardware_joint_temporal.json) · [extended_hardware_summary](results/extended_hardware_summary.json) · [hardware_transfer_summary](results/hardware_transfer_summary.json) · [validation_css_burst_bootstrap](results/validation_css_burst_bootstrap.json) | [08_hardware_transfer_and_bursts](experiments/08_hardware_transfer_and_bursts.py) · [09_hardware_raw_willow](experiments/09_hardware_raw_willow.py) |
| **Fig. S15** | [make_supplementary_figures](scripts/make_supplementary_figures.py) | [cross_hardware_validation](results/cross_hardware_validation.json) · [conditional_hardware_prediction](results/conditional_hardware_prediction.json) · [hardware_geometry_selection](results/hardware_geometry_selection.json) | [14_cross_hardware_benchmark](experiments/14_cross_hardware_benchmark.py) · [19_conditional_hardware_prediction](experiments/19_conditional_hardware_prediction.py) · [24_hardware_geometry_selection](experiments/24_hardware_geometry_selection.py) |

Figure 1 also uses the rational three-round witness. Figure 2b and the unnumbered table in A.6.2 use the same [burst enumeration](experiments/burst_control.py). Figure 3 uses ideal repetition checks in a–d and synthetic faults added to archived IBM measurements in e–f. Figure S7 combines the exact comparison with the four simulated surface-code sweeps. Figure 6f uses the same 53-job cohort as Table S15.

To verify the matched first-order baseline, run the following commands. Both policies receive the complete test record. The grid illustrates the mechanism at selected parameters. It is separate from the hardware tests.

```sh
python experiments/burst_control.py --comparison
python -m pytest -q tests/test_burst_control.py tests/test_ibm_panel.py tests/test_theorem3_figures.py
```

## Table inputs

Table | Source | Inputs | Experiments
---|---|---|---
| **Table 1** | [TeX](manuscript/tables/table_1.tex) | Six archive identifiers | [14_cross_hardware_benchmark](experiments/14_cross_hardware_benchmark.py) |
| **Table S1** | [TeX](manuscript/tables/table_S1.tex) | [multilogical_css_qldpc](results/multilogical_css_qldpc.json) | [03_css_and_qldpc_verification](experiments/03_css_and_qldpc_verification.py) |
| **Table S2** | [TeX](manuscript/tables/table_S2.tex) | [general_theory_and_calibration](results/general_theory_and_calibration.json) | [02_general_theory_and_mle](experiments/02_general_theory_and_mle.py) |
| **Table S3** | [TeX](manuscript/tables/table_S3.tex) | [distance_readout](results/distance_readout.json) | [25_distance_readout](experiments/25_distance_readout.py) |
| **Table S4** | [TeX](manuscript/tables/table_S4.tex) | [exact_bayes_d3_validation](results/exact_bayes_d3_validation.json) | [04_exact_bayes_d3_surface](experiments/04_exact_bayes_d3_surface.py) |
| **Table S5** | [TeX](manuscript/tables/table_S5.tex) | [memory_hierarchy_summary](results/memory_hierarchy_summary.json) | [05_memory_hierarchy](experiments/05_memory_hierarchy.py) |
| **Table S6** | [TeX](manuscript/tables/table_S6.tex) | [threshold_fss_validation](results/threshold_fss_validation.json) | [06_scaling_and_fss_thresholds](experiments/06_scaling_and_fss_thresholds.py) |
| **Table S7** | [TeX](manuscript/tables/table_S7.tex) | [adaptive_repetition](results/adaptive_repetition.json) | [10_adaptive_repetition](experiments/10_adaptive_repetition.py) |
| **Table S8** | [TeX](manuscript/tables/table_S8.tex) | [adaptive_surface_code](results/adaptive_surface_code.json) | [11_adaptive_surface_code](experiments/11_adaptive_surface_code.py) |
| **Table S9** | [TeX](manuscript/tables/table_S9.tex) | [risk_matrix_and_info_bounds](results/risk_matrix_and_info_bounds.json) · [witness_tolerance_check](results/witness_tolerance_check.json) | [16_risk_matrix_and_info_lower_bound](experiments/16_risk_matrix_and_info_lower_bound.py) · [witness_tolerance_check](experiments/witness_tolerance_check.py) |
| **Table S10** | [TeX](manuscript/tables/table_S10.tex) | [risk_matrix_and_info_bounds](results/risk_matrix_and_info_bounds.json) | [16_risk_matrix_and_info_lower_bound](experiments/16_risk_matrix_and_info_lower_bound.py) |
| **Table S11** | [TeX](manuscript/tables/table_S11.tex) | [robust_adaptive_calibration](results/robust_adaptive_calibration.json) | [15_robust_adaptive_calibration](experiments/15_robust_adaptive_calibration.py) |
| **Table S12** | [TeX](manuscript/tables/table_S12.tex) | [nested_cross_hardware](results/nested_cross_hardware.json) | [17_nested_cross_hardware](experiments/17_nested_cross_hardware.py) |
| **Table S13** | [TeX](manuscript/tables/table_S13.tex) | [rigetti_reset_intervention](results/rigetti_reset_intervention.json) | [18_rigetti_reset_intervention](experiments/18_rigetti_reset_intervention.py) |
| **Table S14** | [TeX](manuscript/tables/table_S14.tex) | [hardware_geometry_selection](results/hardware_geometry_selection.json) | [24_hardware_geometry_selection](experiments/24_hardware_geometry_selection.py) |
| **Table S15** | [TeX](manuscript/tables/table_S15.tex) | [ibm_transfer](results/ibm_transfer/ibm_transfer.json) · [summary](results/ibm_transfer/summary.json) · [jobs](results/ibm_transfer/jobs.csv) | [ibm_transfer](experiments/ibm_transfer.py) · [summarize_ibm_transfer](experiments/summarize_ibm_transfer.py) |
| **Table S16** | [TeX](manuscript/tables/table_S16.tex) | [validation_css_burst_bootstrap](results/validation_css_burst_bootstrap.json) | [08_hardware_transfer_and_bursts](experiments/08_hardware_transfer_and_bursts.py) |

## Calculations and experiments

Run from the repository root. Use a separate checkout for full reruns because many experiment drivers write to `results/`. Preserve the tracked inputs for the integrity checks. A quick run exercises the implementation with smaller settings. A full simulation requires the study settings, seeds and batches described in the driver.

| Paper | Procedure |
| --- | --- |
| A · Window ambiguity, CSS and noise | `renewal-qec verify-theory --p 0.001 --max-k 3`, `renewal-qec check-css --code toric --param 3` and `python experiments/burst_control.py --witness`. Run experiments 02, 03, 20 and 21 with `--quick` for smaller checks. Experiment 22 sweeps pair geometry. |
| B, G.1 · Growing distance and circuit policies | `python experiments/check_leading_terms.py`, `python experiments/check_truncation.py` and `python experiments/25_distance_readout.py --out reproduced.json`. The truncated model matches the calibrated windows. |
| B–D · Uniformity, calibration and geometry | [Exact finite checks, readout and localized bounds](experiments/transition/README.md) and [interval, budget and strip calculations](experiments/theorem3/README.md). A scanned maximum estimates continuum risk. It does not certify an upper bound. |
| E–F · Inference and certification | `python experiments/04_exact_bayes_d3_surface.py --quick` and `python experiments/witness_tolerance_check.py --replicates 20 --out witness_check.json`. Compare exact population risks with approximate paired estimates. |
| G · Scaling, mismatch and stopping | Use experiments 05–07 for the hierarchy, finite-size fits and matched replay. Experiments 10, 11, 13, 15 and 16 cover acquisition, robustness and risk estimation. [Configuration](configs/adaptive_calibration.yaml) · [cost bounds](src/renewal_qec/decision_risk.py). |
| H · Hardware | Use experiments 08, 09 and 12 for Google and adaptive controls, 14 and 17–19 for cross-hardware and reset comparisons, and 23–24 for perturbations and ranking. See [IBM job-level reproduction](experiments/ibm_transfer.md) for the fixed-budget test. |

### Processed batches and raw records

To reanalyze the processed batches, import the `data/` subtree of the [v2.0.0 main archive](https://doi.org/10.5281/zenodo.25613849) into a fresh checkout. This download is optional.

```sh
renewal-qec fetch-zenodo --record-id 25613849 --filename renewal-qec-data-v2.0.0.zip --dest data/zenodo --import-data-dir data --expected-sha256 f876ec7d6a9db89c72870ad6024a45913e4161482f8cbb58116270c8911b7aa8
python experiments/05_memory_hierarchy.py --summarize-only
python experiments/06_scaling_and_fss_thresholds.py --summarize-only
python experiments/08_hardware_transfer_and_bursts.py --summarize-only
```

For the raw inputs used by the experiment scripts, follow the [hardware guide](scripts/HARDWARE.md). It describes how to verify the hardware ZIP, reconstruct the IBM index, convert Rigetti HDF5 measurements and select the Google files. The original device records are distributed by their providers. [Table 1](manuscript/tables/table_1.tex) lists Google [Willow and repetition memory](https://doi.org/10.5281/zenodo.13273331), [dynamic circuits](https://doi.org/10.5281/zenodo.14238907), [RL control](https://doi.org/10.5281/zenodo.18896801), [stability and memory](https://doi.org/10.5281/zenodo.24142014), [IBM Heron](https://doi.org/10.5281/zenodo.20768087) and [Rigetti Ankaa-2](https://doi.org/10.5281/zenodo.15364358). Use `--help` on the relevant driver to see its input paths. File order on Google records does not independently establish acquisition chronology.

### Circuit records

Extract the replay ZIP beside the main archive for the original circuit draws, fits, predictions and archived implementation. From the release root run `python scripts/check_circuit_records.py renewal-qec-replay-v2.0.0.zip` and `python experiments/07_matched_replay_and_mismatch.py --summarize-only`. The [record checker](scripts/check_circuit_records.py) recomputes the 4,320 groups of error counts, verifies the original scaling analysis and links it to both sets of replay batches. The matched and expanded replays reuse records. Their shot counts overlap with the original 276,480 tests. For fresh decoding of an individual batch, use the replay/README.md instructions inside the archive. The original pre-run workflow and machine-specific CPU times are historical records.

### Interpreting comparisons

- In Table S4, `fe_minus_bayes_full_pop_pp` subtracts the exact population risk from the measured approximate error. `paired_inference_gap_full_pp` uses the same sampled shots for both decoders. The fraction of intrinsic gain recovered is `fe_share_intrinsic_pct`.
- Figures 4 and S8 and Table S6 use the paired ratio intervals in `paired_joint_bootstrap_audit`. Shared points use a joint four-outcome multinomial. Arm-specific points use independent binomial draws within each bootstrap replicate.
- In Fig. 6, the nine order-selection configurations, five exploratory ranking configurations and nine five-round transfer configurations are separate cohorts. In Table S15 a positive gap favors the full graph. Fez has two jobs per distance, so its final column shows the X and Z gaps individually.

## Verification

```sh
python -m pytest -q
python -m pytest -q experiments/theorem3/test_numerics.py
python lean/scripts/check_lean_placeholders.py
python lean/scripts/check_manuscript.py
```

The [Lean guide](lean/README.md) gives the separate build, axiom audit and [structural checks](lean/README.md#statement-checks). The checks above work from this public repository alone. With access to the private LaTeX source, the following optional check also compares its text, tables and artwork. No local LaTeX compilation is required.

```sh
git clone https://github.com/Aurelien-Pelissier/renewal-quantum-error-latex.git ../paper-source
git -C ../paper-source checkout --detach b9100cda7228fc774ec0b08ec36bd39ae304df77
python scripts/check_paper.py --latex ../paper-source --embedded
```

## Building the Zenodo release

The main ZIP includes the PyPI wheel, source distribution and circuit environment lock in `dist/`. It supplies the tracked companion, the article build inputs under `latex/`, the complete processed batches, and supplementary exports. Run `make -C latex` in an extracted release to build the paper locally. The hardware ZIP is optional for reading the paper, checking the proofs and regenerating plots from the supplied results.

The builder uses the [original v1.0.0 processed data](https://doi.org/10.5281/zenodo.25070105) as its checksum reference. To prepare a release, export a clean Git snapshot with LF line endings, run `python -m build` there and verify the wheel outside the checkout. In a fresh environment install that wheel with the circuit extra. Save the dependency versions from `python -m pip freeze --exclude renewal-qec` as dist/requirements-circuit.txt beside the two distributions. From the committed Git checkout, install the development dependencies and follow the [hardware guide](scripts/HARDWARE.md) to build the hardware ZIP first. Supply the original circuit records ZIP for replay. The paper checkout must contain the pinned Git revision. The builder reads only its three source files, Makefile and 21 referenced graphics. It verifies the data against the original v1 archive and writes local files only.

```sh
python scripts/prepare_zenodo.py --latex ../paper-source \
  --prior-archive renewal-qec-data-v1.0.0.zip \
  --dist dist \
  --hardware renewal-qec-hardware-v2.0.0.zip \
  --replay renewal-qec-replay-v2.0.0.zip --out-dir zenodo_release
```

The builder produces three ZIPs, ZENODO_README.md and SHA256SUMS.txt. The published v2.0.0 deposit distributes the hardware ZIP in 30 consecutive byte ranges of 100,000,000 bytes each with a shorter final range. It includes the reconstruction script, a guide and checksums for the individual downloads. The reconstructed hardware ZIP has SHA-256 `c3b9d559c3b3e603fdde43227141a59d3b52822724fd90e98be4f7a75a033fc1`. The metadata JSON is a separate aid for preparing a new version under the existing concept DOI. Run `sha256sum -c SHA256SUMS.txt` before extraction. Each ZIP also supplies a per-file checksum inventory.
