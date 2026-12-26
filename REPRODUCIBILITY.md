# Reproducing the paper

[Manuscript](manuscript/renewal_qec_manuscript.pdf) · [Public LaTeX source](https://doi.org/10.5281/zenodo.25617003) · [Source commit (access required)](https://github.com/Aurelien-Pelissier/renewal-quantum-error-latex/tree/b9100cda7228fc774ec0b08ec36bd39ae304df77) · [Page index](manuscript/INDEX.md) · [Library examples](src/renewal_qec/README.md) · [Lean coverage](lean/PROOFS.md)

The 123-page PDF was built from the pinned `main.tex` using pdfLaTeX and both BibTeX units. The PDF, 21 figures, 17 typeset table extracts and 52 JSON or CSV inputs are in this checkout. No hardware access or downloads are needed to inspect them, redraw the figures or generate the analysis tables. The [manifest](manuscript/paper.json) records hashes, LaTeX labels, PDF destinations and printed numbers.

## Zenodo data release

[Dataset v2.0.1](https://doi.org/10.5281/zenodo.25617003) includes the Python package v2.0.0. Start with the main ZIP. The circuit replay and hardware files retain their v2.0.0 filenames and checksums. Download them only for the experiments you want to replay.

| File | Contents |
| --- | --- |
| [renewal-qec-data-v2.0.1.zip](https://zenodo.org/records/25617003/files/renewal-qec-data-v2.0.1.zip) | Paper and LaTeX build inputs, figures, proofs, software distributions, results and processed batches |
| [renewal-qec-replay-v2.0.0.zip](https://zenodo.org/records/25617003/files/renewal-qec-replay-v2.0.0.zip) | Circuit records, fits, predictions and original decoder implementation |
| [Hardware ZIP parts .001–.030](https://doi.org/10.5281/zenodo.25617003) | Selected Google, IBM and Rigetti inputs, about 3 GB in total |

## Build the paper

Download the [main ZIP](https://zenodo.org/records/25617003/files/renewal-qec-data-v2.0.1.zip) and [SHA256SUMS.txt](https://zenodo.org/records/25617003/files/SHA256SUMS.txt) into a new folder. The main ZIP contains everything needed to compile the article, including its original figure PDFs. With Make, pdfLaTeX and BibTeX installed, run the following commands from that folder.

```sh
sha256sum -c --ignore-missing SHA256SUMS.txt
unzip renewal-qec-data-v2.0.1.zip -d renewal-qec-v2.0.1
make -C renewal-qec-v2.0.1/latex
```

Check that the main ZIP reports `OK` before extracting it. The build produces `renewal-qec-v2.0.1/latex/main.pdf`. The [reference PDF](manuscript/renewal_qec_manuscript.pdf) preserves the pagination used in the [paper index](manuscript/INDEX.md).

For device replay, save [join_hardware.py](https://zenodo.org/records/25617003/files/join_hardware.py) and all 30 numbered parts alongside the checksum file. Run `python join_hardware.py` to verify the parts and reconstruct the hardware ZIP. Allow an extra 3 GB for that ZIP. Extract any additional archives into the same folder as the extracted main ZIP contents. The [download guide](https://zenodo.org/records/25617003/files/ZENODO_README.md) explains which files to use for each experiment. The [concept DOI](https://doi.org/10.5281/zenodo.25070104) covers all versions.

## Installation

For the Python commands below, start in the repository root with Python 3.10 or later. Create and activate a virtual environment, then install the project.

```sh
python -m venv .venv
# Linux or macOS
source .venv/bin/activate
# Windows PowerShell users run .\.venv\Scripts\Activate.ps1 instead
python -m pip install -e ".[all]"
renewal-qec info
```

The `plot` extra suffices for plots. The `dev` extra includes the PDF checker, pandas and pytest. The `circuit` extra adds Stim and the decoder backends. `all` combines the three. The [dependency lock](configs/requirements-lock.txt) records the batch environment. Use the separate [numerics instructions](experiments/theorem3/README.md#reproduce) for the recorded interval scan environment. Exact arithmetic and independently checked table entries are distinguished from floating-point estimates.

## Figures and tables

```sh
python scripts/check_paper.py --embedded
python scripts/make_main_figures.py
python scripts/make_supplementary_figures.py
python scripts/make_supplementary_tables.py --out-dir tables_reproduced --latex
```

The PDF check compares the graphics streams of the 21 [reference PDFs](figures/README.md) with their embedded forms and checks destination pages. It also checks the README title and abstract, source pins, input hashes, table comparisons and proof links. The unnumbered table in A.6.2 has a separate check of all 36 displayed percentages, including exact zeros. Omit `--embedded` for the lightweight checks.

For selected tables, use the printed numbers, for example `python scripts/make_supplementary_tables.py --tables S2 S15 --out-dir tables_reproduced --latex`.

The [table extracts](manuscript/tables) preserve the paper’s TeX blocks and require its preamble. The [analysis exporter](scripts/make_supplementary_tables.py) generates Markdown and LaTeX for S1–S16. Several exports include extra diagnostics or subsets. The [index](manuscript/INDEX.md#tables) states which printed fields are compared. Table 1 lists original data sources.

## Figure inputs

Choose [Figures 1–6](figures/README.md#main-text) or [Figures S1–S15](figures/README.md#supplementary-information). Each entry links the files used to redraw the figure and the experiments behind them.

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

To reanalyze the processed batches, import the `data/` subtree of the [v2.0.1 main archive](https://doi.org/10.5281/zenodo.25617003) into a fresh checkout. The command verifies the ZIP against the record’s SHA256SUMS.txt before extraction. Skip the download if you already extracted the main ZIP.

```sh
renewal-qec fetch-zenodo --record-id 25617003 --filename renewal-qec-data-v2.0.1.zip --dest data/zenodo --import-data-dir data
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
```

For the formal proofs, follow the [Lean verification instructions](lean/README.md#quick-verification). To check the exact source, download the [main ZIP](https://zenodo.org/records/25617003/files/renewal-qec-data-v2.0.1.zip) and extract it into a separate directory. Point the following command at its `latex/` subdirectory. No LaTeX installation or private repository access is required.

~~~sh
python scripts/check_paper.py --latex ../renewal-qec-v2.0.1/latex --embedded
~~~

## Building the Zenodo release

The main ZIP includes the PyPI wheel, source distribution and circuit environment lock in `dist/`.

For the exact source revision, check out the Git commit recorded as `code_commit` in `RELEASE.json` inside the main ZIP. The [packaging script](scripts/prepare_zenodo.py) takes a clean Git checkout, the pinned LaTeX repository, tested distributions, circuit and hardware ZIPs, and the [processed-data reference](https://doi.org/10.5281/zenodo.25070105). Run `python scripts/prepare_zenodo.py --help` for the arguments. Most readers only need the downloads in [Zenodo data release](#zenodo-data-release).

The hardware ZIP is distributed in 30 consecutive byte ranges. The reconstructed file has SHA-256 `c3b9d559c3b3e603fdde43227141a59d3b52822724fd90e98be4f7a75a033fc1`. Each ZIP includes its own per-file checksum inventory.
