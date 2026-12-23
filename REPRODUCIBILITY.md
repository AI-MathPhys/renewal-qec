# Reproducibility Guide

For proof coverage see [Supplement G in Lean](lean/SUPPLEMENT_G.md). See the [Supplement G guide](experiments/transition/README.md) for the interval and finite-list criteria, calibration records, noisy readout and localized square. The [paper index](manuscript/INDEX.md) follows the revised PDF. The Zenodo preprint is an earlier version.

This document maps every analytical theorem, lemma, proposition, corollary, main figure (`Fig. 1`–`Fig. 6`), supplementary figure (`Fig. S1`–`Fig. S13`), main Table 1, and supplementary table (`Table S1`–`Table S15`) in the revised manuscript:

> **Temporal fault memory and the limits of local noise calibration in quantum error correction**  
> Aurélien Pélissier (2026)

to the available proof, verification script, archived result or reproduction command. The scope of the Lean 4 formalization is indicated separately.

The [paper index](manuscript/INDEX.md) gives compiled numbers and pages, including exact manuscript tables and the differences from analysis exports.
---

## 1. Environment & Data Provenance

- **Pinned Python environment:** The original v1.0.3 experiment environment is recorded in [`requirements-lock.txt`](requirements-lock.txt) (Python 3.12, NumPy 2.2.6, SciPy 1.18.1, Stim 1.16.0, PyMatching 2.4.0, LDPC 2.4.1, BeliefMatching 0.2.0, Matplotlib 3.11.2).
- **Clean install & test suite:**
  ```bash
  python -m venv .venv && source .venv/bin/activate
  pip install -e ".[all]"
  python -m pytest -v
  ```
  The test suite explicitly separates:
  1. **Library API & safety tests** (`tests/test_library_api.py`, `tests/test_adaptive_calibration.py`, `tests/test_sequential_certification.py`, `tests/test_robust_and_bounds.py`, `tests/test_noisy_correlated.py`): pure library invariants, paired FSS bootstrap, sequential certification, noisy/correlated theory, and safe Zenodo packaging/extraction.
  2. **Archived-result validation** (`tests/test_paper_reproduction.py`, `tests/test_followup_experiments.py`): checks selected numerical results against the paper. The paper index also pins all 32 JSON files and the distance CSV by checksum.
  3. **Live regeneration tests** (`tests/test_regeneration.py`, `tests/test_followup_experiments.py`): independently regenerates exact rational results, CSS audits, fast (`--quick`) experiments, circuit-exact 50-digit Decimal / direct XOR-convolution audits, and 19 independent figure replots (+ `fig1_witness.png`) and 15 analysis tables (`S1`–`S15`) into a temporary directory without relying on cached figure files.
  A ready-to-enable GitHub Actions workflow separating these jobs is provided in [`scripts/ci_workflow.yml`](scripts/ci_workflow.yml) (copy to `.github/workflows/ci.yml` to enable automated CI on GitHub).
- The [v1.0.0 record](https://doi.org/10.5281/zenodo.25070105) contains 2,138 processed files in nine data directories. Its earlier figures, manuscript and summaries are superseded here. Use its processed data for the older batch experiments only.
  ```bash
  renewal-qec fetch-zenodo --record-id 25070105 --dest data/zenodo --import-data-dir data
  ```
- **Raw superconducting hardware binaries:** Hosted publicly on Zenodo (all 6 sources listed in Main Table 1):
  - Google Quantum AI: [2024 Willow & $d=29$ repetition code (`10.5281/zenodo.13273331`)](https://doi.org/10.5281/zenodo.13273331), [2025 dynamic surface codes (`10.5281/zenodo.14238907`)](https://doi.org/10.5281/zenodo.14238907), [2026 RL-control Willow (`10.5281/zenodo.18896801`)](https://doi.org/10.5281/zenodo.18896801), and [2026 paired Willow stability & memory (`10.5281/zenodo.24142014`)](https://doi.org/10.5281/zenodo.24142014).
  - IBM Quantum Heron repetition codes (`ibm_kingston`, `ibm_pittsburgh`, `ibm_fez`): [Stein et al. 2026 (`10.5281/zenodo.20768087`)](https://doi.org/10.5281/zenodo.20768087).
  - Rigetti Ankaa-2 stability experiments (with and without physical resets + complex IQ readout): [Caune et al. 2026 (`10.5281/zenodo.15364358`)](https://doi.org/10.5281/zenodo.15364358).
  Note that physical acquisition chronology is not independently established in the Google public archives; all cross-shot evaluations track rates sequentially using preceding records in file order.

---

## 2. Analytical results and scope of verification

### Distance and noisy readout (Supplement B of the Zenodo preprint)

The [main theorem](lean/RenewalQEC/DistanceSeparation.lean) formalizes both limits in one statement. Section B and experiment 25 postdate the original Zenodo archive. The [Lean proof map](lean/README.md#supplement-b) covers Theorems S5–S8 and Proposition S2. The Walsh and policy proofs assume supplied detector masks. Python checks the specific circuits.

| Reference | Question | Evidence |
| --- | --- | --- |
| B.1, Theorem S5 | Exact low-rate minimax penalty for odd repetition distances | [Leading coefficients](experiments/check_leading_terms.py) for 21 cases |
| B.2, Proposition S2 | Independent spatial evidence from disjoint noisy checks | Proof by pairing histories and testing the active law |
| B.2, uniform ideal repetition bound | Both finite bounds and uniform convergence for the equal-prior rule and minimax | [Class sums](lean/RenewalQEC/DistanceClassUniform.lean) and [minimax](lean/RenewalQEC/DistanceUniform.lean) |
| B.3, Theorem S6 | Oracle and matched Markov error exponents, joint limit | [Joint limit](lean/RenewalQEC/DistanceJoint.lean), [order of limits](lean/RenewalQEC/DistanceOrders.lean), [finite-distance verifier](experiments/check_truncation.py) and [CSV](results/truncation_risks.csv) |
| B.4, Theorems S7–S8 | Transfer bound and positive exponent gap at weak readout noise | [Explicit S8 interval](lean/RenewalQEC/DistanceNumericalGap.lean) and [transfer matrix and moment checks](src/renewal_qec/distance_readout.py) |
| B.5, Table S2 | Select one law or average both on the same detector record | [Experiment 25](experiments/25_distance_readout.py) and [complete population risks](results/distance_readout.json) |

Run in the repository root after installing the local package with circuit and test dependencies. The first two scripts use the Python standard library only. To regenerate separate copies:

```bash
python experiments/check_leading_terms.py
python experiments/check_truncation.py > reproduced.csv
python -c "from renewal_qec.distance_readout import readout_bounds; print(readout_bounds())"
python experiments/25_distance_readout.py --out reproduced.json
python scripts/make_supplementary_tables.py --tables S2 --out-dir tables_reproduced --latex
python -m pytest -q tests/test_distance_readout.py
```

The table generator reads the tracked JSON. Compare the regenerated JSON to that file before replacing it. The CSV reports the Markov/oracle ratio under B and minimax **relative excess** over A and B. The JSON uses probabilities for all risks and unit fractions for fields ending in `_excess`. Table S2 multiplies excess by 100. An entry printed as 0.00 can be a rounded positive number.

The experiment uses the terminal construction with K = 2, p = 0.03, vA = 0.03, vB = 0.75 and a matched Markov return of 3/97. For each of four codes it covers ideal extraction, intermediate flips at 0.002 and 0.02, and full circuit background at 0.002. All detector strings and both logical classes are included. The selector uses the larger record likelihood, breaking ties toward A. The mixture maximizes the sum of the two joint masses with equal law priors. All class ties favor zero. Both use two models, while the oracle and Markov control each use one. There is no equal-runtime claim.

The integer Walsh implementation preserves categorical channels and includes the inverse transform factor in its denominator. This comparison is exponential in detector count. For the original paired circuit API on platforms without extended long-double precision, eligible small circuits use the integer transform before rounding. The direct-convolution and decimal audits retain their original tolerances.

The cross-law transfer test in B.4 certifies vanishing relative excess at q = 0.0001 for the example. The separate fractional-moment proof of a Markov exponent gap gives a very conservative existence interval. It does not certify the exponent at the readout rates in the circuit table. The finite-circuit comparison is descriptive, with no Monte Carlo sampling uncertainty or fitted threshold.

### Theorem references and Lean scope

For the revised numbering, use the [current proof inventory](lean/CURRENT.md). From `lean/` run `python scripts/check_manuscript.py /path/to/latex` with a clean source checkout at either 7c9ff28 or 3dfbcac. The figure and table tests are tied to the latter.

The following map distinguishes exact rational/FWHT arithmetic in Python (`renewal_qec.exact`, `renewal_qec.css`, `renewal_qec.noisy_correlated`) from machine-checked Lean 4 proofs (`lean/`, Lean 4.30.0 / Mathlib v4.30.0, 0 `sorry`, 3785 audited declarations using strictly `[propext, Classical.choice, Quot.sound]`):

| Finalized Paper Reference | SI Section | Summary | Python Script & Result JSON | Lean 4 Module *(original identifiers preserved)* |
| :--- | :---: | :--- | :--- | :--- |
| **Theorem 1** (`thm:general_d`) | A.2 | Arbitrary-horizon $K$ non-identifiability & minimax relative excess risk $\frac{10}{21K-7}$ | `experiments/02_general_theory_and_mle.py` → `results/general_theory_and_calibration.json` | `lean/RenewalQEC/HorizonNonIdentifiability.lean` |
| **Theorem 2** (`thm:css_universal`) | A.3 | Universal arbitrary-rate CSS & qLDPC finite-horizon reversal ($v_* = N_0/(N_0+N_{\ell(\bar L)})$) | `experiments/03_css_and_qldpc_verification.py` → `results/multilogical_css_qldpc.json`, `results/validation_css_burst_bootstrap.json` | `lean/RenewalQEC/CSSNonIdentifiability.lean`, [uniform mass bound](lean/RenewalQEC/MethodsCompact.lean) |
| **Theorem 3** (thm:distance_separation) | B.2, B.3 and G.1–G.2 | Uniform recovery cutoff and general Markov log ratio, including the original pair | [G.1–G.5 guide](experiments/transition/README.md) and [original pair](results/truncation_risks.csv) | [Full theorem](lean/RenewalQEC/IntervalTheorem.lean), [uniform rate](lean/RenewalQEC/RateTheorem.lean) and [proof guide](lean/INTERVAL.md). |
| **Lemma S1** (`lem:common_minimax`) | A.1 | Single-record two-law minimax lower bound $\frac{g_A g_B}{g_A+g_B}$ & low-rate relative minimax bound $\frac{ab}{B(a+b)} > 0$ | `renewal_qec.exact` | `lean/RenewalQEC/MathlibExt/BayesDecision.lean` (`minimax_single_record_two_law`, `lemma_S1_asymptotic_relative_risk`) |
| **Corollary S1** (`cor:minimax_regret`) | A.1 | Three-round witness (`Law A` vs `Law B`, $29/45$ vs $1024/1755$) & minimax floor $3809/469476$ ($0.8113$ pp) | `experiments/01_exact_theory_and_witness.py` → `results/exact_theory_verification.json` | `lean/RenewalQEC/ThreeRoundWitness.lean` |
| **Theorem S1** (`thm:switch`) | A.1 | Two-round switching boundary ($2b^d > a^{d-w}c^w + a^w c^{d-w}$), split-syndrome reversal & excess risk $1/24$ | `experiments/01_exact_theory_and_witness.py`, `experiments/02_general_theory_and_mle.py` | `lean/RenewalQEC/TwoRoundSwitching.lean` |
| **Corollary S2** (`cor:css_relative_risk`) | A.3 | Fixed-code CSS nonvanishing relative minimax excess risk as $p \to 0^+$ | `experiments/03_css_and_qldpc_verification.py` → `results/multilogical_css_qldpc.json` | `lean/RenewalQEC/CSSRelativeRisk.lean` |
| **Theorem S2** (`thm:supp_noisy_css`) & **Corollary S3** | A.4 | Robustness under phenomenological noisy syndrome extraction ($q^{K\mu_{\min}}/p \to \kappa < \kappa_c$), three-level noise-scaling hierarchy (subcritical global lower bound / supercritical witness collapse / fixed-$q$ global disappearance), and exact [10/71](lean/RenewalQEC/DistancePlateau.lean) proportional plateau on $[[3,1,3]]$ | `src/renewal_qec/noisy_correlated.py`, `experiments/20_noisy_and_correlated_theory.py` → `results/noisy_and_correlated_theory.json` | `lean/RenewalQEC/NoisySyndromeCSS.lean` (`theorem_S6_noisy_relative_minimax`, `corollary_S3_*`, `rep3_K2_proportional_plateau_10_over_71`) |
| **Theorem S3** (`thm:supp_terminal_readout`) | A.5 | Robustness under destructive terminal data-qubit readout noise $q_{\mathrm{data}} = c_{\mathrm{data}} p$ simultaneously with $q^K = o(p)$ | `experiments/20_noisy_and_correlated_theory.py` → `results/noisy_and_correlated_theory.json` | `lean/RenewalQEC/TerminalReadoutCSS.lean` (`theorem_S7_terminal_readout_relative_minimax`) |
| **Theorem S4** (`thm:supp_spatial_corr`) | A.6 | Combined robustness under weak ($p_e = o(p^{|e|})$) & critical ($p_e = c_e p^{|e|}$) spatially correlated background faults plus noisy syndrome extraction, $d_X=5$ arbitrarily large pair-rate survival ($\lambda_R > 0$), and exact $[[5,1,5]]$ threshold invariance | `experiments/20_noisy_and_correlated_theory.py` → `results/noisy_and_correlated_theory.json` | `lean/RenewalQEC/SpatiallyCorrelatedCSS.lean` (`theorem_S8_*`, `rep5_quadratic_exact_invariance`) |
| **Proposition S1** (`prop:supp_linear_pairs`) | A.6 | Geometric trichotomy under linear-rate correlated pairs ($p_e = c_e p$): (i) $d_{\mathrm{eff}}=3$ invariance, (ii) $d_{\mathrm{eff}}=2$ collapse of the original $O(p^2)$ witness, and (iii) $d_{\mathrm{eff}}=2$ order-$\Theta(p)$ global obstruction ($M_{\mathrm{single}}(1-v_{\mathrm B}) < C_{\mathrm{pair}} < M_{\mathrm{single}}$). On $[[3,1,3]]$ the relative limit is $2/(3K+1)$, equal to $2/7$ at $K=2$. The leading absolute excess is $p/6$ on either boundary record and $p/3$ on both or the full table. | `experiments/20_noisy_and_correlated_theory.py`, `experiments/22_spatial_mechanism_transition.py` → `results/noisy_and_correlated_theory.json`, `results/spatial_mechanism_transition.json` | `lean/RenewalQEC/LinearCorrelatedPairsCSS.lean` (`prop_S4_*`, `rep3_linear_pair_counterexample_exact`, [relative limit](lean/RenewalQEC/DistancePairLimit.lean)), [boundary limits](lean/RenewalQEC/MethodsBoundaryExcess.lean), [full absolute limit](lean/RenewalQEC/MethodsPairAbsolute.lean) |
| **Propositions S3–S4** (`prop:identification`, `prop:noisy_readout`) | C.1 | Overlapping-check renewal identification (noiseless & unknown unequal readout rates $q_L, q_R$) | `experiments/01_exact_theory_and_witness.py` → `results/exact_theory_verification.json` | `lean/RenewalQEC/SyndromeIdentification.lean` |
| **Theorem S9** (`thm:supp_interval`) | C.3 | Finite-sample certified decision margins via outward interval arithmetic & Hoeffding concentration | `experiments/01_exact_theory_and_witness.py` → `results/exact_theory_verification.json` | `lean/RenewalQEC/FiniteSampleCertification.lean` (`finite_sample_certified_decision_interval`) and [the sufficient noisy budget](lean/RenewalQEC/SequentialNoisyBudget.lean) |
| **Theorem S10** (`thm:supp_sequential_cert`) | C.3 | Anytime-valid sequential logical-risk certificate via mixture likelihood-ratio e-process | `src/renewal_qec/sequential_certification.py`, `experiments/13_adaptive_robustness.py` → `results/adaptive_robustness.json` | [Lean proof](lean/RenewalQEC/SequentialCoverage.lean) and 9,000 adaptive-stopping replicates (`tests/test_sequential_certification.py`) |
| **Theorem S11** (`thm:supp_cost_lb`) | C.4 | [Lean proof](lean/RenewalQEC/SequentialCalibration.lean) of the sequential KL information lower bound on decision-oriented calibration cost ($\alpha=\beta=0.05$) | `experiments/16_risk_matrix_and_info_lower_bound.py`, `experiments/witness_tolerance_check.py` → `results/risk_matrix_and_info_bounds.json`, `results/witness_tolerance_check.json` | Verified in `tests/test_robust_and_bounds.py` |
| **Theorem S12** (`thm:supp_uncertain_risk`) | C.5 | Uncertainty-aware paired & marginal cross-decoding risk-matrix certification | `experiments/16_risk_matrix_and_info_lower_bound.py` → `results/risk_matrix_and_info_bounds.json` | `lean/RenewalQEC/MathlibExt/BayesDecision.lean` (`theorem_S8_uncertain_risk_*`) and [anytime certificates from counts](lean/RenewalQEC/SequentialCertificates.lean) + `tests/test_robust_and_bounds.py` |
| **Proposition S5** (`prop:supp_ref_guard`) | C.6 | Model-free reference-decoder disagreement safety bound $R(\delta_1)-R(\delta_0)\le\Pr(\delta_1(Y)\ne\delta_0(Y))$ | `experiments/15_robust_adaptive_calibration.py` → `results/robust_adaptive_calibration.json` | `lean/RenewalQEC/MathlibExt/BayesDecision.lean` (`prop_S4_reference_disagreement_bound`) and [independent validation for measurable records](lean/RenewalQEC/ReferenceDeployment.lean) + `tests/test_robust_and_bounds.py` |

To verify all Lean 4 proofs and axioms from scratch:
```bash
cd lean && lake build --wfail && python3 scripts/check_axioms.py && python3 scripts/check_lean_placeholders.py
python3 scripts/check_manuscript.py
```

---

## 3. Main Figures

### Revised figures and consecutive-fault control

See [the figure guide](manuscript/revised/README.md) for the six current PDF files, data provenance and the separate IBM temporal-order, exploratory budget and five-round tests. The earlier manuscript, artwork and checksums remain available in the archived inventory.

    python experiments/burst_control.py > results/burst_results.csv
    python experiments/burst_control.py --witness
    python scripts/make_main_figures.py --revised
    python scripts/make_supplementary_figures.py --revised --figures S5 S7 S16
    python -m unittest discover -s tests -p test_burst_control.py
    python -m unittest discover -s tests -p test_theorem3_figures.py

The first command uses only the standard library. It writes the two oracle risks normalized by the squared fault rate and the minimax relative excess in percent. The second prints the two posteriors used in Supplementary Section A.8. The tests compare independent path enumeration and linear programming against exact rational arithmetic. The [five-round IBM test](experiments/ibm_transfer.md) uses all 53 jobs at distances 7, 9 and 11. For the revised Figure 6, panel e retains the original five-configuration budget sweep. Panel f shows the nine new five-round configurations including both weighting schemes. The Rigetti and Google budget controls appear in Supplementary Figure S13c. Raw bitstrings are required only for a new decoding run.

    python experiments/summarize_ibm_transfer.py --out-dir reproduced/ibm_transfer
    python scripts/make_main_figures.py --revised --figures 6
    python -m unittest discover -s tests -p 'test_ibm*.py'

The revision flag writes to figures_reproduced/revised. Omitting the figure list selects all six main or all sixteen supplementary figures with their LaTeX source filenames. The standalone Theorem 3 command regenerates 3, S5, S7 and S16.

    python scripts/plot_theorem3.py --out-dir figures_reproduced/revised

| Revised figure | LaTeX asset | Sources in `results/` |
| --- | --- | --- |
| 3 | `fig3_memory_hierarchy.pdf` | a uses the analytical overlap factors at K = 2 and p = 0.03. b uses `theorem3/interval.csv` and `theorem3/pairs.csv`. c uses `theorem3/budgets.csv`. d uses `truncation_risks.csv`. e–h use `memory_hierarchy_summary.json`. |
| 6 | `fig6_experimental_hardware.pdf` | a uses `nested_cross_hardware.json`. b and d use `rigetti_reset_intervention.json`. c uses `hardware_readout_degradation.json`. e uses `hardware_geometry_selection.json`. f uses `ibm_transfer/ibm_transfer.json`. |
| Table S15 | Five-round IBM transfer | [Per-configuration rates and intervals](results/ibm_transfer/configurations.csv), [job counts and Fez pairs](results/ibm_transfer/jobs.csv), [averages](results/ibm_transfer/summary.json) and [exploratory six-configuration intervals](results/ibm_transfer/exploratory_six_intervals.json). |
| S5 | `figS_uniform_controls.pdf` | `theorem3/interval.csv` and `theorem3/budgets.csv` |
| S7 | `figS6_exact_bayes_validation.pdf` | `exact_bayes_d3_validation.json`, previously the two exact panels of Figure 3 |
| S16 | `figS_companion_chains.pdf` | `theorem3/ibm_summary.csv` for the balanced cohort and `theorem3/ibm_paired.csv` for gains and paired bootstrap intervals |

The interval curves use the refined 1,601-point numerical scan. The two calibration curves use the width-12 computation for fixed and moving pairs, each within the same interval. S16 uses synthetic injections on archived IBM backgrounds. See the [experiment guide](experiments/theorem3/README.md) for the numerical error checks and the paired intervention design.

### Archived main figures

The [figure guide](figures/README.md) links each printed figure number to the original vector PDF, its manuscript pages and its TeX source filename. Nine TeX filenames reflect earlier numbering. The archived files in `figures/` use the printed numbers. The plotting scripts write separate analytical reconstructions. Fonts, annotations and layout can differ from the originals.

Replot all six main figures using exact calculations and `results/*.json` and `results/truncation_risks.csv` into a chosen output directory:
```bash
python scripts/make_main_figures.py --out-dir figures_reproduced
```

| Main Figure | Figure Script & Filter | Result JSON(s) | Upstream Experiment Script |
| :--- | :--- | :--- | :--- |
| **Fig. 1** (`fig1_witness.pdf`, `.png`) | `scripts/make_main_figures.py --figures 1` | `results/exact_theory_verification.json` (+ `renewal_qec.exact`) | `experiments/01_exact_theory_and_witness.py` |
| **Fig. 2** (`fig2_general_theory.pdf`) | `scripts/make_main_figures.py --figures 2` | `results/general_theory_and_calibration.json`, `results/noisy_and_correlated_theory.json`, `results/spatial_mechanism_transition.json`, `results/circuit_level_robustness.json` | `experiments/02_general_theory_and_mle.py`, `experiments/20_noisy_and_correlated_theory.py`, `experiments/21_circuit_level_robustness.py`, `experiments/22_spatial_mechanism_transition.py` |
| **Fig. 3** (`fig3_memory_hierarchy.pdf`) | `scripts/make_main_figures.py --figures 3` | `results/truncation_risks.csv` (a,b), `results/exact_bayes_d3_validation.json`, `results/memory_hierarchy_summary.json` | `experiments/check_truncation.py`, `experiments/04_exact_bayes_d3_surface.py`, `experiments/05_memory_hierarchy.py` |
| **Fig. 4** (`fig4_scaling_phase_diagram.pdf`) | `scripts/make_main_figures.py --figures 4` | `results/scaling_phase_diagram.json`, `results/threshold_fss_validation.json` | `experiments/06_scaling_and_fss_thresholds.py` |
| **Fig. 5** (`fig5_decision_calibration.pdf`) | `scripts/make_main_figures.py --figures 5` | `results/adaptive_repetition.json`, `results/robust_adaptive_calibration.json`, `results/adaptive_surface_code.json`, `results/risk_matrix_and_info_bounds.json` | `experiments/10_adaptive_repetition.py`, `experiments/11_adaptive_surface_code.py`, `experiments/15_robust_adaptive_calibration.py`, `experiments/16_risk_matrix_and_info_lower_bound.py` |
| **Fig. 6** (`fig6_experimental_hardware.pdf`) | `scripts/make_main_figures.py --figures 6` | `results/nested_cross_hardware.json`, `results/rigetti_reset_intervention.json`, `results/hardware_readout_degradation.json`, `results/hardware_geometry_selection.json` | `experiments/17_nested_cross_hardware.py`, `experiments/18_rigetti_reset_intervention.py`, `experiments/23_hardware_readout_degradation.py`, `experiments/24_hardware_geometry_selection.py` |

---

## 4. Finalized Supplementary Figures (`Fig. S1`–`Fig. S13`)

Replot the 13 supplementary figures from the archived JSON results and exact calculations using the printed figure numbers. Use `--figures S11 S12` for the two hardware figures on readout controls and transfer. Figure S11 shows the two page crops together and includes the paired intervals and all five IBM ranking methods. Figure S12 uses 12 memories for the correlations, five forecasting and decoding comparisons, and the archived bootstrap and factorial contrasts.
```bash
python scripts/make_supplementary_figures.py --out-dir figures_reproduced
```

| Supplementary Figure | Tracked PDF Filename | Result JSON(s) | Upstream Experiment Script |
| :--- | :--- | :--- | :--- |
| **Fig. S1** | `figS1_recurrence_switching.pdf` | `results/general_theory_and_calibration.json` (+ `renewal_qec.exact`) | `experiments/02_general_theory_and_mle.py` |
| **Fig. S2** | `figS2_css_verification.pdf` | `results/validation_css_burst_bootstrap.json`, `results/multilogical_css_qldpc.json`, `results/general_theory_and_calibration.json` | `experiments/03_css_and_qldpc_verification.py`, `experiments/02_general_theory_and_mle.py` |
| **Fig. S3** | `figS3_noisy_and_correlated_theory.pdf` | `results/noisy_and_correlated_theory.json` | `experiments/20_noisy_and_correlated_theory.py` |
| **Fig. S4** | `figS4_circuit_and_spatial_transition.pdf` | `results/circuit_level_robustness.json`, `results/spatial_mechanism_transition.json` | `experiments/21_circuit_level_robustness.py`, `experiments/22_spatial_mechanism_transition.py` |
| **Fig. S5** | `figS5_calibration_reliability.pdf` | `results/validation_css_burst_bootstrap.json`, `results/general_theory_and_calibration.json` | `experiments/02_general_theory_and_mle.py`, `experiments/03_css_and_qldpc_verification.py` |
| **Fig. S6** | `figS6_threshold_robustness.pdf` | `results/threshold_fss_validation.json` | `experiments/06_scaling_and_fss_thresholds.py` |
| **Fig. S7** | `figS7_geometry_and_suppression.pdf` | `results/scaling_phase_diagram.json`, `results/threshold_fss_validation.json` | `experiments/06_scaling_and_fss_thresholds.py` |
| **Fig. S8** | `figS8_matched_memory_models.pdf` | `results/expanded_replay_summary.json` | `experiments/07_matched_replay_and_mismatch.py` |
| **Fig. S9** | `figS9_calibration_reliability_and_robustness.pdf` | `results/adaptive_robustness.json`, `results/robust_adaptive_calibration.json` | `experiments/13_adaptive_robustness.py`, `experiments/15_robust_adaptive_calibration.py` |
| **Fig. S10** | `figS10_calibration_cost_and_risk_bounds.pdf` | `results/adaptive_repetition.json`, `results/risk_matrix_and_info_bounds.json` | `experiments/10_adaptive_repetition.py`, `experiments/16_risk_matrix_and_info_lower_bound.py` |
| **Fig. S11** | `figS11_hardware_readout_and_geometry.pdf` | `results/hardware_readout_degradation.json`, `results/hardware_geometry_selection.json` | `experiments/23_hardware_readout_degradation.py`, `experiments/24_hardware_geometry_selection.py` |
| **Fig. S12** | `figS12_hardware_transfer.pdf` | `results/hardware_joint_temporal.json`, `results/extended_hardware_summary.json`, `results/hardware_transfer_summary.json`, `results/validation_css_burst_bootstrap.json` | `experiments/08_hardware_transfer_and_bursts.py`, `experiments/09_hardware_raw_willow.py` |
| **Fig. S13** | `figS13_cross_hardware_characterization.pdf` | `results/cross_hardware_validation.json`, `results/conditional_hardware_prediction.json`, `results/hardware_geometry_selection.json` | `experiments/14_cross_hardware_benchmark.py`, `experiments/19_conditional_hardware_prediction.py`, `experiments/24_hardware_geometry_selection.py` |

---

## 5. Finalized Quantitative Tables (`Table 1`, `Table S1`–`Table S15`)

Generate the supplementary analysis tables in Markdown and LaTeX from the result summaries. For the exact typeset rows see [the source extracts](manuscript/tables). The index explains the different subsets and additional diagnostics.
```bash
python scripts/make_supplementary_tables.py --out-dir tables_reproduced --latex
```

| Table | LaTeX Label | Content | Source JSON | Reproduction Command |
| :--- | :--- | :--- | :--- | :--- |
| **Table 1** (main) | `tab:experimental_data_sources` | Six public superconducting hardware archives across Google, IBM, and Rigetti | [Six DOIs in Table 1](manuscript/tables/table_1.tex) | `experiments/14_cross_hardware_benchmark.py` uses these records |
| **Table S1** | `tab:supp_multilogical_css` | Seven named codes and 60 random codes in print, 12 canonical codes in the export (72 multi-logical / 199 total sectors, Theorem 2) | `results/multilogical_css_qldpc.json` | `python experiments/03_css_and_qldpc_verification.py` |
| **Table S2** | `tab:distance_policies` | Relative excess for selection, mixture and matched Markov policies under each law | `results/distance_readout.json` | `python experiments/25_distance_readout.py` |
| **Table S3** | `tab:supp_calibration_ladder` | Noisy-readout calibration sample sizes (`195 / 395` MLE vs `66.2M` Hoeffding; Propositions S3–S4) | `results/general_theory_and_calibration.json` | `python experiments/02_general_theory_and_mle.py` |
| **Table S4** | `tab:supp_exact_bayes` | Exact Bayesian vs. FastExchange decoding on `[[9,1,3]]` (16,384 paired shots + exact $T=5$) | `results/exact_bayes_d3_validation.json` | `python experiments/04_exact_bayes_d3_surface.py` |
| **Table S5** | `tab:supp_memory_hierarchy` | Controlled 7/8-arm memory-length hierarchy across distances (40,960 paired circuits) | `results/memory_hierarchy_summary.json` | `python experiments/05_memory_hierarchy.py --summarize-only` |
| **Table S6** | `tab:supp_fss` | Sensitivity of the effective decoding crossover to finite-size fitting (`Log.-quad`, `Poly.-quad`, $\Lambda=1$) | `results/threshold_fss_validation.json` | `python experiments/06_scaling_and_fss_thresholds.py --summarize-only` |
| **Table S7** | `tab:supp_adaptive_rep` | Exact 3-qubit repetition-code adaptive calibration ($T=6$, 300 reps) with and without readout nuisance | `results/adaptive_repetition.json` | `python experiments/10_adaptive_repetition.py` |
| **Table S8** | `tab:supp_adaptive_surface` | Adaptive calibration in exact $d=3$ FWHT (Stage A) & scalable $d=5$–$11$ `FastExchange` (Stage B) | `results/adaptive_surface_code.json` | `python experiments/11_adaptive_surface_code.py --distances 3 5 7 9 11` |
| **Table S9** | `tab:supp_kl_bounds` | Sequential information lower bounds at matched logical-risk tolerances (Theorem S11, $\alpha=\beta=0.05$) | `results/risk_matrix_and_info_bounds.json`, `results/witness_tolerance_check.json` | `python experiments/16_risk_matrix_and_info_lower_bound.py`, `python experiments/witness_tolerance_check.py` |
| **Table S10** | `tab:supp_risk_matrix` | Uncertainty-aware library certification at $d=5, 7$ (`2k`, `8k`, `32k` risk shots; Theorem S12) | `results/risk_matrix_and_info_bounds.json` | `python experiments/16_risk_matrix_and_info_lower_bound.py` |
| **Table S11** | `tab:supp_robust_and_bounds` | Misspecification stress tests & reference fallback across `V0`–`V3` (Proposition S5, 200 reps/generator) | `results/robust_adaptive_calibration.json` | `python experiments/15_robust_adaptive_calibration.py` |
| **Table S12** | `tab:supp_xhw_nested` | Nested 40/20/40 cross-hardware evaluation & nine untouched IBM Heron benchmarks | `results/nested_cross_hardware.json` | `python experiments/17_nested_cross_hardware.py` |
| **Table S13** | `tab:supp_rigetti_mechanisms` | Circuit-native (86.7% share) & matched 20k soft-readout controls in Rigetti Ankaa-2 stability circuits | `results/rigetti_reset_intervention.json` | `python experiments/18_rigetti_reset_intervention.py` |
| **Table S14** | `tab:supp_hw_readout_geometry` | Paired advantage of unlabeled decision-sensitive edge selection on IBM (10% & 20% budget, snapshot-cluster 95% CIs) | `results/hardware_geometry_selection.json` | `python experiments/24_hardware_geometry_selection.py` |
| **Table S15** | `tab:supp_hardware_summary` | Summary of matched Google logical decoding contrasts (72Q rep, 2024/2026 Willow, $2\times 2$ factorial) | `results/validation_css_burst_bootstrap.json`, `results/extended_hardware_summary.json` | `python experiments/08_hardware_transfer_and_bursts.py --summarize-only` |

---

## 6. Methodological Audit Notes

1. **Exact Bayesian decomposition fields (`results/exact_bayes_d3_validation.json`):**
   - `fe_share_intrinsic_pct` stores $100 \times \Delta_{\mathrm{FE}} / \Delta_{\mathrm{Bayes}}$ (for example, $22.26\%$ on `lag2_indep_z_t4_q002`, where $\Delta_{\mathrm{FE}}=0.4395$ pp and $\Delta_{\mathrm{Bayes}}=1.97426$ pp).
   - Both definitions of the full-prior inference gap are stored unambiguously: `fe_minus_bayes_full_pop_pp` (and rounded `fe_minus_bayes_full_pop_table_s5_pp`, matching Table S4's final column $\widehat{R}_P(\delta_{\mathrm{FE},P}) - R_P(\delta_P^*)$) and `paired_inference_gap_full_pp` (equal to `fe_approx_gap_full["delta_pp"]`, the paired-shot contrast $\widehat{R}_P(\delta_{\mathrm{FE},P}) - \widehat{R}_P(\delta_P^*)$ evaluated on identical sampled shots).

2. **Paired joint-shot FSS bootstrap (`src/renewal_qec/scaling.py`, `experiments/06_scaling_and_fss_thresholds.py`):**
   - `paired_bootstrap_fss` and `paired_bootstrap_lambda_crossing` resample the 4-outcome `(c00, c10, c01, c11)` multinomial jointly on every shared `(d, p)` Sweep-A point and draw independent binomials on arm-specific dense near-crossing points within a single replicate-aligned RNG stream.
   - Figure 4, Figure S6 and Table S6 read the paired ratio intervals from `paired_joint_bootstrap_audit` in `results/threshold_fss_validation.json`. The earlier arm-wise fields give slightly different endpoints. For example, independent Z at distances 5 to 15 gives 1.97 [1.89, 2.06] with paired resampling and 1.97 [1.90, 2.06] with the earlier calculation. Experiment 06 now exports the paired ratios under the same key.

## 7. Checking a release

Run these commands from the companion repository with the Python environment above. The first check works offline from the ZIP. The second also compares the pinned LaTeX source files, exact table blocks, artwork and committed PDF if that checkout is available.

```bash
python scripts/check_paper.py
python scripts/check_paper.py --latex ../renewal-quantum-error-latex
```

To compare the graphics streams in all 20 placements against the 19 reference PDFs, including both parts of Figure S11, install the optional PDF reader and run the following check.

```bash
python -m pip install "pypdf>=5"
python scripts/check_paper.py --embedded
```

The [paper index](manuscript/INDEX.md) defines the numerical coverage for every table. In particular, Table S9 uses the 2% witness tolerance sweep for the four acquisition costs, not the earlier sanity-check costs. For Table S10 the final budget is 32,768 risk shots at distance five and 8,192 at distance seven. In Table S13 the unmatched 26-round control is outside the matched average. The historical JSON key `fe_minus_bayes_full_pop_table_s5_pp` refers to what is now Table S4.

The release preserves two differences between the printed tables and the analysis. [Table S8](manuscript/INDEX.md#table-s8-fixed-full-cost) reports 960 instead of 640 rounds for the fixed-full median in one row. [Table S14](manuscript/INDEX.md#table-s14-precision) reports 0.091 instead of 0.090 percentage points from unrounded inputs. Neither difference is silently substituted into the printed extracts.

For a future paper revision, build the LaTeX project including `main.aux`, review and update the Lean mapping, then copy the approved reference PDFs under their printed numbers. Render the README preview from the first reference PDF with Poppler using `pdftoppm -singlefile -scale-to 1800 -png figures/fig1_witness.pdf figures/fig1_witness`. Run `python scripts/check_paper.py --latex PATH --refresh FULL_LATEX_COMMIT` with that compiled directory. Inspect the diff before committing. This regenerates the page index, source extracts and SHA-256 inventory. Text digests normalize CRLF to LF. PDF and PNG digests are bytewise.

### Preparing the Zenodo update

Use a clean Git checkout of this release and the original [v1.0.0 deposit](https://doi.org/10.5281/zenodo.25070105). The command takes only the processed `data/` tree from the SHA-256 pinned ZIP. It generates the analysis exports from the tracked results, checks the paper, and verifies every archived data and source file. Git metadata, local caches and raw device files stay outside the distribution.

```bash
python scripts/prepare_zenodo.py --prior-archive renewal-qec-data-v1.0.0.zip --out-dir zenodo_release
```

This is a local build. Use a new version of [the existing deposit](https://doi.org/10.5281/zenodo.25070104) to retain its concept DOI. The three deposit files are `renewal-qec-data-v2.0.0.zip`, `ZENODO_README.md` and `SHA256SUMS.txt`. The separate `zenodo_metadata.json` is a metadata template for the deposit. The concept DOI covers all versions. The old version DOI continues to refer to v1.0.0.
