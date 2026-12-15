# Reproducibility Guide

This document maps every analytical theorem, main figure, supplementary figure, and quantitative table in:

> **Temporal fault memory and the limits of local noise calibration in quantum error correction**  
> Aurélien Pélissier (2026)

to its exact verification script, Lean 4 formalization, archived JSON summary (`results/`), parameter configuration, and reproduction command.

---

## 1. Environment & Data Provenance

- **Pinned Python environment:** Exact package versions used for verification and figure/table regeneration are recorded in [`requirements-lock.txt`](requirements-lock.txt) (Python 3.12, NumPy 2.2.6, SciPy 1.18.1, Stim 1.16.0, PyMatching 2.4.0, LDPC 2.4.1, BeliefMatching 0.2.0, Matplotlib 3.11.2).
- **Clean install & test suite:**
  ```bash
  python -m venv .venv && source .venv/bin/activate
  pip install -e ".[all]"
  pytest -v
  ```
  The test suite explicitly separates:
  1. **Library API & safety tests** (`tests/test_library_api.py`): pure library invariants, paired FSS bootstrap, and safe Zenodo extraction / checksum checks.
  2. **Archived-result validation** (`tests/test_paper_reproduction.py`): verifies numerical consistency of all tracked `results/*.json` archives against published manuscript headlines.
  3. **Live regeneration tests** (`tests/test_regeneration.py`, `tests/test_followup_experiments.py`): independently regenerates exact rational results, CSS audits, fast (`--quick`) experiments, circuit-exact 50-digit Decimal / direct XOR-convolution audits, and all 22 figures (`fig1`–`fig6`, `figS1`–`figS16`) + 22 supplementary tables into a temporary directory without relying on cached figure files.
  A ready-to-enable GitHub Actions workflow separating these three jobs is provided in [`scripts/ci_workflow.yml`](scripts/ci_workflow.yml) (copy to `.github/workflows/ci.yml` to enable automated CI on GitHub).
- **Archival per-batch datasets (`data/`):** Hosted on Zenodo under concept DOI `10.5281/zenodo.25070104` (release record `25070105`, 8.40 MB, containing all 9 processed simulation & hardware subdirectories under `data/`). Download safely into a dedicated archival folder without overwriting tracked repository files:
  ```bash
  renewal-qec fetch-zenodo --record-id 25070105 --dest data/zenodo --import-data-dir data
  ```
- **Raw superconducting hardware binaries:** Hosted publicly on Zenodo:
  - Google Quantum AI: [2024 Willow & $d=29$ repetition code (`10.5281/zenodo.13273331`)](https://doi.org/10.5281/zenodo.13273331), [2025 dynamic surface codes (`10.5281/zenodo.14238907`)](https://doi.org/10.5281/zenodo.14238907), [2026 RL-control Willow (`10.5281/zenodo.18896801`)](https://doi.org/10.5281/zenodo.18896801), and [2026 paired Willow stability & memory (`10.5281/zenodo.24142014`)](https://doi.org/10.5281/zenodo.24142014).
  - IBM Quantum Heron repetition codes (`ibm_kingston`, `ibm_pittsburgh`, `ibm_fez`): [Stein et al. 2026 (`10.5281/zenodo.20768087`)](https://doi.org/10.5281/zenodo.20768087).
  - Rigetti Ankaa-2 stability experiments (with and without physical resets + complex IQ readout): [Caune et al. 2026 (`10.5281/zenodo.15364358`)](https://doi.org/10.5281/zenodo.15364358).
  Note that physical acquisition chronology is not independently established in the Google public archives; all cross-shot evaluations track rates sequentially using preceding records in file order.

---

## 2. Analytical Theorems, Propositions & Corollaries

All analytical claims are verified both by exact rational arithmetic in Python (`renewal_qec.exact`, `renewal_qec.css`) and by machine-checked Lean 4 proofs (`lean/`, zero `sorry`s, standard axioms `[propext, Classical.choice, Quot.sound]` only):

| Manuscript Result | Summary | Python Script & Result JSON | Lean 4 Module |
| :--- | :--- | :--- | :--- |
| **Theorem 1** | Arbitrary-horizon $K$ non-identifiability & minimax relative excess risk $\frac{10}{21K-7}$ | `experiments/02_general_theory_and_mle.py` → `results/general_theory_and_calibration.json` | `lean/RenewalQEC/HorizonNonIdentifiability.lean` |
| **Theorem 2** | Universal arbitrary-rate CSS & qLDPC finite-horizon reversal ($v_* = N_0/(N_0+N_{\ell})$) | `experiments/03_css_and_qldpc_verification.py` → `results/multilogical_css_qldpc.json`, `results/validation_css_burst_bootstrap.json` | `lean/RenewalQEC/CSSNonIdentifiability.lean` |
| **Corollary S1** | Three-round witness (`Law A` vs `Law B`, $29/45$ vs $1024/1755$) & minimax floor $3809/469476$ ($0.8113$ pp) | `experiments/01_exact_theory_and_witness.py` → `results/exact_theory_verification.json` | `lean/RenewalQEC/ThreeRoundWitness.lean` |
| **Theorem S1** | Two-round switching boundary ($2b^d > a^{d-w}c^w + a^w c^{d-w}$) & excess risk $1/24$ | `experiments/01_exact_theory_and_witness.py`, `experiments/02_general_theory_and_mle.py` | `lean/RenewalQEC/TwoRoundSwitching.lean` |
| **Corollary S2** | Fixed-code CSS nonvanishing relative minimax excess risk as $p \to 0^+$ | `experiments/03_css_and_qldpc_verification.py` → `results/multilogical_css_qldpc.json` | `lean/RenewalQEC/CSSRelativeRisk.lean` |
| **Theorem S2** | Sequential KL information lower bound on decision-oriented calibration cost ($\alpha=\beta=0.05$) | `experiments/16_risk_matrix_and_info_lower_bound.py`, `experiments/witness_tolerance_check.py` → `results/risk_matrix_and_info_bounds.json`, `results/witness_tolerance_check.json` | Verified in `tests/test_robust_and_bounds.py` |
| **Propositions S1–S2** | Overlapping-check renewal identification (noiseless & unknown unequal readout rates $q_L, q_R$) | `experiments/01_exact_theory_and_witness.py` → `results/exact_theory_verification.json` | `lean/RenewalQEC/SyndromeIdentification.lean` |
| **Theorem S3** | Finite-sample certified decision margins via outward interval arithmetic | `experiments/01_exact_theory_and_witness.py` → `results/exact_theory_verification.json` | `lean/RenewalQEC/FiniteSampleCertification.lean` *(original label `Theorem S2`)* |
| **Theorem S4** | Anytime-valid sequential logical-risk certificate via mixture likelihood-ratio e-process | `src/renewal_qec/sequential_certification.py`, `experiments/13_adaptive_robustness.py` → `results/adaptive_robustness.json` | Verified empirically across 9,000 adaptive-stopping replicates (`tests/test_sequential_certification.py`) |
| **Theorem S5** | Uncertainty-aware paired cross-decoding risk-matrix certification | `experiments/16_risk_matrix_and_info_lower_bound.py` → `results/risk_matrix_and_info_bounds.json` | Verified in `tests/test_robust_and_bounds.py` |
| **Proposition S3** | Model-free reference-decoder disagreement safety bound | `experiments/15_robust_adaptive_calibration.py` → `results/robust_adaptive_calibration.json` | Verified in `tests/test_robust_and_bounds.py` |
| **Theorem S6 & Corollary S3** | Robustness of CSS logical non-identifiability under phenomenological noisy syndrome extraction ($q^{K\mu_{\min}}/p \to \kappa < \kappa_c$), three-level noise-scaling hierarchy (subcritical global lower bound / supercritical witness collapse / fixed-$q$ global disappearance), and exact $10/71$ proportional plateau on $[[3,1,3]]$ | `src/renewal_qec/noisy_correlated.py`, `experiments/20_noisy_and_correlated_theory.py` → `results/noisy_and_correlated_theory.json` | `lean/RenewalQEC/NoisySyndromeCSS.lean` + `tests/test_noisy_correlated.py` |
| **Theorem S7** | Robustness under destructive terminal data-qubit readout noise $q_{\mathrm{data}} = c_{\mathrm{data}} p$ simultaneously with $q^K = o(p)$ | `experiments/20_noisy_and_correlated_theory.py` → `results/noisy_and_correlated_theory.json` | `lean/RenewalQEC/TerminalReadoutCSS.lean` + `tests/test_noisy_correlated.py` |
| **Theorem S8** | Combined robustness under weak ($p_e = o(p^{|e|})$) & critical ($p_e = c_e p^{|e|}$) spatially correlated background faults plus noisy syndrome extraction, $d_X=5$ arbitrarily large pair-rate survival ($\lambda_R > 0$), and exact $[[5,1,5]]$ threshold invariance | `experiments/20_noisy_and_correlated_theory.py` → `results/noisy_and_correlated_theory.json` | `lean/RenewalQEC/SpatiallyCorrelatedCSS.lean` + `tests/test_noisy_correlated.py` |
| **Proposition S4** | Geometric trichotomy under linear-rate correlated pairs ($p_e = c_e p$): (i) $d_{\mathrm{eff}}=3$ invariance, (ii) $d_{\mathrm{eff}}=2$ collapse of the original $O(p^2)$ witness, and (iii) $d_{\mathrm{eff}}=2$ order-$\Theta(p)$ global obstruction for $M_{\mathrm{single}}(1-v_{\mathrm B}) < C_{\mathrm{pair}} < M_{\mathrm{single}}$ ($2/(3K+1) = 2/7$ on $[[3,1,3]]$) | `experiments/20_noisy_and_correlated_theory.py` → `results/noisy_and_correlated_theory.json` | `lean/RenewalQEC/LinearCorrelatedPairsCSS.lean` + `tests/test_noisy_correlated.py` |

To verify all Lean 4 proofs from scratch:
```bash
cd lean && lake build
```

---

## 3. Main Figures (`figures/fig1`–`fig6`)

Regenerate all 6 main figures directly from `results/*.json` into a chosen output directory:
```bash
python scripts/make_main_figures.py --out-dir figures_reproduced
```

| Main Figure | Figure Script & Filter | Result JSON(s) | Upstream Experiment Script |
| :--- | :--- | :--- | :--- |
| **Fig. 1** (`fig1_witness.pdf`, `.png`) | `scripts/make_main_figures.py --figures 1` | `results/exact_theory_verification.json` (+ `renewal_qec.exact`) | `experiments/01_exact_theory_and_witness.py` |
| **Fig. 2** (`fig2_general_theory.pdf`) | `scripts/make_main_figures.py --figures 2` | `results/general_theory_and_calibration.json`, `results/extended_theory_summary.json`, `results/multilogical_css_qldpc.json` | `experiments/02_general_theory_and_mle.py`, `experiments/03_css_and_qldpc_verification.py` |
| **Fig. 3** (`fig3_memory_hierarchy.pdf`) | `scripts/make_main_figures.py --figures 3` | `results/exact_bayes_d3_validation.json`, `results/memory_hierarchy_summary.json` | `experiments/04_exact_bayes_d3_surface.py`, `experiments/05_memory_hierarchy.py` |
| **Fig. 4** (`fig4_scaling_phase_diagram.pdf`) | `scripts/make_main_figures.py --figures 4` | `results/scaling_phase_diagram.json`, `results/threshold_fss_validation.json` | `experiments/06_scaling_and_fss_thresholds.py` |
| **Fig. 5** (`fig5_decision_calibration.pdf`) | `scripts/make_main_figures.py --figures 5` | `results/adaptive_repetition.json`, `results/robust_adaptive_calibration.json`, `results/adaptive_surface_code.json`, `results/risk_matrix_and_info_bounds.json` | `experiments/10_adaptive_repetition.py`, `experiments/11_adaptive_surface_code.py`, `experiments/15_robust_adaptive_calibration.py`, `experiments/16_risk_matrix_and_info_lower_bound.py` |
| **Fig. 6** (`fig6_experimental_hardware.pdf`) | `scripts/make_main_figures.py --figures 6` | `results/nested_cross_hardware.json`, `results/rigetti_reset_intervention.json`, `results/conditional_hardware_prediction.json`, `results/cross_hardware_validation.json`, `results/validation_css_burst_bootstrap.json` | `experiments/14_cross_hardware_benchmark.py`, `experiments/17_nested_cross_hardware.py`, `experiments/18_rigetti_reset_intervention.py`, `experiments/19_conditional_hardware_prediction.py` |

---

## 4. Supplementary Figures (`figures/figS1`–`figS16`)

Regenerate all 16 supplementary figures directly from `results/*.json`:
```bash
python scripts/make_supplementary_figures.py --out-dir figures_reproduced
```

| Supplementary Figure | Result JSON(s) | Upstream Experiment Script |
| :--- | :--- | :--- |
| **Fig. S1** (`figS1_recurrence_switching.pdf`) | `results/general_theory_and_calibration.json` (+ `renewal_qec.exact`) | `experiments/02_general_theory_and_mle.py` |
| **Fig. S2** (`figS2_css_verification.pdf`) | `results/validation_css_burst_bootstrap.json`, `results/multilogical_css_qldpc.json` | `experiments/03_css_and_qldpc_verification.py` |
| **Fig. S3** (`figS3_calibration_reliability.pdf`) | `results/validation_css_burst_bootstrap.json` | `experiments/02_general_theory_and_mle.py` |
| **Fig. S4** (`figS4_threshold_robustness.pdf`) | `results/threshold_fss_validation.json` | `experiments/06_scaling_and_fss_thresholds.py` |
| **Fig. S5** (`figS5_geometry_and_suppression.pdf`) | `results/scaling_phase_diagram.json`, `results/threshold_fss_validation.json` | `experiments/06_scaling_and_fss_thresholds.py` |
| **Fig. S6** (`figS6_matched_memory_models.pdf`) | `results/expanded_replay_summary.json` | `experiments/07_matched_replay_and_mismatch.py` |
| **Fig. S7** (`figS7_geometry_and_inference_schedule.pdf`) | `results/scaling_summary.json`, `results/expanded_replay_summary.json` | `experiments/07_matched_replay_and_mismatch.py` |
| **Fig. S8** (`figS8_latent_memory_and_detector_correlations.pdf`) | `results/exact_bayes_d3_validation.json`, `results/validation_css_burst_bootstrap.json` | `experiments/04_exact_bayes_d3_surface.py`, `experiments/08_hardware_transfer_and_bursts.py` |
| **Fig. S9** (`figS9_calibration_reliability_and_robustness.pdf`) | `results/adaptive_robustness.json`, `results/robust_adaptive_calibration.json` | `experiments/13_adaptive_robustness.py`, `experiments/15_robust_adaptive_calibration.py` |
| **Fig. S10** (`figS10_calibration_cost_and_risk_bounds.pdf`) | `results/adaptive_repetition.json`, `results/risk_matrix_and_info_bounds.json` | `experiments/10_adaptive_repetition.py`, `experiments/16_risk_matrix_and_info_lower_bound.py` |
| **Fig. S11** (`figS11_cross_hardware_characterization.pdf`) | `results/cross_hardware_validation.json`, `results/conditional_hardware_prediction.json` | `experiments/14_cross_hardware_benchmark.py`, `experiments/19_conditional_hardware_prediction.py` |
| **Fig. S12** (`figS12_hardware_transfer.pdf`) | `results/hardware_joint_temporal.json`, `results/extended_hardware_summary.json`, `results/hardware_transfer_summary.json`, `results/validation_css_burst_bootstrap.json` | `experiments/08_hardware_transfer_and_bursts.py`, `experiments/09_hardware_raw_willow.py` |
| **Fig. S13** (`figS13_experimental_robustness.pdf`) | `results/extended_hardware_summary.json`, `results/validation_css_burst_bootstrap.json` | `experiments/08_hardware_transfer_and_bursts.py`, `experiments/09_hardware_raw_willow.py` |
| **Fig. S14** (`figS14_noisy_and_correlated_theory.pdf`) | `results/noisy_and_correlated_theory.json` | `experiments/20_noisy_and_correlated_theory.py` |
| **Fig. S15** (`figS15_circuit_and_spatial_transition.pdf`) | `results/circuit_level_robustness.json`, `results/spatial_mechanism_transition.json` | `experiments/21_circuit_level_robustness.py`, `experiments/22_spatial_mechanism_transition.py` |
| **Fig. S16** (`figS16_hardware_readout_and_geometry.pdf`) | `results/hardware_readout_degradation.json`, `results/hardware_geometry_selection.json` | `experiments/23_hardware_readout_degradation.py`, `experiments/24_hardware_geometry_selection.py` |

---

## 5. Quantitative Tables

Regenerate Markdown and LaTeX tables directly from `results/*.json`:
```bash
python scripts/make_supplementary_tables.py --out-dir tables_reproduced --latex
```

| Table | Content | Source JSON | Reproduction Command |
| :--- | :--- | :--- | :--- |
| **Table 1** (main) | Six public superconducting hardware archives across Google, IBM, and Rigetti | `results/cross_hardware_validation.json` | `python experiments/14_cross_hardware_benchmark.py` |
| **Table S1** | Two-round syndrome classes & exact switching examples | `results/exact_theory_verification.json` | `python experiments/01_exact_theory_and_witness.py` |
| **Table S2** | 12 canonical multi-logical CSS & qLDPC codes (72 multi-logical / 199 total sectors) | `results/multilogical_css_qldpc.json` | `python experiments/03_css_and_qldpc_verification.py` |
| **Table S3** | Noisy-readout calibration complexity ladder (`195 / 395` MLE vs `66.2M` Hoeffding) | `results/general_theory_and_calibration.json`, `results/extended_theory_summary.json` | `python experiments/02_general_theory_and_mle.py` |
| **Table S4** | 600-trial constrained vs. unconstrained 64-bin MLE error, $\hat r_1=0$ boundary fraction & 95% Wald coverage | `results/validation_css_burst_bootstrap.json` | `python experiments/02_general_theory_and_mle.py --trials 600` |
| **Table S5** | Manuscript-to-code reproducibility map | — | See this document |
| **Table S6** | Exact Bayesian vs. FastExchange decoding on `[[9,1,3]]` (16,384 paired shots + exact $T=5$) | `results/exact_bayes_d3_validation.json` | `python experiments/04_exact_bayes_d3_surface.py` |
| **Table S7** | Controlled 7/8-arm memory-length hierarchy (40,960 paired circuits) | `results/memory_hierarchy_summary.json` | `python experiments/05_memory_hierarchy.py --summarize-only` |
| **Table S8** | Effective crossover sensitivity (`Log.-quad`, `Poly.-quad`, `Log.+irrel.`, $\Lambda=1$, pairwise) | `results/threshold_fss_validation.json` | `python experiments/06_scaling_and_fss_thresholds.py --summarize-only` |
| **Table S9** | Expanded 19-condition matched replay rates & within-condition Bonferroni-3 95% CIs (48,640 circuits) | `results/expanded_replay_summary.json` | `python experiments/07_matched_replay_and_mismatch.py --summarize-only` |
| **Table S10** | Archived 120-batch scaling disaggregation (276,480 circuits) & 4-layout geometry | `results/scaling_summary.json`, `results/scaling_phase_diagram.json` | `python experiments/07_matched_replay_and_mismatch.py --summarize-only` |
| **Table S11** | Fault-to-detector $L_2$ attenuation & hardware-informed burst sweep | `results/exact_bayes_d3_validation.json`, `results/validation_css_burst_bootstrap.json` | `python experiments/04_exact_bayes_d3_surface.py`, `experiments/08_hardware_transfer_and_bursts.py --summarize-only` |
| **Table S12** | Exact 3-qubit repetition-code adaptive calibration ($T=6$, 300 reps) & conventional stopping baselines | `results/adaptive_repetition.json`, `results/robust_adaptive_calibration.json` | `python experiments/10_adaptive_repetition.py`, `python experiments/15_robust_adaptive_calibration.py` |
| **Table S13** | Surface-code adaptive calibration: exact $d=3$ FWHT & scalable $d=5$–$11$ `FastExchange` | `results/adaptive_surface_code.json` | `python experiments/11_adaptive_surface_code.py --distances 3 5 7 9 11` |
| **Table S14** | Sequential KL calibration cost lower bounds (Theorem S2, $\alpha=\beta=0.05$) & witness tolerance sweep | `results/risk_matrix_and_info_bounds.json`, `results/witness_tolerance_check.json` | `python experiments/16_risk_matrix_and_info_lower_bound.py`, `python experiments/witness_tolerance_check.py` |
| **Table S15** | Uncertainty-aware marginal vs. paired risk-matrix audit at $d=5, 7, 11$ (Theorem S5) | `results/risk_matrix_and_info_bounds.json` | `python experiments/16_risk_matrix_and_info_lower_bound.py` |
| **Table S16** | Nine adaptive-calibration robustness stress tests (including 9,000-run optional-stopping coverage) | `results/adaptive_robustness.json` | `python experiments/13_adaptive_robustness.py` |
| **Table S17** | Misspecification rescue (`V0`–`V3`, withheld OOF generators, Proposition S3 reference guard) | `results/robust_adaptive_calibration.json` | `python experiments/15_robust_adaptive_calibration.py` |
| **Table S18** | Capacity-matched $K\in\{2,4,8\}$ Baum–Welch HMM vs. renewal & phase-conditioned detector forecasting | `results/conditional_hardware_prediction.json` | `python experiments/19_conditional_hardware_prediction.py` |
| **Table S19** | Independent 46-condition cross-hardware decoding contrasts (IBM, Rigetti, Google; 2.51M held-out shots) | `results/cross_hardware_validation.json` | `python experiments/14_cross_hardware_benchmark.py` |
| **Table S20** | Nested 40/20/40 cross-hardware evaluation, IBM snapshot-clustered CIs & 9 untouched IBM confirmation configs | `results/nested_cross_hardware.json` | `python experiments/17_nested_cross_hardware.py` |
| **Table S21** | Rigetti Ankaa-2 reset intervention interaction $\Delta_{\mathrm{reset}}(r)$ & soft-readout controls | `results/rigetti_reset_intervention.json` | `python experiments/18_rigetti_reset_intervention.py` |
| **Tables S22–S26** | Detailed Google Willow repetition-code ablations, 2024/2026 subgroup/block-length ($b=500, 1000$) sensitivity & 32,768-shot $2\times 2$ factorial | `results/extended_hardware_summary.json`, `results/hardware_joint_temporal.json`, `results/validation_css_burst_bootstrap.json` | `python experiments/08_hardware_transfer_and_bursts.py --summarize-only` |
| **Table S27** | Retrospective adaptive calibration on 2024/2026 Google Willow & 72Q $d=29$ repetition code | `results/adaptive_hardware.json` | `python experiments/12_adaptive_hardware.py` |
| **Table S28** | Conditional cross-hardware prediction (pooled, vendor-demeaned, LOPO, LOCFO, incremental $\Delta R^2$) | `results/conditional_hardware_prediction.json`, `results/cross_hardware_validation.json` | `python experiments/19_conditional_hardware_prediction.py` |
| **Table S29** | Scope and generality summary across noise mechanisms & decoder architectures | — | Synthesized from Sections A–G |
| **Table S30** | Exact MacWilliams FWHT verification of Theorems S6–S8, Corollary S3, and Proposition S4(i)–(iii) ($K=2$) | `results/noisy_and_correlated_theory.json` | `python experiments/20_noisy_and_correlated_theory.py` |
| **Table S31** | Exact Stim circuit-level robustness ($p_{\mathrm{base}}=cp$, $K=2,3,4$, $p=10^{-5}$) & component ablations | `results/circuit_level_robustness.json` | `python experiments/21_circuit_level_robustness.py` |
| **Table S32** | Spatial-correlation mechanism transition ($p_{\mathrm{pair}}=\lambda p$) & asymptotic scaling exponents | `results/spatial_mechanism_transition.json` | `python experiments/22_spatial_mechanism_transition.py` |
| **Table S33** | Hardware intermediate readout degradation ($q_{\mathrm{add}}\in[0\%,10\%]$), geometry-aware indicators & budget-matched edge selection | `results/hardware_readout_degradation.json`, `results/hardware_geometry_selection.json` | `python experiments/23_hardware_readout_degradation.py`, `python experiments/24_hardware_geometry_selection.py` |

---

## 6. Methodological Audit Notes

1. **Exact Bayesian decomposition fields (`results/exact_bayes_d3_validation.json`):**
   - `fe_share_intrinsic_pct` stores $100 \times \Delta_{\mathrm{FE}} / \Delta_{\mathrm{Bayes}}$ (for example, $22.26\%$ on `lag2_indep_z_t4_q002`, where $\Delta_{\mathrm{FE}}=0.4395$ pp and $\Delta_{\mathrm{Bayes}}=1.97426$ pp). An inverted ratio present in `v1.0.2` was corrected in `v1.0.3`; the manuscript itself was unaffected.
   - Both definitions of the full-prior inference gap are stored unambiguously: `fe_minus_bayes_full_pop_pp` (and rounded `fe_minus_bayes_full_pop_table_s5_pp`, matching Table S6's final column $\widehat{R}_P(\delta_{\mathrm{FE},P}) - R_P(\delta_P^*)$) and `paired_inference_gap_full_pp` (equal to `fe_approx_gap_full["delta_pp"]`, the paired-shot contrast $\widehat{R}_P(\delta_{\mathrm{FE},P}) - \widehat{R}_P(\delta_P^*)$ evaluated on identical sampled shots).

2. **Paired joint-shot FSS bootstrap (`src/renewal_qec/scaling.py`, `experiments/06_scaling_and_fss_thresholds.py`):**
   - `paired_bootstrap_fss` and `paired_bootstrap_lambda_crossing` resample the 4-outcome `(c00, c10, c01, c11)` multinomial jointly on every shared `(d, p)` Sweep-A point and draw independent binomials on arm-specific dense near-crossing points within a single replicate-aligned RNG stream.
   - On the original raw shot archives (`paired_joint_bootstrap_audit` inside `results/threshold_fss_validation.json`), the coupled-$X$ FSS fitting windows `[0.025, 0.045]` (Markov-1) and `[0.055, 0.080]` (full renewal) are disjoint (`0` overlapping points), while the independent-$Z$ FSS windows overlap only at the boundary point `p = 0.060` (`corr(p_c^M1, p_c^full) = -0.03`). Joint multinomial resampling confirms every reported Table S8 / Fig. S4 ratio interval to within bootstrap Monte Carlo error (e.g., independent-$Z$ $d=5$–$15$: `1.97x [1.89, 2.06]` vs. `[1.90, 2.06]`).
