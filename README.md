# Renewal Quantum Error Correction

[![PyPI](https://img.shields.io/pypi/v/renewal-qec.svg)](https://pypi.org/project/renewal-qec/)
[![Zenodo preprint](https://img.shields.io/badge/Zenodo-Preprint-1B365D.svg)](https://doi.org/10.5281/zenodo.25506464)
[![Zenodo data DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25070104.svg)](https://doi.org/10.5281/zenodo.25070104)
[![Lean 4](https://img.shields.io/badge/Lean_4-Formalized-blueviolet.svg)](https://github.com/AI-MathPhys/renewal-qec/tree/main/lean)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](https://github.com/AI-MathPhys/renewal-qec/blob/main/LICENSE)
[![Python 3.10+](https://img.shields.io/badge/python-3.10%2B-blue.svg)](https://github.com/AI-MathPhys/renewal-qec/blob/main/pyproject.toml)
[![Manuscript](https://img.shields.io/badge/Manuscript-PDF-1B365D.svg)](https://github.com/AI-MathPhys/renewal-qec/blob/main/manuscript/renewal_qec_manuscript.pdf)

**Manuscript revision.** The [six revised vector figures and reproduction instructions](manuscript/revised/README.md) cover the low-rate bound, burst-noise control, spatial evidence, calibration budgets and distinct IBM cohorts. [The 53-job IBM test](experiments/ibm_transfer.md) evaluates a fixed one-fifth budget on nine additional five-round configurations. Mean logical error across configurations is 0.6393% with the selected edges and 0.6416% with all candidates. Pooling all chain decisions gives 0.5387% and 0.5203%, respectively. Run `python scripts/make_main_figures.py --revised` to redraw them from tracked results. The preprint links and preview below refer to the archived version.

**Renewal Quantum Error Correction (`renewal-qec`)** is a Python library, Lean 4 formalization, and reproducible research suite investigating the temporal information required for optimal logical recovery in quantum error correction.

**[Theorem 3 follow-up experiments](experiments/theorem3/README.md)** cover interval minimax risk, fixed and moving calibration alternatives, an intervention on archived IBM records, noisy readout and spatial extent on rotated patches. [Results and standalone figures](results/theorem3)

Stationary renewal processes can agree on every calibrated temporal window and still call for opposite logical corrections on longer records. For each fixed admissible CSS code of odd X-distance, including the stated qLDPC examples, a pair can incur nonvanishing relative minimax excess at low physical fault rates. Related fixed-code results cover imperfect intermediate checks, destructive terminal readout and specified correlated faults. Full Stim circuits are evaluated at finite rates.

**Lean proofs for the revised paper.** The [current index](lean/CURRENT.md) follows the 37 numbered results at [7c9ff28](https://github.com/Aurelien-Pelissier/renewal-quantum-error-latex/tree/7c9ff285d6e33fbd23bc6585657fd57520782611), including the sharp calibration threshold and the localized surface-code limits. The bundled PDF, figure checks and reproduction tables below retain their own pinned revision.

**Theorem 3 and Figure 3.** The [revised manuscript](manuscript/renewal_qec_manuscript.pdf#page=7) extends the [earlier preprint](https://doi.org/10.5281/zenodo.25506464). In the ideal repetition model a common decoder approaches each oracle uniformly over an interval exactly when its lower endpoint is at or above an explicit cutoff. The calibrated Markov model loses in exponent at every fixed mismatched recurrence. In the archived PDF, Figure 3a,b retains the original two-law example. The [new plotting script](scripts/plot_theorem3.py) adds the cutoff, intervals and calibration comparisons for the next revision. [Numerical certificates and scope](experiments/transition/README.md) · [Theorem 3 in Lean](lean/RenewalQEC/IntervalTheorem.lean) · [Uniform rate](lean/RenewalQEC/RateTheorem.lean) · [Proof guide](lean/INTERVAL.md) · [Paper index](manuscript/INDEX.md) · [Figure 3a,b values](results/truncation_risks.csv) · [Table S2](results/distance_readout.json)

The repository provides exact rational verification of analytical results, machine-checked Lean 4 proofs, syndrome-based temporal calibration, exact Bayesian logical-coset decoding, history-aware surface-code simulations, finite-size scaling analyses, decision-oriented adaptive calibration with anytime-valid stopping certificates, and multi-vendor superconducting hardware diagnostics across IBM Heron, Rigetti Ankaa-2, and Google Willow. Its central objective is to identify which aspects of noise dynamics must be preserved for logical recovery, rather than to establish the universal superiority of a particular decoder or noise representation.

<p align="center">
  <a href="figures/fig1_witness.pdf"><img src="figures/fig1_witness.png" width="94%" alt="Figure 1. Two laws agree on adjacent fault statistics but require opposite logical recoveries for the same three-round record."/></a>
</p>

*Figure 1.* Both laws assign the same probabilities to every adjacent two-round fault pattern. Given the all-zero three-round syndrome record, law A favors a logical flip (64.4%) and law B favors the identity (58.3%).

[Figure 1 PDF](figures/fig1_witness.pdf) · [All 19 figures in preprint order](figures/README.md)

> **Accompanying Paper, Formalization & Archival Data**  
> **Temporal fault memory and the limits of local noise calibration in quantum error correction** — Aurélien Pélissier (Zenodo preprint)
> [Read the preprint on Zenodo](https://doi.org/10.5281/zenodo.25506464) · [Manuscript PDF](https://github.com/AI-MathPhys/renewal-qec/blob/main/manuscript/renewal_qec_manuscript.pdf) · [Reproducibility Map](https://github.com/AI-MathPhys/renewal-qec/blob/main/REPRODUCIBILITY.md) · [Lean 4 Proofs (`lean/`)](https://github.com/AI-MathPhys/renewal-qec/tree/main/lean) · [Zenodo Data Archive (`10.5281/zenodo.25070104`)](https://doi.org/10.5281/zenodo.25070104) · [PyPI Package](https://pypi.org/project/renewal-qec/)

---

## What `renewal-qec` Provides

- **Finite-Horizon Non-Identifiability & Physical Robustness (`exact.py`, `css.py`, `noisy_correlated.py`, `circuit_exact.py`, `lean/`):** Exact rational verification of analytical results — arbitrary-horizon minimax relative excess risk $\frac{10}{21K - 7}$ (**Theorem 1**), the common minimax lemma (**Lemma S1**), three-round witness and minimax floor $3809/469476$ (**Corollary S1**), two-round switching boundary (**Theorem S1**), automated GF(2) + Sum-Over-Subsets verification of the arbitrary-rate CSS extension (**Theorem 2** and **Corollary S2**) across 199 single- and multi-logical CSS/qLDPC code sectors, noiseless and noisy-readout identification (**Propositions S3–S4**), finite-sample certified decision intervals (**Theorem S9**), exact MacWilliams FWHT verification of robustness to imperfect intermediate syndrome extraction (**Theorem S2**, **Corollary S3**), destructive terminal data-qubit readout (**Theorem S3**), spatially correlated background faults (**Theorem S4**), and linear-rate correlated pairs (**Proposition S1(i)–(iii)**), plus exact 80-bit `longdouble` / 50-digit `Decimal` Stim circuit-level FWHT verification preserving mutually exclusive gate-error channels (`circuit_exact.py`). The [Lean proof map](lean/MANUSCRIPT.md) lists the checked claims and their assumptions, including the uniform bound in A.3 and the [absolute minimax limits](lean/RenewalQEC/MethodsBoundaryExcess.lean) in A.6. The Lean 4 proofs use only standard axioms and no placeholders (3785 audited declarations across the library, including the distance results and the shared rate argument).
- **Temporal Models & Syndrome Calibration (`models.py`, `calibration.py`):** Stationary renewal and hidden-Markov fault models, exact stationary Markov-$k$ surrogates that preserve $(k+1)$-round joint distributions while removing longer conditional memory, and 64-bin full-likelihood / overlap calibration under unknown readout noise.
- **Exact & History-Aware Surface-Code Decoding (`exact_bayes.py`, `fast_exchange.py`):** Zero-variance exact Bayesian logical-coset decoding on small rotated surface codes via MacWilliams Walsh-Hadamard duality, alongside a vectorized two-pass density-ratio belief-propagation + PyMatching engine for controlled distance-scaling studies.
- **Threshold Scaling & Hardware Diagnostics (`scaling.py`, `hardware.py`, `stats.py`):** Binomial-MLE finite-size scaling (FSS) collapse with paired joint-shot bootstrap ratios, error-suppression factor ($\Lambda$) estimation, stratified block-bootstrap inference, elapsed-age detector forecasting, Spitz lag inversion, and sequential rate tracking using preceding records in file order (noting that physical acquisition chronology is not independently established in the Google public superconducting hardware archives).
- **Decision-Oriented Adaptive Calibration & Cross-Hardware Validation (`decision_risk.py`, `sequential_certification.py`, `adaptive_calibration.py`):** Expected logical-regret acquisition ($\Delta\mathcal G(\pi)/c(a)$) for exact coset and scalable cross-decoding risk matrices, anytime-valid mixture likelihood-ratio e-process stopping certificates (**Theorem S10**), sequential KL calibration-cost lower bounds (**Theorem S11**), uncertainty-aware paired risk-matrix certification (**Theorem S12**), model-free reference-decoder disagreement safety guards (**Proposition S5**), and cross-vendor superconducting hardware benchmarks across IBM Heron, Rigetti Ankaa-2, and Google Willow (46 retrospective conditions across 2.51M held-out shots + 9 strictly untouched IBM confirmation configurations + 21-condition readout-degradation sweeps + 30-condition budget-matched decision-sensitive edge selection).

---

## Installation

Requires **Python 3.10+**. The core library depends only on `numpy`, `scipy`, and `pyyaml`:

```bash
pip install renewal-qec
```

For circuit-level surface-code simulations, exact MacWilliams FWHT decoding, and figure generation (`stim`, `pymatching`, `ldpc`, `beliefmatching`, `matplotlib`):

```bash
pip install "renewal-qec[all]"
```

For local development or reproducing the paper experiments (exact environment versions used for the manuscript are pinned in [`requirements-lock.txt`](requirements-lock.txt)):

```bash
git clone https://github.com/AI-MathPhys/renewal-qec.git
cd renewal-qec
python -m venv .venv && source .venv/bin/activate
pip install -e ".[all]"
pytest -v
```

---

## Quickstart

```python
import renewal_qec as rq

# 1. Verify exact three-round logical decision reversal (Corollary S1)
report = rq.verify_all_exact_claims()
w = report["three_round_witness"]
print("Law A P(X_L | 00,00,00) =", w["posterior_X123_A"])  # 29/45 (64.44%)
print("Law B P(I   | 00,00,00) =", w["posterior_I_B"])     # 1024/1755 (58.35%)

# 2. Check arbitrary-rate CSS & qLDPC non-identifiability (Theorem 2 & Corollary S2)
gb42 = rq.generalized_bicycle_code(21, [0, 2, 6], [0, 2, 3, 4], name="GB [[42,6,5]]")
res = gb42.verify_non_identifiability(max_d_search=5)
print(f"{gb42.name}: k={res['k']}, v*={res['v_star']:.3f}, other leading classes={res['n_other_nontrivial_leading']}")

# 3. Build a lag-2 renewal law and its exact adjacent-round Markov-1 surrogate
full_law = rq.EdgeHMM.from_renewal(rq.lag_k_renewal_hazards(rate_target=0.03, lag=2, return_prob=0.75))
markov1  = rq.markov_surrogate(full_law, order=1)
```

A CLI is also installed automatically:

```bash
renewal-qec info                                 # Version and installed backends
renewal-qec verify-theory --p 1e-3 --max-k 6     # Theorem 1, Corollary S1, Thm. S1, Props. S3-S4, Thm. S9
renewal-qec check-css --code toric --param 3     # Theorem 2 & Corollary S2 on canonical CSS/qLDPC codes
```

---

## Reproducing the Paper

See [`REPRODUCIBILITY.md`](REPRODUCIBILITY.md) for a complete mapping of every finalized manuscript theorem (`Theorems 1–3`, `Lemma S1`, `Corollaries S1–S3`, `Theorems S1–S12`, `Propositions S1–S5`), main figure (`Fig. 1`–`Fig. 6`), supplementary figure (`Fig. S1`–`Fig. S13`), main Table 1, and supplementary tables (`Table S1`–`Table S15`) to its script, result archive, and reproduction command.

The figure and table scripts use the tracked results. The [original Zenodo data deposit](https://doi.org/10.5281/zenodo.25070105) supplies the earlier processed batches for reaggregation. It predates the later experiments. Use the following command only if the data directory is absent.

```bash
renewal-qec fetch-zenodo --record-id 25070105 --dest data/zenodo --import-data-dir data
```

### Experiment Scripts

| Script | Scope | Fast Check |
| :--- | :--- | :--- |
| [`experiments/01_exact_theory_and_witness.py`](experiments/01_exact_theory_and_witness.py) | Exact rational verification of Corollary S1, Theorem S1, Propositions S3–S4 & Theorem S9 (Fig. 1, SI A.1 & C.1–C.3) | `python experiments/01_exact_theory_and_witness.py` |
| [`experiments/02_general_theory_and_mle.py`](experiments/02_general_theory_and_mle.py) | Arbitrary-horizon minimax risk (Theorem 1), CRLB & 600-trial constrained/unconstrained MLE with Wald coverage (Fig. 2a–b, Figs. S1, S5, Table S3) | `python experiments/02_general_theory_and_mle.py --quick` |
| [`experiments/03_css_and_qldpc_verification.py`](experiments/03_css_and_qldpc_verification.py) | Arbitrary-rate CSS & qLDPC verification across all 199 sectors: 7 standard + 120 random single-logical, 12 canonical + 60 random multi-logical (Theorem 2, Corollary S2, Fig. 2c, Fig. S2, Table S1) | `python experiments/03_css_and_qldpc_verification.py --quick` |
| [`experiments/04_exact_bayes_d3_surface.py`](experiments/04_exact_bayes_d3_surface.py) | Exact MacWilliams FWHT Bayesian decoding on `[[9,1,3]]` & burst detector mapping (Fig. 3c–d, Table S4) | `python experiments/04_exact_bayes_d3_surface.py --quick` |
| [`experiments/05_memory_hierarchy.py`](experiments/05_memory_hierarchy.py) | Controlled Markov-order hierarchy across 40,960 paired circuits (Fig. 3e–h, Table S5) | `python experiments/05_memory_hierarchy.py --summarize-only` |
| [`experiments/06_scaling_and_fss_thresholds.py`](experiments/06_scaling_and_fss_thresholds.py) | Surface-code scaling ($d=3\text{–}15$), paired-bootstrap FSS crossovers across all Table S6 models & 36-cell regime map (Fig. 4, Figs. S6–S7, Table S6) | `python experiments/06_scaling_and_fss_thresholds.py --summarize-only --quick` |
| [`experiments/07_matched_replay_and_mismatch.py`](experiments/07_matched_replay_and_mismatch.py) | Matched four-arm renewal vs. HMM replays (48,640 circuits with Bonferroni-3 CIs) & 276,480-circuit archived audit (Fig. S8, SI E.3) | `python experiments/07_matched_replay_and_mismatch.py --summarize-only` |
| [`experiments/08_hardware_transfer_and_bursts.py`](experiments/08_hardware_transfer_and_bursts.py) | Willow hardware subgroups, bootstrap block-length sensitivity ($b=500,1000$), $2\times 2$ factorial & burst sweep (Fig. S12, Table S15) | `python experiments/08_hardware_transfer_and_bursts.py --summarize-only --quick` |
| [`experiments/09_hardware_raw_willow.py`](experiments/09_hardware_raw_willow.py) | From-scratch raw Willow `.b8` decoding (Spitz, sequential file-order rate tracking, BeliefMatching & detector forecasting) | `python experiments/09_hardware_raw_willow.py --help` |
| [`experiments/10_adaptive_repetition.py`](experiments/10_adaptive_repetition.py) | Decision-oriented adaptive calibration on exact 3-qubit repetition codes: witness Laws A/B, multi-lag $T=6$, & 45-law unknown-readout nuisance (Fig. 5b–c, Fig. S10a, Table S7) | `python experiments/10_adaptive_repetition.py --quick` |
| [`experiments/witness_tolerance_check.py`](experiments/witness_tolerance_check.py) | Exact Laws A/B tolerance sweep ($\varepsilon \in \{10\%, 5\%, 2\%\}$) & Theorem S11 KL lower bounds at $\alpha=\beta=0.05$ (SI E.5, Table S9) | `python experiments/witness_tolerance_check.py --replicates 20` |
| [`experiments/11_adaptive_surface_code.py`](experiments/11_adaptive_surface_code.py) | Adaptive calibration on rotated surface codes: Stage A exact $d=3$ FWHT & Stage B scalable $d=5$–$11$ `FastExchange` (Fig. 5d, Table S8) | `python experiments/11_adaptive_surface_code.py --distances 3 --quick` |
| [`experiments/12_adaptive_hardware.py`](experiments/12_adaptive_hardware.py) | Retrospective sequential adaptive calibration on 2024 & 2026 Google Willow memories and 72Q $d=29$ repetition code (SI F.5) | `python experiments/12_adaptive_hardware.py --help` |
| [`experiments/13_adaptive_robustness.py`](experiments/13_adaptive_robustness.py) | Nine adaptive-calibration stress tests: non-renewal misspecification, off-grid laws, unknown readout, adversarial priors, $c_0$/$N_a$/$\varepsilon$ sweeps, 9,000-run optional-stopping coverage & horizon-capped abstention (Fig. S9a–b, SI E.6) | `python experiments/13_adaptive_robustness.py --quick` |
| [`experiments/14_cross_hardware_benchmark.py`](experiments/14_cross_hardware_benchmark.py) | Standardized 46-condition cross-hardware benchmark (2.51M held-out shots across IBM Heron, Rigetti Ankaa-2 reset intervention, & Google Willow static/dynamic/stability; Fig. 6, Fig. S13, Table 1) | `python experiments/14_cross_hardware_benchmark.py --help` |
| [`experiments/15_robust_adaptive_calibration.py`](experiments/15_robust_adaptive_calibration.py) | Misspecification-robust adaptive calibration (heterogeneous library, low-dim Bernstein adequacy guard, Proposition S5 disagreement safety guard, withheld OOF generators, conventional TV/KL/param-tol stopping baselines & 38-condition hardware safety suite; Fig. 5b, Fig. S9c–d, Table S11) | `python experiments/15_robust_adaptive_calibration.py --quick` |
| [`experiments/16_risk_matrix_and_info_lower_bound.py`](experiments/16_risk_matrix_and_info_lower_bound.py) | Theorem S12 uncertainty-aware marginal vs. paired cross-decoding risk certification ($d=5,7$ across $N=2\text{k},8\text{k},32\text{k}$ + $d=11$ sample-complexity audit) & Theorem S11 sequential KL calibration cost lower bounds (Fig. 5d, Fig. S10b–d, Tables S9–S10) | `python experiments/16_risk_matrix_and_info_lower_bound.py --quick` |
| [`experiments/17_nested_cross_hardware.py`](experiments/17_nested_cross_hardware.py) | Chronological 40/20/40 nested cross-hardware evaluation, IBM snapshot-level cluster bootstrap, & 9 strictly untouched confirmatory IBM configurations (54 snapshots, 967k test shots; Fig. 6a, Table S12) | `python experiments/17_nested_cross_hardware.py --help` |
| [`experiments/18_rigetti_reset_intervention.py`](experiments/18_rigetti_reset_intervention.py) | Rigetti Ankaa-2 unpaired-between-arms difference-in-differences reset interaction $\Delta_{\mathrm{reset}}(r)$, circuit-native `M(p)` lag-2 readout decomposition (86.7% share), IQ stratification, & true per-shot soft-IQ MWPM control (Fig. 6b,d, Table S13) | `python experiments/18_rigetti_reset_intervention.py --help` |
| [`experiments/19_conditional_hardware_prediction.py`](experiments/19_conditional_hardware_prediction.py) | Within-vendor, LOPO (8 devices), LOCFO (5 families), & incremental $\Delta R^2$ prediction; Google dynamic phase decomposition; capacity-matched $K\in\{2,4,8\}$ Baum–Welch EM HMM vs. renewal forecasting (Fig. S13b,d, SI F.6) | `python experiments/19_conditional_hardware_prediction.py --help` |
| [`experiments/20_noisy_and_correlated_theory.py`](experiments/20_noisy_and_correlated_theory.py) | Exact MacWilliams FWHT verification of noisy-syndrome extraction ($q=cp$, exact $10/71$ plateau, three-level $\kappa=q^{K\mu_{\min}}/p$ hierarchy, fixed-$q$ global collapse; Theorem S2 & Corollary S3), destructive terminal readout (Theorem S3), spatially correlated & combined noise (Theorem S4, $[[5,1,5]]$ large-$c_2$ sweep), and the $d_{\mathrm{eff}}$ linear-pair trichotomy including the order-$\Theta(p)$ counterexample (Proposition S1(i)–(iii); Fig. 2d, Fig. S3) | `python experiments/20_noisy_and_correlated_theory.py --quick` |
| [`experiments/21_circuit_level_robustness.py`](experiments/21_circuit_level_robustness.py) | Exact Stim circuit-level robustness ($p_{\mathrm{base}}=cp$, mutually exclusive `DEPOLARIZE1/2`, reset, measurement & terminal readout channels) across `[[3,1,3]]` & `[[9,1,3]]` ($K=2,3,4$, $p\in[10^{-2},10^{-5}]$), component ablations & 50-digit `Decimal` precision audit (SI A.7 & D.2, Fig. 2f, Fig. S4a–b) | `python experiments/21_circuit_level_robustness.py --quick` |
| [`experiments/22_spatial_mechanism_transition.py`](experiments/22_spatial_mechanism_transition.py) | Dense linear pair-fault sweep ($p_{\mathrm{pair}}=\lambda p$) separating global risk, original $O(p^2)$ witness, newly emerging $\Theta(p)$ records & finite-range scaling exponents on `[[3,1,3]]` & `[[9,1,3]]` vs. $d_{\mathrm{eff}}=3$ control (SI A.6, Fig. 2e, Fig. S4c–d) | `python experiments/22_spatial_mechanism_transition.py` |
| [`experiments/23_hardware_readout_degradation.py`](experiments/23_hardware_readout_degradation.py) | Controlled intermediate readout degradation ($q_{\mathrm{add}}\in[0\%,10\%]$, terminal measurements & observables unchanged, decoders refitted at each level) across 21 IBM, Rigetti & Google conditions revealing reset-geometry double dissociation (SI F.3, Fig. 6c, Fig. S11a–b) | `python experiments/23_hardware_readout_degradation.py --help` |
| [`experiments/24_hardware_geometry_selection.py`](experiments/24_hardware_geometry_selection.py) | Validation-based decision-flip & correlation indicators across 30 hardware conditions & budget-matched temporal edge selection (`10%–100%`, strict 40/20/40 split, unlabeled leave-one-out vs. probability & random controls; SI F.4 & F.6, Fig. 6e–f, Fig. S11c–d, Fig. S13e, Table S14) | `python experiments/24_hardware_geometry_selection.py --help` |
| [Five-round IBM transfer](experiments/ibm_transfer.md) | Fixed 20% edge budget on 53 jobs. The revised Figure 6f reports both equal-configuration and pooled errors. | `python experiments/summarize_ibm_transfer.py --out-dir reproduced/ibm_transfer` |
| [Experiment 25](experiments/25_distance_readout.py) | Exact oracle, Markov, likelihood selection and equal-prior mixture on noisy repetition and rotated surface memories (SI B.5, Table S2) | `python experiments/25_distance_readout.py --out reproduced.json` |
| [Leading coefficients](experiments/check_leading_terms.py) | Check the low-rate penalty at odd distances 3 through 15 (SI B.1, B.5) | `python experiments/check_leading_terms.py` |
| [Distance checks](experiments/check_truncation.py) | Exact ideal finite-distance population risks (Fig. 3a–b, SI B.5) | `python experiments/check_truncation.py > reproduced.csv` |

### Figure & Table Generation Pipeline

**Two differences from the printed tables** are documented in the [paper index](manuscript/INDEX.md#table-s8-fixed-full-cost). In Table S8 the archived fixed-full median for d=11 shared lag two is 640 rounds, equal to the decision-oriented median. The paper gives 960. In Table S14 the 10% mean gain difference is 0.090 pp at full input precision and 0.091 pp in print. The source extracts preserve the printed values.

**Revised Theorem 3 artwork.** Run `python scripts/plot_theorem3.py` to rebuild Figure 3 and Supplementary Figures S5, S7 and S16 directly from the tracked results. The [revised plotting instructions](REPRODUCIBILITY.md#revised-theorem-3-figures) describe the two figure numberings and the LaTeX filenames.

These commands independently replot the 19 figures from exact calculations and the tracked JSON and CSV results, then export the 15 supplementary analysis tables. For the original artwork and page numbers, use the [figure guide](figures/README.md). The [paper index](manuscript/INDEX.md) identifies differences in row selection, rounding and layout. The supplied PDFs and extracted LaTeX tables preserve the manuscript presentation.

```bash
python scripts/check_paper.py
python scripts/make_main_figures.py --out-dir figures_reproduced
python scripts/make_supplementary_figures.py --out-dir figures_reproduced
python scripts/make_supplementary_tables.py --out-dir tables_reproduced --latex
```

Raw superconducting hardware datasets are hosted publicly on Zenodo: Google Quantum AI ([2024 Willow & $d=29$ repetition code](https://doi.org/10.5281/zenodo.13273331), [2025 dynamic surface codes](https://doi.org/10.5281/zenodo.14238907), [2026 RL-control Willow](https://doi.org/10.5281/zenodo.18896801), [2026 paired stability & memory](https://doi.org/10.5281/zenodo.24142014)), IBM Quantum Heron repetition codes ([`10.5281/zenodo.20768087`](https://doi.org/10.5281/zenodo.20768087)), and Rigetti Ankaa-2 stability experiments ([`10.5281/zenodo.15364358`](https://doi.org/10.5281/zenodo.15364358)).

---

## Repository Layout

```text
renewal-qec/
├── src/renewal_qec/        # Installable Python library & CLI (including adaptive calibration & circuit_exact)
├── configs/                # Experiment YAML configurations (adaptive_calibration.yaml)
├── experiments/            # Reproducible paper experiment scripts (01–25 + exact verifiers)
├── scripts/                # JSON/CSV figure and table generators (Fig. 1–6, S1–S13, Table S1–S15)
├── lean/                   # Machine-checked Lean 4.30.0 formalization (3785 audited declarations, 0 sorry)
├── tests/                  # API, adaptive, noisy/correlated, circuit-exact, archived-result & live regeneration tests
├── results/                # Population risks, simulation summaries and exact checks
├── figures/                # All 6 main & 13 supplementary finalized vector PDFs (+ Figure 1 PNG)
├── manuscript/             # Compiled manuscript, paper index and exact table extracts
├── REPRODUCIBILITY.md      # Complete figure/table/theorem provenance map
└── requirements-lock.txt   # Exact pinned environment versions
```

---

## Supplement G in Lean

The [proof guide](lean/SUPPLEMENT_G.md) covers the finite-list classification, the certified narrow interval where every fixed finite list recovers exponentially while the interval has constant-order excess, stability bounds G1–G2, independent calibration budgets, G3 and the two-record exponent threshold and sharp constant-order excess on the full benchmark interval. For a widening strip of unknown recurrence, Lean proves uniform recovery over finite lists using a nearest-mean decoder on the physical patch. For the localized square under P1, the Lean proofs now give uniform convergence of the normalized log moment, the weighted overlap limit P3, the oracle and Z exponents, and the exact rate of one plus relative minimax excess. Negative gamma implies exponential decay. Positive gamma gives the exact growth rate of excess itself. Lean proves P11 and [all six signs, the three crossings and the resulting risk bounds](lean/RenewalQEC/GTiltResult.lean) using integer certificates. The square examples use the perturbative background only. The proof is independent of the floating-point scripts. See the guide for the exact hypotheses and coverage of each equation.

## Citation & License

Released under the [MIT License](LICENSE). Machine-readable citation metadata is in [`CITATION.cff`](CITATION.cff).

```bibtex
@misc{pelissier2026renewalqec,
  title   = {Temporal fault memory and the limits of local noise calibration in quantum error correction},
  author  = {P{\'e}lissier, Aur{\'e}lien},
  year    = {2026},
  publisher = {Zenodo},
  note    = {Preprint},
  doi     = {10.5281/zenodo.25506464},
  url     = {https://doi.org/10.5281/zenodo.25506464}
}

@dataset{pelissier2026renewalqec_data,
  title     = {Data, Code, Lean 4 Formalization, and Reproducible Results for: Temporal fault memory and the limits of local noise calibration in quantum error correction},
  author    = {P{\'e}lissier, Aur{\'e}lien},
  year      = {2026},
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.25070104},
  url       = {https://doi.org/10.5281/zenodo.25070104}
}
```
