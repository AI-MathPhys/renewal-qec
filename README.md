# Renewal Quantum Error Correction

[![PyPI](https://img.shields.io/pypi/v/renewal-qec.svg)](https://pypi.org/project/renewal-qec/)
[![Zenodo DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25070104.svg)](https://doi.org/10.5281/zenodo.25070104)
[![Lean 4](https://img.shields.io/badge/Lean_4-Formalized-blueviolet.svg)](https://github.com/AI-MathPhys/renewal-qec/tree/main/lean)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](https://github.com/AI-MathPhys/renewal-qec/blob/main/LICENSE)
[![Python 3.10+](https://img.shields.io/badge/python-3.10%2B-blue.svg)](https://github.com/AI-MathPhys/renewal-qec/blob/main/pyproject.toml)
[![Manuscript](https://img.shields.io/badge/Manuscript-PDF-1B365D.svg)](https://github.com/AI-MathPhys/renewal-qec/blob/main/manuscript/renewal_qec_manuscript.pdf)

**Renewal Quantum Error Correction (`renewal-qec`)** is a Python library and reproducible research suite investigating the temporal information required for optimal logical recovery in quantum error correction.

Using stationary renewal processes, the accompanying study establishes that finite-horizon calibration can be insufficient for optimal logical recovery: independent stochastic Pauli fault laws with identical finite-window statistics can require different optimal logical corrections on longer syndrome records. Under ideal syndrome extraction, this informational obstruction extends across a broad class of admissible arbitrary-rate CSS codes, including qLDPC codes, with a nonvanishing relative minimax excess risk at arbitrarily low physical fault rates for each fixed admissible code.

The library provides exact rational verification of analytical results, machine-checked Lean 4 proofs, syndrome-based temporal calibration, exact Bayesian logical-coset decoding, history-aware surface-code simulations, finite-size scaling analyses, and experimental superconducting-memory diagnostics. Its central objective is to identify which aspects of noise dynamics must be preserved for logical recovery, rather than to establish the universal superiority of a particular decoder or noise representation.

<p align="center">
  <img src="https://raw.githubusercontent.com/AI-MathPhys/renewal-qec/main/figures/fig1_witness.png" width="94%" alt="Figure 1: Identical local noise statistics can conceal opposite optimal logical recoveries"/>
</p>

*Figure 1 — Two stationary renewal fault laws on a three-qubit repetition code (**a**) share the exact same fault rate and adjacent-round joint distribution while differing in lag-two recurrence (**b**). Because identical syndrome records can arise from competing parity histories (**c**), the Bayes-optimal logical recovery reverses between the two laws (**d**). All 5 main figures (`fig1`–`fig5`) and 12 supplementary figures (`figS1`–`figS12`) are available as vector PDFs in [`figures/`](https://github.com/AI-MathPhys/renewal-qec/tree/main/figures) and can be regenerated directly from `results/*.json` via [`scripts/`](https://github.com/AI-MathPhys/renewal-qec/tree/main/scripts).*

> **Accompanying Paper, Formalization & Archival Data**  
> **Temporal fault memory and the limits of local noise calibration in quantum error correction** — Aurélien Pélissier  
> [Manuscript PDF](https://github.com/AI-MathPhys/renewal-qec/blob/main/manuscript/renewal_qec_manuscript.pdf) · [Reproducibility Map](https://github.com/AI-MathPhys/renewal-qec/blob/main/REPRODUCIBILITY.md) · [Lean 4 Proofs (`lean/`)](https://github.com/AI-MathPhys/renewal-qec/tree/main/lean) · [Zenodo Data Archive (`10.5281/zenodo.25070104`)](https://doi.org/10.5281/zenodo.25070104) · [PyPI Package](https://pypi.org/project/renewal-qec/)

---

## What `renewal-qec` Provides

- **Finite-Horizon Non-Identifiability (`exact.py`, `css.py`, `lean/`):** Exact rational verification of analytical results — arbitrary-horizon minimax relative excess risk $\frac{10}{21K - 7}$ (**Theorem 1**), the three-round witness and minimax floor $3809/469476$ (**Corollary S1**), noiseless and noisy-readout identification (**Propositions S1–S2**), two-round switching and finite-sample certified intervals (**Theorems S1–S2**), and automated GF(2) + Sum-Over-Subsets verification of the arbitrary-rate CSS extension (**Theorem 2** and **Corollary S2**) across 199 single- and multi-logical CSS/qLDPC code sectors. All analytical theorems are independently machine-checked in Lean 4 under [`lean/`](lean/) with zero `sorry`s.
- **Temporal Models & Syndrome Calibration (`models.py`, `calibration.py`):** Stationary renewal and hidden-Markov fault models, exact stationary Markov-$k$ surrogates that preserve $(k+1)$-round joint distributions while removing longer conditional memory, and 64-bin full-likelihood / overlap calibration under unknown readout noise.
- **Exact & History-Aware Surface-Code Decoding (`exact_bayes.py`, `fast_exchange.py`):** Zero-variance exact Bayesian logical-coset decoding on small rotated surface codes via MacWilliams Walsh-Hadamard duality, alongside a vectorized two-pass density-ratio belief-propagation + PyMatching engine for controlled distance-scaling studies.
- **Threshold Scaling & Hardware Diagnostics (`scaling.py`, `hardware.py`, `stats.py`):** Binomial-MLE finite-size scaling (FSS) collapse with paired joint-shot bootstrap ratios, error-suppression factor ($\Lambda$) estimation, stratified block-bootstrap inference, elapsed-age detector forecasting, Spitz lag inversion, and sequential rate tracking using preceding records in file order (noting that physical acquisition chronology is not independently established in the public superconducting hardware archives).
- **Decision-Oriented Adaptive Calibration & Anytime Certification (`decision_risk.py`, `sequential_certification.py`, `adaptive_calibration.py`):** Expected logical-regret acquisition ($\Delta\mathcal G(\pi)/c(a)$) for exact coset and scalable cross-decoding risk matrices, anytime-valid mixture likelihood-ratio e-process stopping certificates (**Theorem S3**), explicit abstention under insufficient horizons or model misspecification, and cross-vendor hardware predictive-indicator benchmarks across IBM Heron, Rigetti Ankaa-2, and Google Willow.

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
renewal-qec verify-theory --p 1e-3 --max-k 6     # Theorem 1, Corollary S1, Props. S1-S2, Thms. S1-S2
renewal-qec check-css --code toric --param 3     # Theorem 2 & Corollary S2 on canonical CSS/qLDPC codes
```

---

## Reproducing the Paper

See [`REPRODUCIBILITY.md`](REPRODUCIBILITY.md) for a complete mapping of every manuscript theorem, main figure (`Fig. 1`–`Fig. 5`), supplementary figure (`Fig. S1`–`Fig. S12`), and supplementary table (`Table S1`–`Table S30`) to its script, result archive, and reproduction command.

Compact JSON summaries for every experiment are tracked in `results/`, so `pytest -v` and the figure/table generators run immediately after cloning. To re-aggregate the full per-batch simulation and processed hardware archives (`data/`), safely download and verify the archival dataset from [Zenodo (`10.5281/zenodo.25070104`)](https://doi.org/10.5281/zenodo.25070104) into a dedicated archival directory (which checks checksums and never overwrites tracked manuscript, figure, or result files):

```bash
renewal-qec fetch-zenodo --record-id 25070105 --dest data/zenodo --import-data-dir data
```

### Experiment Scripts

| Script | Scope | Fast Check |
| :--- | :--- | :--- |
| [`experiments/01_exact_theory_and_witness.py`](experiments/01_exact_theory_and_witness.py) | Exact rational verification of Corollary S1, Propositions S1–S2 & Theorems S1–S2 (Fig. 1) | `python experiments/01_exact_theory_and_witness.py` |
| [`experiments/02_general_theory_and_mle.py`](experiments/02_general_theory_and_mle.py) | Arbitrary-horizon minimax risk (Theorem 1), CRLB & 600-trial constrained/unconstrained MLE with Wald coverage (Fig. 2, Tables S3–S4) | `python experiments/02_general_theory_and_mle.py --quick` |
| [`experiments/03_css_and_qldpc_verification.py`](experiments/03_css_and_qldpc_verification.py) | Arbitrary-rate CSS & qLDPC verification across all 199 sectors: 7 standard + 120 random single-logical, 12 canonical + 60 random multi-logical (Theorem 2, Corollary S2, Fig. 2, Fig. S2) | `python experiments/03_css_and_qldpc_verification.py --quick` |
| [`experiments/04_exact_bayes_d3_surface.py`](experiments/04_exact_bayes_d3_surface.py) | Exact MacWilliams FWHT Bayesian decoding on `[[9,1,3]]` & burst detector mapping (Fig. 3, Table S5, Fig. S8) | `python experiments/04_exact_bayes_d3_surface.py --quick` |
| [`experiments/05_memory_hierarchy.py`](experiments/05_memory_hierarchy.py) | Controlled Markov-order hierarchy across 40,960 circuits (Fig. 3, Table S6) | `python experiments/05_memory_hierarchy.py --summarize-only` |
| [`experiments/06_scaling_and_fss_thresholds.py`](experiments/06_scaling_and_fss_thresholds.py) | Surface-code scaling ($d=3\text{–}15$), paired-bootstrap FSS crossovers across all Table S7 models & 36-cell regime map (Fig. 4, Figs. S4–S5) | `python experiments/06_scaling_and_fss_thresholds.py --summarize-only --quick` |
| [`experiments/07_matched_replay_and_mismatch.py`](experiments/07_matched_replay_and_mismatch.py) | Matched four-arm renewal vs. HMM replays (48,640 circuits with Bonferroni-3 CIs) & 276,480-circuit archived audit (Figs. S6–S7, Tables S8–S11) | `python experiments/07_matched_replay_and_mismatch.py --summarize-only` |
| [`experiments/08_hardware_transfer_and_bursts.py`](experiments/08_hardware_transfer_and_bursts.py) | Willow hardware subgroups, bootstrap block-length sensitivity ($b=500,1000$), $2\times 2$ factorial & burst sweep (Fig. 5, Figs. S8–S9, Tables S16–S18) | `python experiments/08_hardware_transfer_and_bursts.py --summarize-only --quick` |
| [`experiments/09_hardware_raw_willow.py`](experiments/09_hardware_raw_willow.py) | From-scratch raw Willow `.b8` decoding (Spitz, sequential file-order rate tracking, BeliefMatching & detector forecasting) | `python experiments/09_hardware_raw_willow.py --help` |
| [`experiments/10_adaptive_repetition.py`](experiments/10_adaptive_repetition.py) | Decision-oriented adaptive calibration on exact 3-qubit repetition codes: witness Laws A/B, multi-lag $T=6$, & unknown-readout nuisance (Section F.4, Fig. S10a,b, Table S25) | `python experiments/10_adaptive_repetition.py --quick` |
| [`experiments/11_adaptive_surface_code.py`](experiments/11_adaptive_surface_code.py) | Adaptive calibration on rotated surface codes: Stage A exact $d=3$ FWHT & Stage B scalable $d=5$–$11$ `FastExchange` (Section F.5, Fig. S10c, Table S26) | `python experiments/11_adaptive_surface_code.py --distances 3 --quick` |
| [`experiments/12_adaptive_hardware.py`](experiments/12_adaptive_hardware.py) | Retrospective sequential adaptive calibration on 2024 & 2026 Google Willow memories and 72Q $d=29$ repetition code (Section F.6, Fig. S10d, Table S27) | `python experiments/12_adaptive_hardware.py --help` |
| [`experiments/13_adaptive_robustness.py`](experiments/13_adaptive_robustness.py) | Nine adaptive-calibration stress tests: non-renewal misspecification, off-grid laws, unknown readout, adversarial priors, $c_0$/$N_a$/$\varepsilon$ sweeps, 9,000-run optional-stopping coverage & horizon-capped abstention (Section F.7, Fig. S11, Table S28) | `python experiments/13_adaptive_robustness.py --quick` |
| [`experiments/14_cross_hardware_benchmark.py`](experiments/14_cross_hardware_benchmark.py) | Standardized 46-condition cross-hardware benchmark (2.51M held-out shots across IBM Heron, Rigetti Ankaa-2 reset intervention, & Google Willow static/dynamic/stability; Section G.1–G.4, Fig. S13, Tables S30–S31) | `python experiments/14_cross_hardware_benchmark.py --help` |
| [`experiments/15_robust_adaptive_calibration.py`](experiments/15_robust_adaptive_calibration.py) | Misspecification-robust adaptive calibration (heterogeneous library, low-dim Bernstein adequacy guard, Proposition S3 disagreement safety guard, withheld OOF generators, conventional TV/KL/param-tol stopping baselines & 38-condition hardware safety suite; Section F.8, Fig. S12, Table S29) | `python experiments/15_robust_adaptive_calibration.py --quick` |
| [`experiments/16_risk_matrix_and_info_lower_bound.py`](experiments/16_risk_matrix_and_info_lower_bound.py) | Theorem S4 uncertainty-aware marginal vs. paired cross-decoding risk certification ($d=5,7$ across $N=2\text{k},8\text{k},32\text{k}$ + $d=11$ sample-complexity audit) & Theorem S5 sequential KL calibration cost lower bounds (Section F.9, Fig. S12, Table S29) | `python experiments/16_risk_matrix_and_info_lower_bound.py --quick` |
| [`experiments/17_nested_cross_hardware.py`](experiments/17_nested_cross_hardware.py) | Chronological 40/20/40 nested cross-hardware evaluation, IBM snapshot-level cluster bootstrap, & 9 strictly untouched confirmatory IBM configurations (54 snapshots, 967k test shots; Section G.5, Fig. S14a, Table S32) | `python experiments/17_nested_cross_hardware.py --help` |
| [`experiments/18_rigetti_reset_intervention.py`](experiments/18_rigetti_reset_intervention.py) | Rigetti Ankaa-2 unpaired-between-arms difference-in-differences reset interaction $\Delta_{\mathrm{reset}}(r)$, circuit-native `M(p)` lag-2 readout decomposition, IQ stratification, & true per-shot soft-IQ MWPM control (Section G.6, Fig. S14b) | `python experiments/18_rigetti_reset_intervention.py --help` |
| [`experiments/19_conditional_hardware_prediction.py`](experiments/19_conditional_hardware_prediction.py) | Within-vendor, LOPO (8 devices), LOCFO (5 families), & incremental $\Delta R^2$ prediction; Google dynamic phase decomposition; capacity-matched $K\in\{2,4,8\}$ Baum–Welch EM HMM vs. renewal forecasting (Section G.7, Fig. S14c,d, Table S33) | `python experiments/19_conditional_hardware_prediction.py --help` |

### Figure & Table Generation Pipeline

All quantitative figures and supplementary tables can be regenerated directly from `results/*.json`:

```bash
python scripts/make_main_figures.py --out-dir figures_reproduced
python scripts/make_supplementary_figures.py --out-dir figures_reproduced
python scripts/make_fig6_adaptive_calibration.py --out-dir figures_reproduced
python scripts/make_supplementary_consolidation_figures.py --out-dir figures_reproduced
python scripts/make_supplementary_tables.py --out-dir tables_reproduced --latex
```

Raw superconducting hardware datasets are hosted publicly on Zenodo: Google Quantum AI ([2024 Willow & $d=29$ repetition code](https://doi.org/10.5281/zenodo.13273331), [2025 dynamic surface codes](https://doi.org/10.5281/zenodo.14238907), [2026 RL-control Willow](https://doi.org/10.5281/zenodo.18896801), [2026 paired stability & memory](https://doi.org/10.5281/zenodo.24142014)), IBM Quantum Heron repetition codes ([`10.5281/zenodo.20768087`](https://doi.org/10.5281/zenodo.20768087)), and Rigetti Ankaa-2 stability experiments ([`10.5281/zenodo.15364358`](https://doi.org/10.5281/zenodo.15364358)).

---

## Repository Layout

```text
renewal-qec/
├── src/renewal_qec/        # Installable Python library & CLI (including adaptive calibration)
├── configs/                # Experiment YAML configurations (adaptive_calibration.yaml)
├── experiments/            # Reproducible paper experiment scripts (01–19)
├── scripts/                # Direct JSON-to-figure and JSON-to-table generators
├── lean/                   # Machine-checked Lean 4 formalization of analytical theorems
├── tests/                  # API, adaptive invariants, archived-result & live regeneration tests
├── results/                # Compact structured JSON summaries
├── figures/                # All 5 main & 14 supplementary vector PDFs (+ Figure 1 PNG)
├── manuscript/             # Compiled manuscript PDF
├── REPRODUCIBILITY.md      # Complete figure/table/theorem provenance map
└── requirements-lock.txt   # Exact pinned environment versions
```

---

## Citation & License

Released under the [MIT License](LICENSE). Machine-readable citation metadata is in [`CITATION.cff`](CITATION.cff).

```bibtex
@article{pelissier2026renewalqec,
  title   = {Temporal fault memory and the limits of local noise calibration in quantum error correction},
  author  = {P{\'e}lissier, Aur{\'e}lien},
  year    = {2026},
  url     = {https://github.com/AI-MathPhys/renewal-qec}
}

@dataset{pelissier2026renewalqec_data,
  title     = {Data and Reproducible Results for: Temporal fault memory and the limits of local noise calibration in quantum error correction},
  author    = {P{\'e}lissier, Aur{\'e}lien},
  year      = {2026},
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.25070104},
  url       = {https://doi.org/10.5281/zenodo.25070104}
}
```
