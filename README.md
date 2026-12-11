# Renewal Quantum Error Correction

[![PyPI](https://img.shields.io/pypi/v/renewal-qec.svg)](https://pypi.org/project/renewal-qec/)
[![Zenodo DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25070104.svg)](https://doi.org/10.5281/zenodo.25070104)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](https://github.com/AI-MathPhys/renewal-qec/blob/main/LICENSE)
[![Python 3.10+](https://img.shields.io/badge/python-3.10%2B-blue.svg)](https://github.com/AI-MathPhys/renewal-qec/blob/main/pyproject.toml)
[![Manuscript](https://img.shields.io/badge/Manuscript-PDF-1B365D.svg)](https://github.com/AI-MathPhys/renewal-qec/blob/main/manuscript/renewal_qec_manuscript.pdf)

Quantum error correction relies on calibrated statistical noise models to infer logical errors from repeated stabilizer measurements. Real quantum processors experience temporally correlated noise—such as leakage bursts, two-level-system defects, and delayed fault recurrences—yet standard decoding pipelines calibrate local detector error models from short-range syndrome correlations. This raises a fundamental question: *do locally calibrated noise statistics even contain enough information to determine the optimal logical recovery?*

**Renewal Quantum Error Correction (`renewal-qec`)** is a lightweight Python library and reproducible research suite showing that finite-horizon noise calibration is fundamentally insufficient for optimal quantum decoding. Using stationary renewal processes as an analytically tractable framework, it proves that fault laws with identical local statistics over arbitrarily long finite calibration horizons can require opposite logical corrections—even at arbitrarily low physical fault rates and across arbitrary-rate CSS and quantum LDPC codes—while providing syndrome-only temporal calibration, exact Bayesian logical-coset decoding, history-aware surface-code decoders, finite-size scaling tools, and experimental hardware diagnostics.

<p align="center">
  <img src="https://raw.githubusercontent.com/AI-MathPhys/renewal-qec/main/figures/fig1_witness.png" width="94%" alt="Figure 1: Identical local noise statistics can conceal opposite optimal logical recoveries"/>
</p>

*Figure 1 — Two stationary renewal fault laws on a three-qubit repetition code (**a**) share the exact same fault rate and adjacent-round joint distribution while differing in lag-two recurrence (**b**). Because identical syndrome records can arise from competing parity histories (**c**), the Bayes-optimal logical recovery reverses between the two laws (**d**). All 5 main figures (`fig1`–`fig5`) and 9 supplementary figures (`figS1`–`figS9`) are available as vector PDFs in [`figures/`](https://github.com/AI-MathPhys/renewal-qec/tree/main/figures).*

> **Accompanying Paper & Archival Data**  
> **Temporal fault memory and the limits of local noise calibration in quantum error correction** — Aurélien Pélissier  
> [Manuscript PDF](https://github.com/AI-MathPhys/renewal-qec/blob/main/manuscript/renewal_qec_manuscript.pdf) · [Zenodo Data Archive (`10.5281/zenodo.25070104`)](https://doi.org/10.5281/zenodo.25070104) · [PyPI Package](https://pypi.org/project/renewal-qec/)

---

## What `renewal-qec` Provides

- **Finite-Horizon Non-Identifiability (`exact.py`, `css.py`):** Exact rational proofs of logical decision reversal and minimax excess risk ($\frac{10}{21K - 7}$ for calibration horizon $K$), plus automated GF(2) and Sum-Over-Subsets verification of the arbitrary-rate CSS and quantum LDPC theorem across single- and multi-logical codes (repetition, Steane, Shor, rotated surface, toric, quantum Hamming/BCH, hypergraph-product, and generalized-bicycle families).
- **Temporal Models & Syndrome Calibration (`models.py`, `calibration.py`):** Stationary renewal and hidden-Markov fault models, exact stationary Markov-$k$ surrogates that preserve $(k+1)$-round joint distributions while removing longer conditional memory, and syndrome-only maximum-likelihood / overlap calibration under unknown readout noise.
- **Exact & Scalable Surface-Code Decoding (`exact_bayes.py`, `fast_exchange.py`):** Zero-variance exact Bayesian logical-coset decoding on small rotated surface codes via MacWilliams Walsh-Hadamard duality, alongside a vectorized two-pass density-ratio belief-propagation + PyMatching engine for controlled distance-scaling studies.
- **Threshold Scaling & Hardware Diagnostics (`scaling.py`, `hardware.py`, `stats.py`):** Binomial-MLE finite-size scaling (FSS) collapse, error-suppression factor ($\Lambda$) estimation, stratified block-bootstrap inference, elapsed-age detector forecasting, Spitz lag inversion, and causal cross-shot drift tracking for superconducting hardware datasets.

---

## Installation

Requires **Python 3.10+**. The core library depends only on `numpy`, `scipy`, and `pyyaml`:

```bash
pip install renewal-qec
```

For circuit-level surface-code simulations, exact MacWilliams FWHT decoding, and plotting (`stim`, `pymatching`, `ldpc`, `beliefmatching`, `matplotlib`):

```bash
pip install "renewal-qec[all]"
```

For local development or reproducing the paper experiments:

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

# 1. Verify exact three-round logical decision reversal (Theorem 1)
report = rq.verify_all_exact_claims()
w = report["three_round_witness"]
print("Law A P(X_L | 00,00,00) =", w["posterior_X123_A"])  # 29/45 (64.44%)
print("Law B P(I   | 00,00,00) =", w["posterior_I_B"])     # 1024/1755 (58.35%)

# 2. Check arbitrary-rate CSS & quantum LDPC non-identifiability (Theorem 3)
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
renewal-qec verify-theory --p 1e-3 --max-k 6     # Exact rational & horizon-K verification
renewal-qec check-css --code toric --param 3     # Verify Theorem 3 on canonical CSS/qLDPC codes
```

---

## Reproducing the Paper

Compact JSON summaries for every experiment are tracked in `results/`, so `pytest -v` passes immediately after cloning. To re-aggregate or inspect the full per-batch simulation and hardware archives (`data/`), download the archival dataset from [Zenodo (`10.5281/zenodo.25070104`)](https://doi.org/10.5281/zenodo.25070104):

```bash
renewal-qec fetch-zenodo --record-id 25070105 --dest .
```

| Script | Scope | Fast Check |
| :--- | :--- | :--- |
| [`experiments/01_exact_theory_and_witness.py`](experiments/01_exact_theory_and_witness.py) | Exact rational proofs & three-round witness (Fig. 1) | `python experiments/01_exact_theory_and_witness.py` |
| [`experiments/02_general_theory_and_mle.py`](experiments/02_general_theory_and_mle.py) | Arbitrary-horizon minimax risk & noisy MLE calibration (Fig. 2) | `python experiments/02_general_theory_and_mle.py --quick` |
| [`experiments/03_css_and_qldpc_verification.py`](experiments/03_css_and_qldpc_verification.py) | Arbitrary-rate CSS & qLDPC verification across 199 sectors (Fig. 2) | `python experiments/03_css_and_qldpc_verification.py --quick` |
| [`experiments/04_exact_bayes_d3_surface.py`](experiments/04_exact_bayes_d3_surface.py) | Exact MacWilliams FWHT Bayesian decoding on `[[9,1,3]]` (Fig. 3) | `python experiments/04_exact_bayes_d3_surface.py --quick` |
| [`experiments/05_memory_hierarchy.py`](experiments/05_memory_hierarchy.py) | Controlled Markov-order hierarchy across 40,960 circuits (Fig. 3) | `python experiments/05_memory_hierarchy.py --summarize-only` |
| [`experiments/06_scaling_and_fss_thresholds.py`](experiments/06_scaling_and_fss_thresholds.py) | Surface-code scaling ($d=3\text{–}15$), FSS crossovers & regime map (Fig. 4) | `python experiments/06_scaling_and_fss_thresholds.py --summarize-only --quick` |
| [`experiments/07_matched_replay_and_mismatch.py`](experiments/07_matched_replay_and_mismatch.py) | Matched four-arm renewal vs. HMM replays (Supplementary) | `python experiments/07_matched_replay_and_mismatch.py --summarize-only` |
| [`experiments/08_hardware_transfer_and_bursts.py`](experiments/08_hardware_transfer_and_bursts.py) | Willow hardware evaluations, $2\times 2$ factorial & burst sweep (Fig. 5) | `python experiments/08_hardware_transfer_and_bursts.py --summarize-only --quick` |
| [`experiments/09_hardware_raw_willow.py`](experiments/09_hardware_raw_willow.py) | From-scratch raw Willow `.b8` decoding (Spitz, causal TLS, BeliefMatching & forecasting) | `python experiments/09_hardware_raw_willow.py --help` |

Raw superconducting hardware `.b8`/`.01` binaries are hosted directly by Google Quantum AI on Zenodo ([2024 Willow & $d=29$ repetition code](https://doi.org/10.5281/zenodo.13273331); [2026 RL-control Willow](https://doi.org/10.5281/zenodo.18896801)).

---

## Repository Layout

```text
renewal-qec/
├── src/renewal_qec/   # Installable Python library & CLI
├── experiments/       # Reproducible paper experiment scripts (01–09)
├── tests/             # Library API and paper-invariant test suite
├── results/           # Compact structured JSON summaries (<1 MB)
├── figures/           # All 5 main & 9 supplementary vector PDFs (+ Figure 1 PNG)
└── manuscript/        # Compiled manuscript PDF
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
