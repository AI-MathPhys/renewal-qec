# `renewal-qec`

**Temporal fault memory and the limits of local noise calibration in quantum error correction**

[![PyPI version](https://img.shields.io/pypi/v/renewal-qec.svg)](https://pypi.org/project/renewal-qec/)
[![Zenodo DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25070105.svg)](https://doi.org/10.5281/zenodo.25070105)
[![Python 3.10+](https://img.shields.io/badge/python-3.10%2B-blue.svg)](https://www.python.org/downloads/)
[![License: MIT](https://img.shields.io/badge/license-MIT-green.svg)](https://github.com/AI-MathPhys/renewal-qec/blob/main/LICENSE)
[![Manuscript](https://img.shields.io/badge/manuscript-PDF-1B365D.svg)](https://github.com/AI-MathPhys/renewal-qec/blob/main/manuscript/renewal_qec_manuscript.pdf)

`renewal-qec` is a Python library and reproducible research suite accompanying the paper *"Temporal fault memory and the limits of local noise calibration in quantum error correction"* (Aurélien Pélissier, 2026). It provides exact algebraic tools for finite-horizon calibration non-identifiability across arbitrary-rate CSS and quantum LDPC codes, syndrome-only renewal and hidden-Markov calibration, exact MacWilliams Walsh-Hadamard Bayesian decoding on small rotated surface codes, matched two-pass density-ratio belief propagation + PyMatching decoding, finite-size scaling (FSS) threshold estimation, and superconducting hardware temporal-memory diagnostics.

<p align="center">
  <img src="https://raw.githubusercontent.com/AI-MathPhys/renewal-qec/main/figures/fig1_witness.png" alt="Exact three-round logical decision reversal under identical adjacent-round statistics" width="92%">
</p>

---

## Core Scientific Questions & Key Findings

Conventional quantum error-correction (QEC) pipelines calibrate short-range detector error models (DEMs) from pairwise syndrome correlations. This work establishes four foundational results:

| Domain | Key Result | Evidence & Script |
| :--- | :--- | :--- |
| **1. Finite-Horizon Non-Identifiability** | Stationary renewal fault laws with **identical** $K$-round joint fault distributions can require **opposite** Bayes-optimal logical recoveries at arbitrarily low physical fault rate $p \to 0^+$, incurring irreducible relative minimax excess risk $\frac{10}{21K - 7}$ (e.g., $28.57\%$ at $K=2$, $17.86\%$ at $K=3$, $12.99\%$ at $K=4$). | Exact rational proofs & arbitrary-$K$ verification ([`experiments/01`](experiments/01_exact_theory_and_witness.py), [`02`](experiments/02_general_theory_and_mle.py)) |
| **2. Arbitrary-Rate CSS & qLDPC Theorem** | For every admissible CSS code $[[n, k, d_X]]$ with odd $d_X \ge 3$, no weight-1 $X$-stabilizers, and **any** number of logical qubits $k \ge 1$, the constructed $(K+1)$-round syndrome collapses all $2^k$ logical classes to exactly **two** leading competitors with threshold $v_* = \frac{N_0}{N_0 + N_{\bar\ell}}$. | Audited with $0$ violations across **199 code sectors** (127 single-logical + 72 multi-logical / toric / Hamming / BCH / HGP / GB qLDPC; [`experiments/03`](experiments/03_css_and_qldpc_verification.py)) |
| **3. Exact Bayesian & Controlled Decoding** | Exact MacWilliams FWHT logical-coset decoding on the $[[9,1,3]]$ rotated surface code confirms intrinsic truncation regret up to **$3.55\times$** at $p=0.5\%$ ($3.07\times$ at $p=3\%$), independent of approximate inference. Across **40,960 paired circuits** ($d=3\text{–}11$), logical error drops sharply precisely when the decoder's Markov order reaches the physical recurrence lag. | Exact FWHT + 7/8-arm Markov-order hierarchy ([`experiments/04`](experiments/04_exact_bayes_d3_surface.py), [`05`](experiments/05_memory_hierarchy.py)) |
| **4. Effective Threshold Shifts** | Preserving the exact adjacent-round distribution while retaining lag-2 temporal memory shifts effective FSS decoding crossovers by **$2.04\times$** ($3.51\% \to 7.16\%$, coupled $X$) and **$1.97\times$** ($4.08\% \to 8.06\%$, independent $Z$), and cuts fixed-$d=7$ per-round error by **$4.57\times$** ($1.37\% \to 0.30\%$). | Dense sweeps ($d=3\text{–}15$), binomial-MLE FSS & 5-category phase map ([`experiments/06`](experiments/06_scaling_and_fss_thresholds.py)) |
| **5. Superconducting Hardware Taxonomy** | Across **1.57B+ held-out detector decisions** from Google Quantum AI Willow (2024 $d=29$ repetition code, 2024 $d=5/7$ surface codes, and 2026 RL surface codes), lag-1 explains $99.6\%$ of elapsed-age forecasting gain, static parity-canceling lag-2–3 edges hurt decoding ($-0.039$ pp across 300k shots), and causal cross-shot drift tracking improves SI1000-prior decoding ($+0.071$ pp across 200k shots), while a matched $2\times 2$ factorial isolates $+0.592$ pp from BP hyperedge inference vs. $+0.003$ pp from TLS tracking on RL-optimized priors. | Block-bootstrap ($B=10{,}000$), $2\times 2$ factorial & burst sweep ([`experiments/08`](experiments/08_hardware_transfer_and_bursts.py)) |

<p align="center">
  <img src="https://raw.githubusercontent.com/AI-MathPhys/renewal-qec/main/figures/fig4_scaling_phase_diagram.png" alt="Effective surface-code decoding threshold shifts and suppression regimes under temporal fault memory" width="92%">
</p>

---

## Installation

### Core library (pure Python + NumPy/SciPy)

Covers exact rational proofs, arbitrary-rate CSS/qLDPC Theorem 3 verification, stationary Markov-$k$ surrogates, 64-bin Fisher/MLE calibration, FSS threshold estimation, block-bootstrap statistics, and Zenodo packaging:

```bash
pip install renewal-qec
```

### Full installation (including Stim, PyMatching, BeliefMatching & Matplotlib)

Required for circuit-level surface-code simulations, exact MacWilliams FWHT surface-code decoding, and figure regeneration:

```bash
pip install "renewal-qec[all]"
```

### Development installation from source

```bash
git clone https://github.com/AI-MathPhys/renewal-qec.git
cd renewal-qec
python -m venv .venv
source .venv/bin/activate
pip install -e ".[all]"
pytest -v
```

---

## Python Library Quickstart

```python
import renewal_qec as rq

# 1. Exact rational proof of three-round logical decision reversal (Theorem 1)
report = rq.verify_all_exact_claims()
w = report["three_round_witness"]
print("Law A P(X_L | 00,00,00) =", w["posterior_X123_A"])   # 29/45 (64.44%)
print("Law B P(I   | 00,00,00) =", w["posterior_I_B"])      # 1024/1755 (58.35%)
print("Minimax regret floor    =", w["minimax_excess_risk"]) # 3809/469476 (0.8113 pp)

# 2. Arbitrary-horizon minimax relative regret (Theorem 2: limit 10/(21K - 7))
for K in (2, 3, 4):
    mm = rq.exact_horizon_k_minimax(K=K, p=1e-3)
    print(f"K={K}: exact={mm['minimax_rel_excess']:.4%}, limit={mm['closed_form_rel_limit']:.4%}")

# 3. Universal arbitrary-rate CSS & quantum LDPC check (Theorem 3)
toric = rq.toric_code(3)  # [[18, 2, 3]]
gb42  = rq.generalized_bicycle_code(21, [0, 2, 6], [0, 2, 3, 4], name="GB [[42,6,5]]")
for code, d in [(toric, 3), (gb42, 5)]:
    res = code.verify_non_identifiability(max_d_search=d)
    print(f"{code.name}: k={res['k']}, N0/N_L={res['N0']}/{res['N_lbar']}, v*={res['v_star']:.4f}")

# 4. Exact stationary Markov-k surrogates preserving (k+1)-round joint marginals
hazards = rq.lag_k_renewal_hazards(rate_target=0.03, lag=2, return_prob=0.75)
full_law = rq.EdgeHMM.from_renewal(hazards)
markov1  = rq.markov_surrogate(full_law, order=1)  # identical 2-round law, zero lag>=2 memory

# 5. Exact MacWilliams FWHT Bayesian logical-coset decoding on [[9,1,3]] (requires [circuit])
from renewal_qec.exact_bayes import exact_coset_weights_fwht, exact_truncation_regret, make_phenom_circuit
from renewal_qec.fast_exchange import stationary_coupled_block

circ = make_phenom_circuit(distance=3, rounds=4, q_meas=0.002, basis="z")
blocks = circ.horizontal_blocks(False)
p_full = {1: stationary_coupled_block(full_law, width=1, theta=0.0)}
p_m1   = {1: rq.markov_surrogate(p_full[1], order=1)}
w0_f, w1_f, _ = exact_coset_weights_fwht(circ, blocks, p_full)
w0_1, w1_1, _ = exact_coset_weights_fwht(circ, blocks, p_m1)
reg = exact_truncation_regret(w0_f, w1_f, w0_1, w1_1)
print(f"Exact [[9,1,3]] Bayes risk: Markov-1={100*reg['risk_prior']:.3f}% -> Full={100*reg['risk_full']:.3f}% ({reg['ratio']:.2f}x)")
```

Run the standalone quickstart demo directly:

```bash
python examples/quickstart.py
```

### Command-Line Interface

Installing `renewal-qec` exposes the `renewal-qec` CLI:

```bash
renewal-qec info                                    # Library version & installed backends
renewal-qec verify-theory --p 1e-3 --max-k 6        # Exact rational Theorems 1–2 & horizon-K check
renewal-qec check-css --code toric --param 3 --exact-interior
renewal-qec check-css --code gb --param 21          # GB [[42,6,5]] qLDPC Theorem 3 verification
renewal-qec build-zenodo --out-dir zenodo_release   # Build checksummed Zenodo data release
```

---

## Reproducing Every Paper Result

All pre-computed processed batches (`data/`), structured summaries (`results/`), vector figures (`figures/`), and the compiled manuscript (`manuscript/renewal_qec_manuscript.pdf`) are included in this repository (and packaged for archival preservation on Zenodo). Every experiment script imports `renewal_qec` directly and supports fast verification modes (`--quick` or `--summarize-only`):

| Script | Paper Content | Fast Verification | Full Reproduction |
| :--- | :--- | :--- | :--- |
| [`experiments/01_exact_theory_and_witness.py`](experiments/01_exact_theory_and_witness.py) | Theorems 1–2, Props 1–2, Cor 1, $8\times 8$ adjacent-round matrix, Fig. 1 | `python experiments/01_exact_theory_and_witness.py` (<1s) | Same (<1s) |
| [`experiments/02_general_theory_and_mle.py`](experiments/02_general_theory_and_mle.py) | Odd-$d$ weight-$w$ refractory boundaries, arbitrary-$K$ minimax, 64-bin Fisher/CRLB & MLE audit, Fig. 2 | `python experiments/02_general_theory_and_mle.py --quick` (~4s) | `python experiments/02_general_theory_and_mle.py` (~1m) |
| [`experiments/03_css_and_qldpc_verification.py`](experiments/03_css_and_qldpc_verification.py) | Theorem 3 across 199 single- and multi-logical CSS/qLDPC sectors + SOS DP interior checks, Fig. 2 & Table S3 | `python experiments/03_css_and_qldpc_verification.py --quick` (~5s) | `python experiments/03_css_and_qldpc_verification.py` (~2m) |
| [`experiments/04_exact_bayes_d3_surface.py`](experiments/04_exact_bayes_d3_surface.py) | Exact MacWilliams FWHT logical-coset decoding on `[[9,1,3]]`, detector-vs-fault $L_2$, renewal-cone MLE audit, Fig. 3a–b | `python experiments/04_exact_bayes_d3_surface.py --quick` (~5s) | `python experiments/04_exact_bayes_d3_surface.py` (~3m) |
| [`experiments/05_memory_hierarchy.py`](experiments/05_memory_hierarchy.py) | Controlled 7/8-arm Markov-order hierarchy (40,960 paired circuits, $d=3\text{–}11$), Fig. 3c–f | `python experiments/05_memory_hierarchy.py --summarize-only` (<1s) | `python experiments/05_memory_hierarchy.py` (uses cached batches; remove `data/memory_hierarchy/` to re-simulate) |
| [`experiments/06_scaling_and_fss_thresholds.py`](experiments/06_scaling_and_fss_thresholds.py) | Distance scaling ($d=3\text{–}15$), dense near-crossing sweeps, binomial-MLE FSS, 5-category phase map, Fig. 4 | `python experiments/06_scaling_and_fss_thresholds.py --summarize-only --quick` (~4s) | `python experiments/06_scaling_and_fss_thresholds.py --summarize-only` (~35s) |
| [`experiments/07_matched_replay_and_mismatch.py`](experiments/07_matched_replay_and_mismatch.py) | Matched 4-arm replay (5,120 circuits), 19-condition mismatch replay (48,640 circuits), 120-batch archived scaling (276,480 circuits) | `python experiments/07_matched_replay_and_mismatch.py --summarize-only` (~2s) | Same (~2s) |
| [`experiments/08_hardware_transfer_and_bursts.py`](experiments/08_hardware_transfer_and_bursts.py) | Willow 2024 & 2026 block-bootstrap ($B=10{,}000$), matched $2\times 2$ factorial, hardware-informed burst sweep, Fig. 5 | `python experiments/08_hardware_transfer_and_bursts.py --summarize-only --quick` (~2s) | `python experiments/08_hardware_transfer_and_bursts.py --summarize-only` (~10s) |
| [`experiments/09_generate_figures.py`](experiments/09_generate_figures.py) | Regenerate all main and supplementary vector PDF/PNG figures into `figures/` | `python experiments/09_generate_figures.py` (~15s) | Same (~15s) |
| [`experiments/10_build_zenodo_release.py`](experiments/10_build_zenodo_release.py) | Build & SHA-256 verify the Zenodo archival dataset release (`zenodo_release/`) | `python experiments/10_build_zenodo_release.py` (~2s) | Same (~2s) |

---

## Repository Structure

```text
renewal-qec/
├── src/renewal_qec/          # Installable PyPI package (v1.0.0)
│   ├── exact.py              # Exact rational proofs, 8x8 matrix, renewal cone, horizon-K minimax
│   ├── css.py                # GF(2) CSS/qLDPC constructors, Theorem 3 & exact SOS DP verifier
│   ├── models.py             # EdgeHMM, BlockHMM, lag-k renewal hazards, Markov-k surrogates
│   ├── calibration.py        # Parity-overlap calibration, 64-bin Fisher/CRLB & constrained MLE
│   ├── exact_bayes.py        # MacWilliams FWHT exact Bayesian logical-coset decoding
│   ├── fast_exchange.py      # Two-pass density-ratio BP + PyMatching surface-code engine
│   ├── scaling.py            # Lambda=1 crossings, binomial-MLE FSS collapse & duration decay
│   ├── hardware.py           # Zenodo range client, elapsed-age forecasting, Spitz & causal TLS
│   ├── stats.py              # Cluster-robust Student-t, sign-flip, Clopper-Pearson & block bootstrap
│   ├── circuit.py            # Surface-code circuit helpers
│   ├── decoders.py           # Exact small-code & MWPM decoder wrappers
│   ├── zenodo.py             # Checksummed Zenodo release builder & downloader
│   └── cli.py                # `renewal-qec` command-line interface
├── experiments/              # Library-driven reproduction scripts (01–10)
├── examples/quickstart.py    # Self-contained API walkthrough
├── tests/                    # Core library + paper reproduction pytest suites
├── configs/benchmark.yaml    # Canonical noise & circuit benchmark parameters
├── data/                     # Compact processed per-batch NPZs & hardware outcome blocks (~12 MB)
├── results/                  # All 15 structured JSON result summaries & RESULTS_SUMMARY.md
├── figures/                  # Publication vector PDFs & 300-DPI PNGs
└── manuscript/               # Compiled manuscript PDF
```

---

## Zenodo Archival Data & Raw Hardware Provenance

The complete checksummed data and results archive for v1.0.0 is permanently archived on Zenodo:

- **Renewal-QEC Paper Dataset & Results Archive (v1.0.0):** [10.5281/zenodo.25070105](https://doi.org/10.5281/zenodo.25070105) (all versions concept DOI: [10.5281/zenodo.25070104](https://doi.org/10.5281/zenodo.25070104))

You can fetch and unpack the Zenodo archive directly via the CLI, or rebuild it locally from source:

```bash
renewal-qec fetch-zenodo --record-id 25070105 --dest ./renewal-qec-data
# Or rebuild the checksummed archive locally:
python experiments/10_build_zenodo_release.py
```

Raw superconducting hardware `.b8`/`.01` binary records are **not** duplicated here; they are publicly archived by Google Quantum AI on Zenodo:

- **Willow 2024 ($d=29$ repetition code & $d=3,5,7$ surface codes):** [10.5281/zenodo.13273331](https://doi.org/10.5281/zenodo.13273331)
- **Willow 2026 (RL fine-tuned $d=7$ surface codes):** [10.5281/zenodo.18896801](https://doi.org/10.5281/zenodo.18896801)

---

## Citation

If you use `renewal-qec` or any results from this work, please cite:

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
  version   = {1.0.0},
  doi       = {10.5281/zenodo.25070105},
  url       = {https://doi.org/10.5281/zenodo.25070105}
}
```

Machine-readable citation metadata is provided in [`CITATION.cff`](CITATION.cff) and [`.zenodo.json`](.zenodo.json).

## License

Released under the [MIT License](LICENSE).
