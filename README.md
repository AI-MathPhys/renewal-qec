# When Renewal Fault Memory Reverses the Optimal Logical Correction in Quantum Error Correction (`renewal-qec`)

[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![Python 3.10+](https://img.shields.io/badge/python-3.10%2B-blue.svg)](pyproject.toml)
[![Manuscript](https://img.shields.io/badge/Manuscript-PDF-red.svg)](manuscript/Renewal_QEC_manuscript.pdf)

Clean, self-contained reproduction repository for the manuscript:

> **When Renewal Fault Memory Reverses the Optimal Logical Correction in Quantum Error Correction** ([Manuscript PDF](manuscript/Renewal_QEC_manuscript.pdf))

<p align="center">
  <img src="results/figures/witness.png" width="94%" alt="Exact Three-Round Renewal Ambiguity Witness in Quantum Error Correction"/>
</p>

---

## Overview & Key Findings

Syndrome-based noise learning in quantum error correction (QEC) typically calibrates static or adjacent two-round detector error models (DEMs). This repository accompanies the study asking: **which temporal correlations must a decoder learn from syndromes to choose the optimal logical recovery, and when does renewal memory actually change the logical decision?**

1. **Exact Finite-Horizon Identification & Three-Round Logical Ambiguity (`src/renewal_qec/exact.py`, Sections 1–2 & Figure 1)**:
   - **Proposition 1 (Syndrome-Difference Moment Identification)**: For a three-qubit repetition code ($Z_1Z_2, Z_2Z_3$, logical operator $X_L = X_1X_2X_3$) under three independent stationary renewal Pauli-$X$ fault processes with rate $0 < p < 1/2$, the single-check flip expectation $M = \mathbb{E}[(-1)^{D_{12,t}}] = (1-2p)^2$ and lag-$k$ cross-check correlations $C_k = \mathbb{E}[(-1)^{D_{12,t}+D_{23,t+k}}] = M(1-4p+4pr_k)$ uniquely invert to the fault rate $p$ and all return probabilities $r_k = \mathbb{P}(Z_{2,t+k}=1 \mid Z_{2,t}=1)$ ($1 \le k < T$), which by renewal regeneration and inclusion–exclusion determine every $T$-round fault word probability and the Bayes-optimal logical recovery.
   - **Three-Round Ambiguity Witness (Figure 1)**: Two stationary renewal gap laws with mean gap $\mu=3$ ($p=1/3$) and $r_1=0$—**Law A** (gaps $\{2, 5\}$ with probabilities $2/3, 1/3$) and **Law B** (gaps $\{2, 11\}$ with probabilities $8/9, 1/9$)—induce the **exact same $7\times 7$ two-round fault distribution** on every adjacent pair of rounds and share $(M, C_1) = (1/9, -1/27)$, yet separate at lag-two cross-check correlation ($C_2 = 5/81$ vs. $23/243$) and require **opposite logical recoveries** on the three-round all-zero syndrome record $y=(00,00,00)$:
     - Under Law A: $\hat{L}(y) = X_1X_2X_3$ with exact posterior $29/45 \approx 0.6444$.
     - Under Law B: $\hat{L}(y) = I$ with exact posterior $1024/1755 \approx 0.5835$.
   - **Corollary 1 (Minimax Regret Floor)**: Any decoder calibrated only on adjacent two-round statistics common to Laws A and B incurs at least $\frac{3809}{469476} \approx 0.8113$ percentage points of unconditional excess logical error risk on the all-zero record alone ($22,112$ calibration shots distinguish $C_2$ at $5\%$ two-sided error via Hoeffding's inequality).
   - **Theorem 1 (Two-Round Cubic Decision Boundary)**: On two rounds with syndrome difference $(He_i, He_i)$, the Bayes-optimal recovery switches from $I$ to $X_1X_2X_3$ iff $2b^3 > ac(a+c)$ where $b = p(1-u), c = pu, a = 1-p-b$. Under a refractory renewal law ($p=1/3, h=(1/4,1/3,2/5)$), memory-aware decoding reduces unconditional two-round logical risk from $5/12$ to $3/8$ (excess risk $1/24 \approx 4.17$ pp).
   - **Proposition 2 & Theorem 2 (Noisy Check Readout & Certified Rational Intervals)**: Unknown independent check measurement error rates $0 \le q_L, q_R < 1/2$ cancel exactly in interior check-change ratios ($m^2 = M_L M_R / C_0$), and outward dyadic rational interval arithmetic (`Band`) certifies finite-sample logical decision signs.

2. **Matched Four-Arm Surface-Code Replay (`src/renewal_qec/decoders.py`, Section 3, Tables 1–2, Figure 2)**:
   - Disaggregating an earlier 9-condition ($276,480$-circuit) rotated surface-code scaling study across distances $d \in \{7, 11, 15\}$ (`Nominal` renewal, `Regime` HMM, `Row bursts`) revealed that renewal-pipeline gains over an archived 4-pass HMM concentrated in `shared_x` cells ($9/9$ cells), whereas the HMM had lower error in $16/18$ `independent` cells (Figure 2).
   - Replaying $5,120$ paired `shared_x` nominal circuits ($40$ calibration batches $\times 64$ shots at $d=7$ and $d=11$) under a **strictly identical** 2-pass density-ratio Exchange + PyMatching decoder (`Renewal`, `HMM`, `Renewal off`, `HMM off`, where `off` replaces the block history law $P(z_{1:T})$ with the product of its round marginals $\prod_t p_t$) shows:
     - **Temporal memory substantially reduces logical error**: Retaining cross-round dependence (`off` minus full) lowers logical error by **$+2.27$ pp** $[+0.49, +4.05]$ at $d=7$ and **$+5.08$ pp** $[+3.04, +7.12]$ at $d=11$ for Renewal, and by **$+2.30$ pp** $[+0.58, +4.03]$ and **$+5.27$ pp** $[+3.22, +7.32]$ for HMM.
     - **Renewal and HMM are indistinguishable under a matched inference engine**: Under identical 2-pass Exchange + MWPM inference, Renewal and HMM achieve $241$ vs. $241$ errors ($9.41\%$ vs. $9.41\%$, contrast $0.00$ pp $[-0.38, +0.38]$) at $d=7$ and $172$ vs. $170$ errors ($6.72\%$ vs. $6.64\%$, contrast $-0.08$ pp $[-0.42, +0.27]$) at $d=11$, with matched query CPU times ($18.3/18.5$ ms and $106.1/105.7$ ms).

3. **Public Distance-29 Repetition-Code Hardware Transfer (`src/renewal_qec/hardware.py`, Section 4)**:
   - Calibrating causal elapsed-time detector hazards on acquisition block `sample_00` ($8,192$ shots, $1,000$ interior rounds, $28$ checks) of Google Quantum AI's distance-29 repetition-code $Z$-basis dataset (Zenodo `10.5281/zenodo.13273331`) and evaluating out-of-sample on `sample_01` ($8,192$ shots, $229,376,000$ detector decisions) reduces held-out Bernoulli log-loss from `0.196280` (Static) to `0.179660` nats/detector (paired gain `0.016620 [0.016447, 0.016793]` nats), with `99.6%` (`0.179728` nats) already captured by lag-1.
   - However, shifting MWPM edge weights by these causal log-odds innovations on $8,192$ five-qubit ($4$-check) spatial restrictions rescues $226$ shots and spoils $229$ ($1,671$ static vs. $1,674$ age-adjusted errors, net $-0.04$ $[-0.72, +0.65]$ pp; $0$ vs. $0$ errors on $2,048$ full $d=29$ shots), showing that improved detector probability forecasting does not automatically lower logical error under heuristic edge reweighting.

---

## Repository Structure

```text
renewal-qec/
├── configs/
│   └── benchmark.yaml                    # Study parameters, seeds, and Zenodo archive metadata
├── data/
│   ├── circuit_replay/                   # Sealed 4-arm matched surface-code replay (40 batches x d=7,11)
│   ├── hardware_replay/                  # Sealed d=29 repetition-code hardware evaluation blocks & fits
│   └── scaling_summary/                  # Sealed 120-batch (276,480-circuit) 9-condition scaling summary
├── manuscript/
│   └── Renewal_QEC_manuscript.pdf        # Compiled manuscript PDF
├── results/
│   ├── figures/                          # Generated Figure 1 (witness) and Figure 2 (cell_contrasts)
│   ├── tables/                           # Auto-generated LaTeX tables and empirical macros
│   ├── exact_theory_verification.json    # Exact rational verification output
│   ├── scaling_summary.json              # 9-condition & 36-cell scaling audit output
│   ├── matched_replay_summary.json       # 4-arm matched replay statistical summary
│   ├── hardware_transfer_summary.json    # Hardware detector log-loss & MWPM transfer summary
│   └── RESULTS_SUMMARY.md                # Consolidated human-readable reproduction report
├── scripts/
│   ├── 01_verify_exact_theory.py         # Verify Theorem 1, Props 1-2, Cor 1, Theorem 2 in exact rationals
│   ├── 02_run_circuit_scaling.py         # Audit 9-condition & 36-cell surface-code scaling study
│   ├── 03_run_matched_replay.py          # Score 5,120-circuit 4-arm matched surface-code replay
│   ├── 04_run_hardware_transfer.py       # Score d=29 repetition-code hardware transfer
│   └── 05_generate_figures_and_tables.py # Render Figures 1-2, LaTeX tables, and RESULTS_SUMMARY.md
├── src/renewal_qec/
│   ├── exact.py                          # Exact Fraction proofs, moment inversion, and Band interval math
│   ├── models.py                         # Stationary renewal laws, EdgeHMM, coupled BlockHMM, regime HMM
│   ├── circuit.py                        # Rotated surface-code Stim/DEM builder & non-Markovian sampling
│   ├── calibration.py                    # Syndrome-only parity feature extraction & specialist fitting
│   ├── decoders.py                       # SharedBP, LiftKernel, block_extrinsic, and ReplayArm
│   ├── hardware.py                       # Zenodo HTTP Range reader, causal age features, hardware scoring
│   └── stats.py                          # Bonferroni Student-t, paired cluster CIs, bootstrap & sign-flip tests
└── tests/
    ├── test_exact_theory.py              # Exact rational theorem & interval arithmetic test suite
    ├── test_models_and_decoders.py       # Renewal/HMM models, zero-safe cavity products & causal age tests
    └── test_empirical_reproduction.py    # End-to-end verification of scaling, replay, and hardware tables
```

---

## Quickstart: Reproducing All Results, Tables, and Figures

### 1. Environment Setup

Only `numpy`, `scipy`, `matplotlib`, `pyyaml`, and `pytest` are required to run all exact proofs, statistical audits, figure/table generation, and test suites (optional circuit simulation packages `stim` and `pymatching` can be installed via `pip install -e ".[circuit]"` for fresh circuit sampling):

```bash
git clone https://github.com/AI-MathPhys/renewal-qec.git
cd renewal-qec
pip install -e ".[dev]"
```

### 2. Run the Full Reproduction Pipeline

Execute the five numbered scripts in order:

```bash
python scripts/01_verify_exact_theory.py
python scripts/02_run_circuit_scaling.py
python scripts/03_run_matched_replay.py
python scripts/04_run_hardware_transfer.py
python scripts/05_generate_figures_and_tables.py
```

### 3. Run the Automated Test Suite

```bash
pytest -v
```

---

## License

MIT License. Public hardware evaluation data in `data/hardware_replay/` derives from Google Quantum AI's Zenodo deposit (`10.5281/zenodo.13273331`, CC-BY-4.0).
