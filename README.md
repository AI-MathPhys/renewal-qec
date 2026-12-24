# Temporal fault memory and the limits of local noise calibration in quantum error correction

> **Revised manuscript** — [Vector figures and reproduction instructions](manuscript/revised/README.md) for *Temporal memory and the information required for optimal quantum error correction*. Use `--revised` for the burst comparison, spatial sharing on IBM records and equal-budget graph selection. The material below documents the archived preprint.

## Abstract

Quantum error correction relies on calibrated noise models, yet even exact local statistics can leave the optimal recovery uncertain. We establish a **limit on local calibration** by constructing, for any fixed window of at least two rounds, two renewal processes with identical window statistics that require opposite corrections for the same longer syndrome record. As code distance grows, spatial redundancy can resolve this ambiguity for any fixed pair of noise laws in our model. Yet even an arbitrarily narrow interval of uncertainty can sustain a relative penalty through the rare records that dominate logical failure. This motivates **decision-oriented calibration**, which certifies near-optimal recovery without complete noise identification, reducing calibration costs in simulations. On experimental IBM records, we preserve most of the logical error reduction while retaining only **one-fifth** of the candidate temporal correlations in the decoder. Rigetti and Google records further reveal how measurement architecture and readout information can render additional correlations redundant or even detrimental.

**Aurélien Pélissier** · [Read the paper](manuscript/renewal_qec_manuscript.pdf) · [LaTeX source](https://github.com/Aurelien-Pelissier/renewal-quantum-error-latex/tree/1f51a0538f310233ffa85db6169e5cbb5a808abd) · [Figures and tables](manuscript/INDEX.md) · [Proofs](lean/CURRENT.md) · [Reproduce the results](REPRODUCIBILITY.md)

> **Scope of “any fixed pair” in the abstract.** With one ideal deployment record, relative excess vanishes for the pair in Theorem 1. For some other fixed pairs it grows exponentially. At `K = 2` and `p = 0.03`, the pair {0.03, 0.10} is one such example. [Section C.1](manuscript/renewal_qec_manuscript.pdf#page=57) gives the criterion and [the two-law checks](experiments/transition/README.md) reproduce the comparison.

## Explore the paper

`renewal-qec` is a Python library for studying which temporal statistics a decoder needs to choose a logical correction. The repository includes the experimental drivers, numerical results and Lean 4 formalization. Each row links a question to the relevant part of the paper and code.

| Question | Paper | Code and data |
| --- | --- | --- |
| Can identical calibration windows require opposite corrections? | [Fig. 1](figures/fig1_witness.pdf) · Theorem 1 | [Exact histories](src/renewal_qec/exact.py) · [Enumeration](experiments/01_exact_theory_and_witness.py) |
| What survives degeneracy, bursts and noisy checks? | [Fig. 2](figures/fig2_general_theory.pdf) · Theorem 2 · A | [CSS codes](src/renewal_qec/css.py) · [Bursts](src/renewal_qec/bursts.py) · [Correlated faults](src/renewal_qec/noisy_correlated.py) |
| When does code distance compensate for unknown memory? | [Fig. 3](figures/fig3_memory_hierarchy.pdf) · Theorem 3 · B–D | [Repetition risks](src/renewal_qec/repetition.py) · [Interval and calibration experiments](experiments/theorem3/README.md) · [Readout and geometry](experiments/transition/README.md) |
| How does memory affect finite-size suppression? | [Fig. 4](figures/fig4_scaling_phase_diagram.pdf) · F–G | [Exact decoding](src/renewal_qec/exact_bayes.py) · [Two-pass decoding](src/renewal_qec/fast_exchange.py) · [Scaling](src/renewal_qec/scaling.py) |
| How much calibration is enough for recovery? | [Fig. 5](figures/fig5_decision_calibration.pdf) · E–G | [Identification](src/renewal_qec/calibration.py) · [Acquisition](src/renewal_qec/adaptive_calibration.py) · [Stopping certificates](src/renewal_qec/sequential_certification.py) |
| Which correlations help on hardware? | [Fig. 6](figures/fig6_experimental_hardware.pdf) · H | [IBM transfer](experiments/ibm_transfer.md) · [Rigetti reset](experiments/18_rigetti_reset_intervention.py) · [Google controls](experiments/08_hardware_transfer_and_bursts.py) |

<a href="figures/fig1_witness.pdf"><img src="figures/fig1_witness.png" width="100%" alt="Figure 1. Relative loss at low fault rates and two laws that require opposite corrections for the same syndrome."/></a>

*Figure 1.* Panel a shows the relative cost of incomplete calibration at low fault rates. In the separate example in panels b–d, both laws agree on all adjacent two-round patterns. After three rounds without a detection event, law A favors a logical flip (64.4%) and law B favors identity (58.3%).

## Run a first calculation

Use Python 3.10 or later in a fresh virtual environment. Install from this checkout to use the same library as the experiments.

```sh
git clone https://github.com/AI-MathPhys/renewal-qec.git
cd renewal-qec
python -m pip install -e ".[all]"
renewal-qec info
```

For just the core library, use `python -m pip install -e .`. Try the three-round calculation in Python.

```python
import renewal_qec as rq

for law in (rq.LAW_A, rq.LAW_B):
    posterior = rq.witness_all_zero_posteriors(law)
    print(f"Logical flip: {float(posterior['p_X123']):.1%}")
```

The output is `64.4%` and `41.7%`. The class with larger posterior determines the correction. The [library guide](src/renewal_qec/README.md) gives worked examples for general codes, calibration, distance, decoding and hardware data.

## Reproduce the paper

Run these commands in the repository root. The checked-in numerical inputs suffice for the plots, table exports and manuscript checks.

```sh
python scripts/check_paper.py --embedded
python scripts/make_main_figures.py
python scripts/make_supplementary_figures.py
python scripts/make_supplementary_tables.py --out-dir tables_reproduced --latex
python -m pytest -q
```

- [Figure gallery](figures/README.md) links all six main and sixteen supplementary figures. Both plotting commands write to `figures_reproduced/`. Filter by printed number, for example `--figures S2 S9` on the supplementary command.
- [Paper index](manuscript/INDEX.md) links each figure, table, numbered mathematical statement and labelled equation to its PDF page. The [reproduction guide](REPRODUCIBILITY.md) lists scripts, inputs, optional hardware downloads and verification steps.
- [Lean guide](lean/README.md) explains how to build and audit the proofs. The [coverage map](lean/CURRENT.md) gives assumptions and separates formal proofs from computational checks.

## Reading the results

The circuit comparisons use finite distances and a specified inference procedure. The hardware analyses test decisions on particular records. Their results depend on measurement geometry and how the observations are weighted.

For example, [Table S15](manuscript/tables/table_S15.tex) gives each IBM configuration equal weight for the primary comparison. Pooling chain decisions instead gives 0.5387% error with the sparse graph and 0.5203% with the full graph. Neither comparison establishes statistical equivalence.

## Citation and license

[Software citation](CITATION.cff) · [Preprint DOI](https://doi.org/10.5281/zenodo.25506464) · [Data DOI](https://doi.org/10.5281/zenodo.25070104) · [PyPI](https://pypi.org/project/renewal-qec/) · [MIT license](LICENSE)

For the exact manuscript and inputs used here, cite the repository commit alongside the archival identifiers. The [manifest](manuscript/paper.json) pins the LaTeX source, PDF and result files.

<details>
<summary>BibTeX</summary>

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

</details>
