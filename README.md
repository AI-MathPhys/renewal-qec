# Temporal memory and the information required for optimal quantum error correction

## Abstract

Quantum error correction relies on noise calibration, yet short windows of syndrome data can hide correlations that determine the optimal correction. We show that **near-optimal recovery can require modeling temporal correlations without precisely estimating their strength**. Under renewal noise, where faults recur after independent, identically distributed waiting times, spatial redundancy reveals more about recurrence as codes grow. At and above a critical recurrence probability, a single decoder approaches optimal recovery uniformly, while ignoring temporal memory can increase logical error by an exponential factor. Below this cutoff, we identify a regime where two additional syndrome records recover the optimal error exponent, yet closing the relative error gap requires a growing number of records. These findings motivate **decision-oriented calibration**, which prioritizes resolving uncertainties that affect logical recovery. Applying this principle to IBM records, we preserve most of the overall reduction in logical error by retaining only **one-fifth** of the candidate temporal correlations, achieving lower mean logical error than probability-based selection at the same budget.

**Aurélien Pélissier** · [Read the paper](manuscript/renewal_qec_manuscript.pdf) · [Data and LaTeX source](https://doi.org/10.5281/zenodo.25613849) · [Source revision (access required)](https://github.com/Aurelien-Pelissier/renewal-quantum-error-latex/tree/b9100cda7228fc774ec0b08ec36bd39ae304df77) · [Figures and tables](manuscript/INDEX.md) · [Proofs](lean/CURRENT.md) · [Reproduce the results](REPRODUCIBILITY.md)

## Explore the paper

`renewal-qec` is a Python library for studying which temporal statistics a decoder needs to choose a logical correction. The repository includes the experimental drivers, numerical results and Lean 4 formalization. Each row links a question to the relevant part of the paper and code.

| Question | Paper | Code and data |
| --- | --- | --- |
| Can identical calibration windows require opposite corrections? | [Fig. 1](figures/fig1_witness.pdf) · Theorem 1 | [Exact histories](src/renewal_qec/exact.py) · [Enumeration](experiments/01_exact_theory_and_witness.py) |
| What survives degeneracy, bursts and noisy checks? | [Fig. 2](figures/fig2_general_theory.pdf) · Theorem 2 · A | [CSS codes](src/renewal_qec/css.py) · [Bursts](src/renewal_qec/bursts.py) · [Correlated faults](src/renewal_qec/noisy_correlated.py) |
| When does code distance compensate for unknown memory? | [Fig. 3](figures/fig3_memory_hierarchy.pdf) · Theorems 3–4 · B–D | [Repetition risks](src/renewal_qec/repetition.py) · [Interval and calibration experiments](experiments/theorem3/README.md) · [Readout and geometry](experiments/transition/README.md) |
| How does memory affect finite-size suppression? | [Fig. 4](figures/fig4_scaling_phase_diagram.pdf) · F–G | [Exact decoding](src/renewal_qec/exact_bayes.py) · [Two-pass decoding](src/renewal_qec/fast_exchange.py) · [Scaling](src/renewal_qec/scaling.py) |
| How can a decoder certify its choice? | [Fig. 5](figures/fig5_decision_calibration.pdf) · E–G | [Identification](src/renewal_qec/calibration.py) · [Acquisition](src/renewal_qec/adaptive_calibration.py) · [Stopping certificates](src/renewal_qec/sequential_certification.py) |
| Which correlations help on hardware? | [Fig. 6](figures/fig6_experimental_hardware.pdf) · H | [IBM transfer](experiments/ibm_transfer.md) · [Rigetti reset](experiments/18_rigetti_reset_intervention.py) · [Google controls](experiments/08_hardware_transfer_and_bursts.py) |

<a href="figures/fig1_witness.pdf"><img src="figures/fig1_witness.png" width="100%" alt="Figure 1. Relative loss at low fault rates and two laws that require opposite corrections for the same syndrome."/></a>

*Figure 1.* Panel a shows the relative cost of incomplete calibration at low fault rates. In the separate example in panels b–d, both laws agree on all adjacent two-round patterns. After three rounds without a detection event, law A favors a logical flip (64.4%) and law B favors identity (58.3%).

## Run a first calculation

Use Python 3.10 or later. Install the [PyPI package](https://pypi.org/project/renewal-qec/2.0.0/) in a fresh virtual environment.

```sh
python -m pip install renewal-qec==2.0.0
renewal-qec info
```

The [Python guide](src/renewal_qec/README.md) includes four examples. Start with [the correction flip](examples/01_ambiguity.py) and [the two-law probe budget](examples/02_calibration.py). For [matched decoding](examples/03_decode.py) and [decision-sensitive selection](examples/04_selection.py), install the optional backends with `python -m pip install "renewal-qec[circuit]==2.0.0"`.

For the paper drivers, figures and tests, clone this repository and run `python -m pip install -e ".[all]"` from its root. See the [reproduction guide](REPRODUCIBILITY.md) for data and Lean dependencies.

Try the three-round calculation in Python.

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

- [Figure gallery](figures/README.md) links all six main and fifteen supplementary figures. Both plotting commands write to `figures_reproduced/`. Filter by printed number, for example `--figures S2 S9` on the supplementary command.
- [Paper index](manuscript/INDEX.md) links each figure, table, numbered mathematical statement and labelled equation to its PDF page. The [reproduction guide](REPRODUCIBILITY.md) lists scripts, inputs, optional hardware downloads and verification steps.
- [Lean guide](lean/README.md) explains how to build and audit the proofs. The [coverage map](lean/CURRENT.md) gives assumptions and separates formal proofs from computational checks.

## Reading the results

A decoder can need temporal memory even when it can tolerate uncertainty about the recurrence probability. In the repetition-code model, spatial redundancy helps distinguish fault histories. The [calibration results](lean/SUPPLEMENT_G.md) also distinguish matching the oracle error exponent from approaching its logical error in relative terms.

The circuit comparisons use finite distances and a specified inference procedure. The hardware results illustrate how readout and the choice of error metric affect the value of extra temporal correlations.

| Records | What changed when the decoder used more correlations? |
| --- | --- |
| [Rigetti, Table S13](manuscript/tables/table_S13.tex) | Across five reset-free circuits, adding lag two reduced mean logical error by 1.097 percentage points with binary readout. On the same 20,000 shots per circuit, it increased mean error by 0.294 points when the decoder already had analog likelihoods. |
| [IBM, Table S15](manuscript/tables/table_S15.tex) | Selecting one-fifth of the candidates by their effect on decisions retained 86.0% of the pooled improvement over lag one. The full graph had the lowest pooled error, 0.5203% against 0.5387% for the sparse graph. The primary comparison weights configurations equally. |
| [Google, Table S12](manuscript/tables/table_S12.tex) | Adding the full set of candidate edges increased mean logical error by 0.130 percentage points across 16 conditions in the nested evaluation. |

## Citation and license

[Software citation](CITATION.cff) · [Preprint DOI](https://doi.org/10.5281/zenodo.25613977) · [Data v2.0.0](https://doi.org/10.5281/zenodo.25613849) · [All data versions](https://doi.org/10.5281/zenodo.25070104) · [PyPI](https://pypi.org/project/renewal-qec/) · [MIT license](LICENSE)

For the results in this paper, cite [the v2.0.0 dataset](https://doi.org/10.5281/zenodo.25613849). It archives the [tagged software](https://github.com/AI-MathPhys/renewal-qec/releases/tag/v2.0.0), paper sources, proof files and experimental records. The [preprint](https://doi.org/10.5281/zenodo.25613977) and the main archive include the same 123-page PDF. The [manifest](manuscript/paper.json) pins the LaTeX source, PDF and result files.

<details>
<summary>BibTeX</summary>

```bibtex
@misc{pelissier2026renewalqec,
  title   = {Temporal memory and the information required for optimal quantum error correction},
  author  = {P{\'e}lissier, Aur{\'e}lien},
  year    = {2026},
  publisher = {Zenodo},
  note    = {Preprint, version 2},
  doi     = {10.5281/zenodo.25613977},
  url     = {https://doi.org/10.5281/zenodo.25613977}
}

@dataset{pelissier2026renewalqec_data,
  title     = {Data, Code, Lean 4 Formalization, and Reproducible Results for: Temporal memory and the information required for optimal quantum error correction},
  author    = {P{\'e}lissier, Aur{\'e}lien},
  year      = {2026},
  publisher = {Zenodo},
  version   = {2.0.0},
  doi       = {10.5281/zenodo.25613849},
  url       = {https://doi.org/10.5281/zenodo.25613849}
}
```

</details>
