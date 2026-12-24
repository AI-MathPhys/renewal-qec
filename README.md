# Temporal memory and the information required for optimal quantum error correction

[![Paper PDF](https://img.shields.io/badge/Paper-PDF-b31b1b.svg)](manuscript/renewal_qec_manuscript.pdf)
[![Zenodo preprint DOI](https://img.shields.io/badge/Zenodo_preprint-10.5281%2Fzenodo.25613977-1666A4.svg)](https://doi.org/10.5281/zenodo.25613977)
[![Zenodo data DOI](https://img.shields.io/badge/Zenodo_data-10.5281%2Fzenodo.25613849-1666A4.svg)](https://doi.org/10.5281/zenodo.25613849)
[![PyPI](https://img.shields.io/pypi/v/renewal-qec.svg?label=PyPI)](https://pypi.org/project/renewal-qec/)
[![Figures](https://img.shields.io/badge/Figures-6_main_%2B_15_supplementary-087f8c.svg)](figures/)
[![Lean 4](https://img.shields.io/badge/Lean_4-4.30.0_%7C_0_sorry-6f42c1.svg)](lean/)
[![Python 3.10+](https://img.shields.io/badge/Python-3.10%2B-3572a5.svg)](pyproject.toml)
[![Python tests](https://github.com/AI-MathPhys/renewal-qec/actions/workflows/python.yml/badge.svg?branch=main)](https://github.com/AI-MathPhys/renewal-qec/actions/workflows/python.yml)
[![MIT licensed software](https://img.shields.io/badge/Code-MIT-30914c.svg)](LICENSE)

**Aurélien Pélissier** · [Python library](#python-library) · [Paper](#paper) · [Lean proofs](#lean-proofs) · [Reproduce the results](#reproduce-the-results) · [Cite](#citation)

## Abstract

Quantum error correction relies on noise calibration, yet short windows of syndrome data can hide correlations that determine the optimal correction. We show that **near-optimal recovery can require modeling temporal correlations without precisely estimating their strength**. Under renewal noise, where faults recur after independent, identically distributed waiting times, spatial redundancy reveals more about recurrence as codes grow. At and above a critical recurrence probability, a single decoder approaches optimal recovery uniformly, while ignoring temporal memory can increase logical error by an exponential factor. Below this cutoff, we identify a regime where two additional syndrome records recover the optimal error exponent, yet closing the relative error gap requires a growing number of records. These findings motivate **decision-oriented calibration**, which prioritizes resolving uncertainties that affect logical recovery. Applying this principle to IBM records, we preserve most of the overall reduction in logical error by retaining only **one-fifth** of the candidate temporal correlations, achieving lower mean logical error than probability-based selection at the same budget.

## Python library

Use **`renewal-qec`** to ask which correlations in a fault history change a decoder’s choice of logical correction. You can calculate the best decision for a small code, estimate how much calibration it needs, or compare temporal models on the same detector records.

Install the core package with Python 3.10 or later. The first example needs no hardware data.

```sh
python -m pip install renewal-qec==2.0.0
```

### Can the same syndrome call for two different corrections?

Consider a three-qubit repetition code. Noise laws A and B agree on the distribution of every pair of adjacent rounds. Given three rounds with no detections, which logical correction should you apply?

```python
import renewal_qec as rq

for name, law in [("A", rq.LAW_A), ("B", rq.LAW_B)]:
    posterior = rq.witness_all_zero_posteriors(law)
    flip = posterior["p_X123"]
    decision = "logical X" if flip > posterior["p_I"] else "identity"
    print(name, f"{float(flip):.1%}", decision)
```

```text
A 64.4% logical X
B 41.7% identity
```

The percentages give the posterior probability of a logical flip. The two laws fall on opposite sides of 50%, so the optimal correction changes. A check correlation at lag two distinguishes the laws.

| What you want to do | Where to start |
| --- | --- |
| Inspect exact class probabilities for the three-round record | [Logical ambiguity](examples/01_ambiguity.py) |
| Compare logical risk across distances and compute a two-law probe budget | [Calibration with `RepetitionStudy`](examples/02_calibration.py) |
| Fit renewal and HMM priors from syndromes and compare them with truncated memory using the same decoder | [Matched circuit decoding](examples/03_decode.py) |
| Rank temporal edges by how often their removal changes a validation decision, then evaluate on held-out shots | [Edge selection on synthetic or IBM records](examples/04_selection.py) |

For the last two examples, install `python -m pip install "renewal-qec[circuit]==2.0.0"`. The [Python guide](src/renewal_qec/README.md) explains input shapes, model assumptions and how to use your own records.

## Paper

<a href="figures/fig1_witness.pdf"><img src="figures/fig1_witness.png" width="100%" alt="Figure 1. Two laws agree on adjacent fault patterns but favor opposite corrections after three rounds with no detections."/></a>

**Figure 1.** Panel a shows the relative cost of incomplete calibration as the fault rate falls. Panels b–d illustrate the three-round example above. [Open the vector figure](figures/fig1_witness.pdf) · [Browse all figures](figures/)

The paper asks when spatial redundancy can compensate for missing calibration information and when ignoring temporal memory changes the exponential suppression of logical errors. The hardware studies show how the value of a correlation depends on the readout and the decoder.

[Read the paper](manuscript/renewal_qec_manuscript.pdf) · [Find a figure, table or theorem](manuscript/INDEX.md) · [Public LaTeX source and data](https://doi.org/10.5281/zenodo.25613849)

## Lean proofs

The [proof map](lean/PROOFS.md) connects 37 numbered results to their Lean declarations and states their assumptions. Start with [the four main theorems](lean/README.md#main-results). The formalization covers the mathematical models. The experimental measurements and numerical fits have separate Python checks.

With [Elan](https://github.com/leanprover/elan) installed, run these commands from the repository root.

```sh
cd lean
lake exe cache get
lake build --wfail
python scripts/check_lean_placeholders.py
python scripts/check_axioms.py
cd ..
```

## Reproduce the results

From a checkout of this repository, use a fresh Python environment. The included results suffice for the plots and tables. The commands write to separate output directories and leave the paper figures intact.

```sh
python -m pip install -e ".[all]"
python scripts/check_paper.py --embedded
python scripts/make_main_figures.py
python scripts/make_supplementary_figures.py
python scripts/make_supplementary_tables.py --out-dir tables_reproduced --latex
python -m pytest -q tests experiments/theorem3/test_numerics.py
```

The [reproduction guide](REPRODUCIBILITY.md) lists [figure inputs](REPRODUCIBILITY.md#figure-inputs), [table inputs](REPRODUCIBILITY.md#table-inputs) and [downloads for circuit and hardware replay](REPRODUCIBILITY.md#zenodo-data-release).

## Citation

[Preprint](https://doi.org/10.5281/zenodo.25613977) · [Dataset v2.0.0](https://doi.org/10.5281/zenodo.25613849) · [Software citation](CITATION.cff) · [MIT license](LICENSE)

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
