# Temporal memory and the information required for optimal quantum error correction

**Aurélien Pélissier**

[![Paper PDF](https://img.shields.io/badge/Paper-PDF-b31b1b.svg)](manuscript/renewal_qec_manuscript.pdf)
[![Zenodo preprint DOI](https://img.shields.io/badge/Zenodo_preprint-10.5281%2Fzenodo.25613977-1666A4.svg)](https://doi.org/10.5281/zenodo.25613977)
[![Zenodo data DOI](https://img.shields.io/badge/Zenodo_data-10.5281%2Fzenodo.25617003-1666A4.svg)](https://doi.org/10.5281/zenodo.25617003)
[![PyPI](https://img.shields.io/pypi/v/renewal-qec.svg?label=PyPI)](https://pypi.org/project/renewal-qec/)
[![Figures](https://img.shields.io/badge/Figures-6_main_%2B_15_supplementary-087f8c.svg)](figures/)
[![Lean 4](https://img.shields.io/badge/Lean_4-4.30.0_%7C_0_sorry-6f42c1.svg)](lean/)
[![Python 3.10+](https://img.shields.io/badge/Python-3.10%2B-3572a5.svg)](pyproject.toml)
[![Python tests](https://github.com/AI-MathPhys/renewal-qec/actions/workflows/python.yml/badge.svg?branch=main)](https://github.com/AI-MathPhys/renewal-qec/actions/workflows/python.yml)
[![MIT licensed software](https://img.shields.io/badge/Code-MIT-30914c.svg)](LICENSE)

## Abstract

Quantum error correction relies on noise calibration, yet short windows of syndrome data can hide correlations that determine the optimal correction. We show that **near-optimal recovery can require modeling temporal correlations without precisely estimating their strength**. Under renewal noise, where faults recur after independent, identically distributed waiting times, spatial redundancy reveals more about recurrence as codes grow. At and above a critical recurrence probability, a single decoder approaches optimal recovery uniformly, while ignoring temporal memory can increase logical error by an exponential factor. Below this cutoff, we identify a regime where two additional syndrome records recover the optimal error exponent, yet closing the relative error gap requires a growing number of records. These findings motivate **decision-oriented calibration**, which prioritizes resolving uncertainties that affect logical recovery. Applying this principle to IBM records, we preserve most of the overall reduction in logical error by retaining only **one-fifth** of the candidate temporal correlations, achieving lower mean logical error than probability-based selection at the same budget.

## The `renewal-qec` Python library

**How much of a qubit’s fault history should a decoder remember?** Two noise sources can have the same average fault rate, yet one may be much more likely to produce another fault two rounds later. A renewal model describes the waiting times between successive faults.

Use `renewal-qec` to calculate the best correction for a small code, estimate how much calibration a repetition code needs, or compare surface-code decoders on the same measurement records.

### Try it on three qubits

Install [renewal-qec 2.0.1](https://pypi.org/project/renewal-qec/2.0.1/) with Python 3.10 or later. This example runs locally without hardware data.

```sh
python -m pip install renewal-qec==2.0.1
```

Suppose both parity checks of a three-qubit repetition code read zero for three rounds. A flip of all three qubits leaves the checks unchanged. Should you apply a logical X or leave the state alone?

```python
import renewal_qec as rq

for name, model in [("A", rq.LAW_A), ("B", rq.LAW_B)]:
    posterior = rq.witness_all_zero_posteriors(model)
    p_flip = posterior["p_X123"]
    action = "apply logical X" if p_flip > posterior["p_I"] else "do nothing"
    print(f"Model {name}   {float(p_flip):.1%}   {action}")
```

```text
Model A   64.4%   apply logical X
Model B   41.7%   do nothing
```

The percentages are the probabilities of a logical flip given the same six readings. The two models agree on the fault distribution of every pair of adjacent rounds. They differ in how often faults recur two rounds apart. That difference pushes the probability above 50% for A and below 50% for B, reversing the optimal decision.

### Use the library in your own analysis

| Runnable example | What you can do |
| --- | --- |
| [Logical corrections](examples/01_ambiguity.py) | Compute the exact probabilities behind the three-qubit example. |
| [Calibration budgets](examples/02_calibration.py) | Find the minimum number of probes needed to meet a target error bound for two candidate models. |
| [Surface-code decoding](examples/03_decode.py) | Fit renewal and hidden Markov models from detector bits and compare them with a short-memory model on held-out shots. |
| [Correlation selection](examples/04_selection.py) | Keep the edges that most often change a decision and test the resulting graph on synthetic or IBM records. |

The first two examples use the core package. For the circuit and hardware examples, install `python -m pip install "renewal-qec[circuit]==2.0.1"`. The [Python guide](src/renewal_qec/README.md) explains how to prepare your own detector arrays and interpret the results.

## Reproducing the paper

[Read the paper](manuscript/renewal_qec_manuscript.pdf) · [Find a result by page](manuscript/INDEX.md) · [Download the LaTeX source and data](https://doi.org/10.5281/zenodo.25617003)

<a href="figures/fig1_witness.pdf"><img src="figures/fig1_witness.png" width="100%" alt="Figure 1. The cost of incomplete calibration at low fault rates and the opposite logical decisions for the three-qubit example."/></a>

**Figure 1.** Panel a shows how the relative cost of incomplete calibration changes as faults become rare. Panels b–d show the two noise models from the example above.

The repository includes the numerical results needed for all 21 figures and the analysis tables.

- [Rebuild the paper and tables](REPRODUCIBILITY.md) from the archived LaTeX source and the included results.
- [Redraw a figure](figures/README.md) using its command, input files and plotting scripts.
- [Replay the experiments](REPRODUCIBILITY.md#calculations-and-experiments) with the simulation batches or hardware records.

## Lean proofs

The [Lean guide](lean/README.md) links the paper’s mathematical results to their formal statements and explains how to build and check the proofs.

## Citation

[Preprint](https://doi.org/10.5281/zenodo.25613977) · [Dataset](https://doi.org/10.5281/zenodo.25617003) · [Software citation](CITATION.cff) · [MIT license](LICENSE)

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
  version   = {2.0.1},
  doi       = {10.5281/zenodo.25617003},
  url       = {https://doi.org/10.5281/zenodo.25617003}
}
```

</details>
