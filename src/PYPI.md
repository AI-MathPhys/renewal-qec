# renewal-qec

**Temporal memory and the information required for optimal quantum error correction**

Which fault correlations can change a logical correction? This Python library accompanies the [paper](https://github.com/AI-MathPhys/renewal-qec/blob/v2.0.0/manuscript/renewal_qec_manuscript.pdf) by Aurélien Pélissier. It supports exact small-code calculations, syndrome-only calibration, approximate surface-code decoding, and selection of temporal edges in repetition-code graphs.

## Install

Use Python 3.10 or later. The core package needs NumPy, SciPy and PyYAML.

```sh
python -m pip install renewal-qec==2.0.0
renewal-qec repetition --k 2 --p 0.03 --v 0.75 --distance 5
```

For circuit and matching backends, install `python -m pip install "renewal-qec[circuit]==2.0.0"`.

## Exact two-law risk

```python
import renewal_qec as rq

for law in (rq.LAW_A, rq.LAW_B):
    print(rq.witness_all_zero_posteriors(law))

study = rq.RepetitionStudy(k=2, fault_rate=.03, recurrence_interval=(.03, .75))
print(study.recurrence_cutoff())
print(study.relative_excess([3, 5, 7]))
print(study.calibration_budget(distance=5, target_excess=.10))  # 26
```

The cutoff concerns uniform recovery over the interval at growing odd distances. The finite calculation compares its **two endpoints**. Each additional probe observes whether one check on two fresh independent sites changes between the endpoints, at the same recurrence. The number 26 is specific to this binary experiment with known fault rate and ideal readout.

## Workflows

- [Measurement ambiguity](https://github.com/AI-MathPhys/renewal-qec/blob/v2.0.0/examples/01_ambiguity.py) reproduces the three-round correction flip.
- [Calibration](https://github.com/AI-MathPhys/renewal-qec/blob/v2.0.0/examples/02_calibration.py) evaluates finite risk, asymptotics and a confidence interval.
- [Matched decoders](https://github.com/AI-MathPhys/renewal-qec/blob/v2.0.0/examples/03_decode.py) compares fitted renewal, HMM and Markov priors using the same two-pass inference schedule.
- [Correlation selection](https://github.com/AI-MathPhys/renewal-qec/blob/v2.0.0/examples/04_selection.py) ranks temporal edges by validation decision changes without using logical labels. It runs on generated records or one IBM job.

The [API guide](https://github.com/AI-MathPhys/renewal-qec/blob/v2.0.0/src/renewal_qec/README.md) documents assumptions, input shapes and examples. The [research repository](https://github.com/AI-MathPhys/renewal-qec/tree/v2.0.0) contains experiment drivers, Lean proofs, figure scripts and reproduction instructions. [Data archive v2.0.0](https://doi.org/10.5281/zenodo.25613849) · [Preprint](https://doi.org/10.5281/zenodo.25613977) · [MIT license](https://github.com/AI-MathPhys/renewal-qec/blob/v2.0.0/LICENSE)
