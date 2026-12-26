# renewal-qec

`renewal-qec` is a Python toolkit for **quantum error correction with time-correlated noise**. Use it to estimate calibration needs for repetition codes, compare surface-code decoders on the same measurement records, and choose which correlations to include in a decoding graph.

Two qubits can have the same average fault rate, yet one may be especially likely to fail again two rounds after a fault. A *renewal model* treats the waiting times between successive faults as independent draws from the same distribution. The library lets you test when that timing changes the best correction and whether using it reduces logical errors.

## Try it with three qubits

Install the core package with Python 3.10 or later. Both examples below run without a quantum device or a data download.

```sh
python -m pip install renewal-qec
```

Imagine that both parity checks of a three-qubit repetition code read zero for three rounds. The checks can’t distinguish a flip of all three qubits from no flip. Which correction should you apply?

The two built-in noise models agree on the fault statistics of every pair of adjacent rounds. They differ in how often a fault returns two rounds later.

```python
import renewal_qec as rq

for name, law in [("A", rq.LAW_A), ("B", rq.LAW_B)]:
    posterior = rq.witness_all_zero_posteriors(law)
    flip = posterior["p_X123"]
    correction = "apply logical X" if flip > posterior["p_I"] else "do nothing"
    print(name, f"{float(flip):.1%}", correction)
```

```text
A 64.4% apply logical X
B 41.7% do nothing
```

The percentages are the probabilities of a logical flip given the same six check readings. Under A a flip is more likely than no flip. Under B the reverse is true. A correlation measured two rounds apart can distinguish the models.

## How much calibration is enough?

Suppose you know the fault rate is 3%, but the probability of a fault returning two rounds later could be either 3% or 75%. How much calibration does a distance-five repetition code need to get within 10% of the logical error rate of a decoder that knows the true model?

```python
import renewal_qec as rq

study = rq.RepetitionStudy(k=2, fault_rate=0.03, recurrence_interval=(0.03, 0.75))
budget = study.calibration_budget(distance=5, target_excess=0.10)
assert budget is not None

for probes in (0, budget - 1, budget):
    excess = study.relative_excess([5], probes=probes)[5]
    print(f"{probes} probes, {float(excess):.1%} relative excess")
```

```text
0 probes, 15.6% relative excess
25 probes, 10.1% relative excess
26 probes, 9.8% relative excess
```

Relative excess measures the increase in logical error compared with knowing the true model. The calculation minimizes the worst of the two relative increases. **26 independent probes** are enough to meet the 10% target. Each probe compares the outcomes of one check two rounds apart, using a fresh pair of sites. This exact calculation assumes independent sites, ideal readout and only the two specified recurrence probabilities.

## Work with circuit and hardware records

Install the optional circuit tools to run the following examples. Both generate their own data by default.

```sh
python -m pip install "renewal-qec[circuit]"
```

- **[Compare surface-code decoders](https://github.com/AI-MathPhys/renewal-qec/blob/v2.0.1/examples/03_decode.py).** Fit a renewal model and a hidden Markov model from detector bits alone. Compare them with a short-memory model on the same held-out shots using the same approximate decoding procedure. The input is a binary array with one row per shot and one column per detector.
- **[Choose which correlations to keep](https://github.com/AI-MathPhys/renewal-qec/blob/v2.0.1/examples/04_selection.py).** For a repetition code, rank connections between rounds by how often removing each one changes a validation decision. Keep the top 20% and compare their logical error rate with the full graph on separate test shots. You can also supply a local IBM `bitstrings.json` file with `--job`.

See the [Python guide](https://github.com/AI-MathPhys/renewal-qec/blob/v2.0.1/src/renewal_qec/README.md) for input formats, model assumptions and examples using your own records.

## Research and reproducibility

The underlying methods are described in [*Temporal memory and the information required for optimal quantum error correction*](https://doi.org/10.5281/zenodo.25613977) by Aurélien Pélissier.

[Reproduction guide](https://github.com/AI-MathPhys/renewal-qec/blob/v2.0.1/REPRODUCIBILITY.md) · [Data and code](https://doi.org/10.5281/zenodo.25617003) · [Lean proofs](https://github.com/AI-MathPhys/renewal-qec/tree/v2.0.1/lean) · [MIT license](https://github.com/AI-MathPhys/renewal-qec/blob/v2.0.1/LICENSE)
