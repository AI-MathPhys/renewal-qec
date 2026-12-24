# Python library

[Paper](../../manuscript/renewal_qec_manuscript.pdf) · [Inputs and commands](../../REPRODUCIBILITY.md) · [Tests](../../tests)

Install from the repository root with `python -m pip install -e .` for core calculations or `python -m pip install -e ".[all]"` for the examples, plotting, circuit simulations and tests. Run the examples directly or supply your own detector arrays for the fitting snippets. Probabilities and relative excesses are fractions unless a field specifies percent or percentage points.

## Four runnable examples

Run these from the repository or the source distribution. The first two use the core install. The others require the circuit extra. The examples generate their own data by default.

| Command | Scope |
| --- | --- |
| [python examples/01_ambiguity.py](../../examples/01_ambiguity.py) | Exact logical posteriors |
| [python examples/02_calibration.py](../../examples/02_calibration.py) | Recurrence cutoff, probe uncertainty and two-law minimax risk |
| [python examples/03_decode.py](../../examples/03_decode.py) | Same held-out shots and inference schedule for three fitted priors |
| [python examples/04_selection.py](../../examples/04_selection.py) | Five graph choices on synthetic data or an IBM chain |

### From checks to logical decisions

`repetition_detectors(checks, final_data)` accepts binary arrays shaped (shots, rounds, checks) and (shots, checks + 1). Rows must follow chronological order. The initial check parity must be zero. The result has one extra terminal layer. The IBM example reverses the stored register order first. Use a separate train, validation and test split within each acquisition group.

```python
import renewal_qec as rq

# train, validation and test contain detector bits, including the terminal layer.
selector = rq.DecisionAwareSelector(max_lag=3, budget=.2).fit(train, validation=validation)
decoder = selector.build_decoder()
predictions = decoder.predict(test)
```

This graph assumes a single repetition chain with one logical observable. The base includes spatial and adjacent-round edges. The selector fits same-check edges at lags 2 through max_lag above a strict probability threshold (default 0.002). The score is the fraction of validation decisions changed by omitting one candidate from the full graph. Ranking costs one validation decode per candidate plus the full decode. Check held-out error separately. A frequently changed decision can still be wrong.

`candidates_` and `influence_` are aligned tuples. `build_decoder(method)` accepts `leave_one_out`, `probability`, `random`, `lag_one` or `full`. The first three round budget times candidate count to the nearest integer, retaining at least one when both are positive. A zero budget retains none. Use a seeded NumPy generator via `rng=` for repeated random draws. The returned decoder exposes `edges` and predicts a length-shots vector of logical flips. Without explicit validation, fit reserves the last third of input shots. [Table S15 protocol](../../experiments/ibm_transfer.md) uses explicit splits and validation caps. Its ten random draws and aggregation over 53 jobs are separate from the one-chain example.

### Compare temporal priors

`RenewalDecoder(circuit, memory_order=2, shared=False, iterations=20, seed=0)` and `HMMDecoder` fit both priors with the same syndrome-only moment estimator. The circuit is a `RotatedMemoryCircuit` from `renewal_qec.fast_exchange`. The calibration and test arrays are binary matrices shaped (shots, detectors) in Stim order. Calibration needs at least memory_order + 3 rounds and usable interior lag information. To deploy at a different distance, supply the training geometry via `fit(y, calibration_circuit=cal)` and keep the noise and block assumptions consistent.

Use `fitted.with_prior("hmm")` or `fitted.with_prior("markov", order=1)` to reuse the fit. Order zero removes temporal memory. The surrogate is formed from the fitted renewal law and is dense, so the wrapper rejects more than 1,024 states per block. All arms use approximate two-pass FastExchange, with a common iteration count. Fitting effort can differ between models. Inspect `diagnostics_` for moment coverage and fit losses. The small tutorial illustrates usage and has no statistical power to rank decoders.

### Probe calibration and its limits

`RepetitionStudy(k, fault_rate, recurrence_interval)` uses ideal checks, independent sites, positive recurrence endpoints strictly below one and the theorem's rate restriction. `risks(distance, probes=n)` and `relative_excess(distances, probes=n)` give the **two-endpoint** game. They provide a lower bound on the worst-case minimax excess over the whole interval. They do not bound the performance of an arbitrary plug-in decoder from above.

A probe is a binary observation on two independent fresh sites at the deployment recurrence. For each conflicting syndrome, observing j positive probes among n multiplies each law's margin by its binomial mass at j. After normalizing by that law's unchanged oracle error, the same fractional tradeoff calculation gives exact randomized minimax excess. The implementation uses integer masses and rational arithmetic. `calibration_budget(distance, target_excess, max_probes=64)` returns the smallest count meeting the target, or None if the cap is insufficient. The search is monotone because extra observations may be ignored. The number of conflict terms grows by a factor of n + 1. Use modest distances and probe counts.

`recurrence_confidence_interval(successes, trials, alpha=.05)` inverts an equal-tailed binomial interval using the monotone probe law at known fault rate. The result is clipped to the assumed interval, with None for an empty intersection. Coverage assumes a fixed number of independent probes. A narrow parameter interval alone does not certify the optimal logical decision. The paper's [whole-record calibration calculations](../../experiments/theorem3/README.md) use a different observation model.

## Window statistics and logical ambiguity

[Exact verification](exact.py) enumerates compatible histories. The two laws in Fig. 1b–d are specified by waiting-time probabilities. The all-zero record has three rounds and two checks per round.

```python
import renewal_qec as rq

for law in (rq.LAW_A, rq.LAW_B):
    print(rq.witness_all_zero_posteriors(law))
game = rq.exact_horizon_k_minimax(2, 0.001)
print(game["minimax_rel_excess"], game["closed_form_rel_limit"])
```

The last call uses the low-rate family in Fig. 1a. It enumerates a finite problem numerically. The second value is its small-rate limit for the default pair.

## CSS codes and bursts

The [CSS module](css.py) checks code-specific counts for the witness. The [burst model](bursts.py) compares two active-state lifetimes while holding fixed the fault probability and immediate conditional return.

```python
import renewal_qec as rq

code = rq.rotated_surface_d3_code()
check = code.verify_non_identifiability(max_d_search=3, scan_partitions=True)
print(check["v_star"])  # 0.2
risk = rq.burst_risks(3, p=0.001, a=0.45)
print(f"{float(risk.minimax_relative):.3%}")  # 4.141%
comparison = rq.burst_comparison(6, p=0.001, a=0.27)
print(f"{float(comparison.markov_relative):.2%}")  # 36.33%
print(f"{float(comparison.minimax_relative):.2%}")  # 0.94%
```

For Figure 2b both rules use the same complete test record. Each penalty is relative to the corresponding law’s own oracle. [The Markov transition proof](../../lean/RenewalQEC/Burst.lean) derives both conditional probabilities from the shared adjacent law.

With `p=None`, `burst_risks` returns the leading oracle coefficients after dividing by the squared fault rate, and the limiting relative excess. Enumeration scales as `8**T` for T rounds. [Noisy and correlated faults](noisy_correlated.py) and [detector circuits](circuit_exact.py) have separate observation models.

## Distance, recurrence and calibration

[Repetition calculations](repetition.py) assume independent sites, ideal checks and one deployment record of length `k + 1`. The two-law game accepts odd distances from three onwards, with `0 < p < 1/(k+2)` and both recurrences strictly between zero and one. Pass `Fraction` inputs for exact non-decimal values. Floating-point inputs use their decimal strings.

```python
from fractions import Fraction
import renewal_qec as rq

risk = rq.repetition_risks(k=2, d=15, p=Fraction(3, 100))
print(f"{float(risk.minimax_relative):.3%}")  # 2.222%
print(f"{float(risk.markov_on_b / risk.oracle_b):.2f}")  # 2.86
print(round(rq.recurrence_cutoff(2, 0.03), 6))  # 0.110348
roots = rq.repetition_exponents(2, 0.03, 0.75)
print(round(roots.log_ratio, 6))  # 0.004005
print(rq.probe_probability(2, 0.03, 0.10))  # 12771/125000
```

- The default game compares recurrences `p` and `3/4`. Change `v_a` and `v_b` to examine other pairs. The four returned values are exact rational numbers. `minimax_relative` is the worst-case fractional increase above each law’s own oracle for the best common randomized decoder.
- The cutoff applies to **positive-length intervals** in [0, 1) at `0 < p <= 1/(k+17)`. A pair and its enclosing interval can have very different risks. The [finite scans](../../experiments/theorem3/README.md) estimate interval risks, and [the proof](../../lean/INTERVAL.md) establishes the limit.
- [Theorem 4](../../lean/RenewalQEC/PaperResults.lean) uses independent lag-K probes with this probability of opposite endpoint increments. For a compact interval of positive length inside (0, 1) extending below the cutoff, vanishing relative excess requires and is achieved by a probe count growing faster than distance, or by any diverging number of full-width calibration records. Two additional records recover the exponent in the [benchmark interval](../../experiments/theorem3/README.md) while allowing nonzero relative excess.
- The exponent calculation returns the endpoint and interior factors, their maximum (oracle root), the matched Markov root and the natural logarithm of the root ratio. It uses floating-point arithmetic. The rate vanishes at `v = p/(1-(k-1)*p)`.
- Run `renewal-qec repetition --k 2 --p 0.03 --v 0.75 --distance 15` for a JSON summary under the interval theorem’s rate restriction. The noisy [detector comparison](distance_readout.py) is a different experiment.

## Logical inference and scaling

Use [noise models](models.py) to specify a renewal prior and construct a stationary Markov surrogate. The following comparison integrates over all detector records for the distance-three example in Fig. S7. Install the circuit dependencies first.

```python
import renewal_qec as rq
from renewal_qec.exact_bayes import make_phenom_circuit, exact_coset_weights_fwht, exact_truncation_regret
from renewal_qec.fast_exchange import stationary_coupled_block

circuit = make_phenom_circuit(distance=3, rounds=4, q_meas=0.002, basis="z")
blocks = circuit.horizontal_blocks(False)
law = rq.EdgeHMM.from_renewal(rq.lag_k_renewal_hazards(0.03, lag=2, return_prob=0.75))
full = stationary_coupled_block(law, width=1, theta=0.0)
a, b, _ = exact_coset_weights_fwht(circuit, blocks, {1: full})
u, v, _ = exact_coset_weights_fwht(circuit, blocks, {1: rq.markov_surrogate(full, 1)})
print(exact_truncation_regret(a, b, u, v)["ratio"])  # about 3.07
```

At larger distances the [two-pass decoder](fast_exchange.py) is approximate. [Experiment 05](../../experiments/05_memory_hierarchy.py) holds the inference procedure fixed across priors. [Scaling](scaling.py) and [resampling](stats.py) provide finite-size comparisons.

## Calibration and stopping

[Calibration](calibration.py) maps a fault rate and two renewal return probabilities to a three-round syndrome distribution. Here each intermediate check reading flips independently with probability 0.01. The terminal checks are ideal.

```python
import renewal_qec as rq

obs = rq.exact_64bin_probs(p=1/3, r1=0, r2=2/3, q_l=0.01, q_r=0.01)
assert obs.size == 64 and abs(obs.sum() - 1) < 1e-12
```

[Decision risk](decision_risk.py) represents exact coset masses or estimated cross-decoding risks. [Acquisition](adaptive_calibration.py) selects actions and [sequential certificates](sequential_certification.py) control stopping. See the [episode tests](../../tests/test_adaptive_calibration.py) for complete policies and the [certificate tests](../../tests/test_sequential_certification.py) for failure cases.

## Hardware records

[Hardware utilities](hardware.py) handle detector features, forecasts and graph weights. Use [the IBM protocol](../../experiments/ibm_transfer.md) to distinguish jobs, physical executions and chain decisions. The two aggregations in Table S15 can be inspected from the repository root.

```python
import json
from pathlib import Path

report = json.loads(Path("results/ibm_transfer/summary.json").read_text(encoding="utf-8"))
for weighting in ("primary_nine", "pooled_chain_decisions"):
    row = report[weighting]
    print(weighting, row["loo20"], row["full"], row["gap_pp"])
```

Here `loo20` and `full` are percentages. The gap is sparse minus full in percentage points. See the [Rigetti](../../experiments/18_rigetti_reset_intervention.py) and [Google](../../experiments/08_hardware_transfer_and_bursts.py) drivers for their separate data layouts.
