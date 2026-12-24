# Python library

[Paper](../../manuscript/renewal_qec_manuscript.pdf) · [Inputs and commands](../../REPRODUCIBILITY.md) · [Tests](../../tests)

Install from the repository root with `python -m pip install -e .` for core calculations or `python -m pip install -e ".[all]"` for the examples, plotting, circuit simulations and tests. All snippets below can run independently. Probabilities and relative excesses are fractions unless a field specifies percent or percentage points.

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
