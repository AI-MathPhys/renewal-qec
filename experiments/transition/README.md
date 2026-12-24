# Uniform recovery, readout and spatial extent

Read the [theorem](../../manuscript/renewal_qec_manuscript.pdf#page=8) and the [proof inventory](../../lean/PROOFS.md). These calculations concern the cost of using a single recovery rule when the recurrence is unknown. The denominator is each law's own Bayes error. A growing ratio can accompany decreasing absolute logical error. The scripts here do not refit hardware or regenerate any figures.

## Reproduction

Use Python 3.10 or newer from this directory with assertions enabled. The first four checks need only the standard library. The third and fourth commands write the adjacent CSVs and take longer. The numerical readout bounds require NumPy and SciPy, and the noisy terminal calculation uses a 64-bit C library. Tested with Python 3.13 on Windows and Clang from the Lean 4.30.0 toolchain. The C code uses unsigned 128-bit integers. Keep IEEE binary64 round-to-nearest and disable unsafe reassociation, fast math and contraction.

```sh
python certify.py
python check.py
python finite.py
python calibration.py
python noisy_bounds.py
```

For the terminal channel, build with `./build.ps1` in PowerShell on Windows with the indicated Lean toolchain, or use the following command on a compatible Linux system.

```sh
cc -std=c11 -O3 -shared -fPIC -ffp-contract=off -fno-math-errno limits.c -o limits.so -lm
```

Then run the following checks.

```sh
python check_readout.py
```

## What to check

| Section | Files | Scope and reference values |
|---|---|---|
| [B.4](../../manuscript/renewal_qec_manuscript.pdf#page=58) | certify.py, finite.py, distances.csv | At K=2 and p=v=0.03 the pair base is about 1.00047009 for w=0.10 and 0.81062696 for w=0.75. The fixed-list crossing is near 0.1146139063. Integer history counts and the exact two-law minimax dual give the finite columns, checked by direct enumeration at d=3,5. The CSV headers encode recurrences in thousandths. |
| [B.5 and C.1](../../manuscript/renewal_qec_manuscript.pdf#page=60) | certify.py, [interval proof](../../lean/INTERVAL.md), [root checks](../../lean/RenewalQEC/Transition.lean) | Interval cutoff approximately 0.11034792156. The second-derivative enclosure on [0.0004999,0.0005001] distinguishes fixed finite subsets from their interval. The fixed decoder in distances.csv uses 0.111, a rational design above the cutoff. |
| [C.4](../../manuscript/renewal_qec_manuscript.pdf#page=66) | certify.py, calibration.py, calibration.csv | For [0.03,0.10], one-record lower base above 1.00012344 and the two-record coefficient below 1.94. The CSV evaluates the two endpoints only, with an independent exhaustive two-record dual check through d=9. |
| [D.2](../../manuscript/renewal_qec_manuscript.pdf#page=71) | check_readout.py, bounds.py, limits.c | At r=0.008, v=0.03, w=0.50 the upper bounds at q=0.001 and 0.002 are below 0.99851 and 0.99993. The lower bound at q=0.008 exceeds 1.00017. Use `python check_readout.py --grid-only` to compare four extensions with direct observation sums. |
| [D.3–D.6](../../manuscript/renewal_qec_manuscript.pdf#page=74) | noisy_bounds.py, check.py | Ideal-terminal reference line at the required tilts, exact rational transfer bounds for the square, both checkerboards, connector parities through width 13, and a small common-support gluing check. The sign transfer uses bulk rate 1e-16 and final readout rate 1e-20. The sign at 0.005 bulk and 0.008 readout is open. |

## Scope and limitations

- The fixed-list proof excludes diagonal pairs and treats equality separately. The Chernoff minimum alone would lose the square-root prefactor. At equality, the tilted law must favor the selected histories over the two opposite histories. Section B.4 rules out coincidence with either symmetric tilt.
- The interval proof includes the endpoint and allows alternatives to move with distance. The local stability bound keeps the ratio of the tilted mass to the true oracle base. Replacing that ratio by a generic exponential upper bound would lose uniformity at the cutoff. The Markov exponent is pointwise in the true recurrence.
- The one-record obstruction allows complete site histories for calibration. The two-record construction observes only syndromes and accounts for every compatible calibration translation. Matching the exponent is weaker than matching the relative risk.
- Grid interpolation encloses the exact finite-horizon recursion after compatible histories have been summed. Growth uses three tilts on one fixed lower grid, together with upper bounds on the two same-law radii. Decay uses the half tilt with the opposite enclosure directions. Row tests use positive test vectors. The arithmetic assumptions and margins are specified in D.2. The ideal-terminal script includes additional comparison cases. Only the three bounds used in D.3–D.6 enter the transfer.
- In D.3–D.6 the connected-set estimate controls disagreement under the tilted law, not under an assumption of independent posterior sites. The sparse-cut estimate is one-sided. The proof of the overlap lower bound glues reflected block pairs and allows two block types at the minimizing tilt. The geometric transfer bound loses usefulness at the benchmark rates.
- [Theorem 3 in Lean](../../lean/RenewalQEC/PaperResults.lean) includes both directions of the interval cutoff, the original pair and the general Markov log ratio. The [proof guide](../../lean/INTERVAL.md) explains the [uniform $O(d^{-1/2})$ rate](../../lean/RenewalQEC/RateTheorem.lean) and [exponential decay above a fixed gap](../../lean/RenewalQEC/RateInterior.lean). The [binary dual](../../lean/RenewalQEC/ConflictDual.lean) is also formalized. The [calibration and geometry proofs](../../lean/CALIBRATION_AND_GEOMETRY.md) cover the finite-list classification, G1–G3 and the independent calibration budgets. Lean verifies the physical block construction, posterior coupling, path counts, transfer bounds and [all six line signs and their consequences](../../lean/RenewalQEC/GTiltResult.lean). The independent integer witnesses use one-sided inequalities and can differ from the grids here. The floating-point enclosures in these scripts still rely on the stated arithmetic model.
