# Finite-distance and calibration experiments

[Tables and standalone figures](../../results/theorem3) · [Exact boundary orbits](../transition/finite.py) · [Exact small-distance calibration](../transition/calibration.py)

The [plotting commands](../../REPRODUCIBILITY.md#figures-and-tables) use these inputs for Figure 3 and Supplementary Figure S5. The IBM sharing experiment appears in Figure 3e–f. Figure S7 combines the exact distance-three comparison with the surface-code distance sweeps. The standalone plots below show additional diagnostics.

Throughout the ideal repetition experiments, the horizon is three, K = 2 and p = 0.03. The reported **relative excess** is the minimum over randomized decoders of the worst-case ratio of logical risk to the law-specific oracle risk, minus one. A value of 0.1 in a CSV means 10% excess. The IBM experiment uses empirical error counts and **absolute** differences in rates.

## What changes when the decoder must cover an interval?

![Minimax comparisons and calibration budgets](../../results/theorem3/scaling.png)

[Editable SVG](../../results/theorem3/scaling.svg) · [Pairs](../../results/theorem3/pairs.csv) · [Nested lists](../../results/theorem3/lists.csv) · [Interval search](../../results/theorem3/interval.csv)

| Distance | Endpoints {0.03, 0.75} | Whole interval | [cutoff, 0.75] | Fixed cutoff decoder on [cutoff, 0.75] |
|---:|---:|---:|---:|---:|
| 15 | 2.222% | 18.57% | 7.33% | 36.68% |
| 31 | 0.0584% | 20.49% | 9.06% | 24.69% |
| 63 | 0.0000333% | 27.23% | 6.32% | 13.83% |
| 127 | 1.53 × 10⁻¹¹% | 36.51% | 3.38% | 7.16% |

At distance 15 even the pair {0.03, 0.36} gives 18.566% excess. The pair {0.03, 0.10} gives 0.560%. The adjacent-calibrated Markov rule uses recurrence 0.03/0.97 and incurs 2.859 times the oracle risk at 0.75. The cutoff is approximately 0.11034792. A finite set of endpoints misses the difficult interior alternatives.

[interval.py](interval.py) groups equivalent syndromes by the sizes of the two boundary groups and their minority counts. For each orbit the signed difference in class masses, multiplied by multiplicity and divided by oracle risk, gives a margin m. Choosing the first class with probability x costs max(m,0)(1−x) + max(−m,0)x. Interior records contribute to oracle risk but have common optimal decisions. For two laws only opposing signs matter. For absolute conflicting margins a,b the prior dual maximizes the sum of min(t a, (1−t)b). The sorted breakpoint algorithm in [common.py](common.py) agrees with 27 exact rational calculations. The table stores rounded exact values and, through distance 15, the fractions.

The list experiment uses 2, 3, 5, 9, 17, 33 and 65 equally spaced laws. For intervals, begin with 21 laws, solve the finite linear program with HiGHS, add a worst candidate and repeat. Scale columns and omit columns of maximum magnitude at most 1e−13 from the optimization. Re-evaluate the finite prior directly with both signed parts of the margins. Search for the largest loss of the resulting rule on 801 and 1,601 points, polishing local maxima by bounded search. The largest observed difference between this search and the finite prior value was below 1.8 × 10⁻⁷ in fractional units. **This is numerical separation.** The sampled maximum in `scanned_upper` can miss unsampled extrema. Neither floating-point arithmetic nor global optimization has been certified. The figure uses the finer scan.

## How much does a calibration record buy?

[Budgets](../../results/theorem3/budgets.csv) · [Second calculation](../../results/theorem3/budget_check.csv) · [Implementation](budgets.py)

Each extra record has the same width and horizon as the deployment record and is independent conditional on the same law. The fixed pair is {0.03, 0.10}. The moving alternatives are 0.065 ± 0.035 √(255/d). At 255 the two experiments coincide.

| Distance | Fixed, one extra | Fixed, two extra | Moving, two extra |
|---:|---:|---:|---:|
| 255 | 51.1% | 45.6% | 45.6% |
| 1,023 | 115.6% | 79.7% | 32.8% |
| 4,095 | 205.6% | 49.7% | 31.8% |
| 8,191 | 339.5% | 19.9% | 31.5% |
| 16,383 | 918.8% | 3.145% | 31.7% |

The fixed-pair penalty first rises and then falls with two extra records. The moving pair still incurs about 32% excess at the largest distances tested. Each exact two-law value lower-bounds the interval problem containing the pair. These numerical estimates illustrate finite-distance behavior and do not establish a limit. Absolute oracle risks are extremely small. The CSV stores their natural logarithms.

### Numerical method and checks

Deployment always uses syndromes. Evaluate log orbit weights with a common exponential scale removed. Center the majority count near d/2 and minority counts near d√c/(2(√a+√c)), where a = 0.91 + 0.03v and c = 0.03v. Use count windows of width 9 and 12 in the units specified by `deployment`. Calibration uses the independently sampled site words, grouping equal likelihood ratios. The next section bounds the cost of replacing calibration syndromes.

For conflict masses A and B, put z = log(A/B) and s = log(t/(1−t)). The dual integrand is √(AB) exp(−|z+s|/2)/(2 cosh(s/2)). Thus we can convolve centered site log ratios under geometric-mean weights, using an FFT, and search s in [−16,16]. Linear deposition steps are 0.0004 and 0.0002, half-periods 240 and 300. The figure uses width 12. Changing all three settings moved the reported excess by less than 0.00075 percentage points.

[validate_budgets.py](validate_budgets.py) uses width 10 and a different calibration calculation. It evaluates the site characteristic function directly, uses the analytic Laplace kernel transform with triangular smoothing, rounds deployment log ratios to a 0.000125 mesh and searches all grid odds in the same range. Across the five tabulated distances and both pairs the maximum discrepancy was 0.000312 percentage points. Both methods share the deployment formulas. Count truncation, finite log ranges, Fourier aliasing and rounding remain numerical errors. [Tests](test_numerics.py) also compare against exact syndrome calibration at distances 7 through 15. Use the [exact table](../transition/calibration.csv) for small distances.

### Cost of substituting full words for calibration syndromes

Here is a uniform bound for these **two-law** comparisons. It applies to exact probabilities before numerical approximation. For odd d ≥ 255 and at most two extra records, the minimax relative excess with calibration syndromes exceeds that with full calibration words by at most

$$34(d+1)(0.85)^d < 10^{-14}.$$

**Proof.** In increment coordinates the words 0, 1, 2, 4, 5 have probabilities a, b, p, b, c, with b = 0.03(1−v) and v in [0.03,0.10]. Adjacent syndromes determine the words up to a common XOR shift because temporal accumulation is invertible. Lift each calibration record by making its modal symbol zero, with fixed tie breaking. The lift succeeds whenever zeros form a strict majority. A binomial Chernoff bound and a union bound give failure probability at most 2(2√(a(1−a)))^d ≤ 2(0.57)^d.

Write R for a deployment oracle risk. Pair histories consisting only of symbols 0 and 1 by the common shift 1, retaining the two central counts. They give identical syndromes and opposite labels. The central binomial coefficient is at least 2^d/(d+1), so

$R \ge (2\sqrt{ab})^d \sqrt{b/a}/(d+1) \ge 0.17(0.313)^d/(d+1).$

For an upper bound expand the two class sums at each syndrome and use min(x,y) ≤ √(xy). Each ordered opposite-label history pair differs by one of four odd-parity shifts. The one-site overlaps for shifts 1, 4, 2 and 7 are respectively 2√b(√a+√c), the same, 2√(ap) and 2√(pc). Each is at most 0.345. Hence R ≤ 4(0.345)^d.

For either ordered pair of site laws P,Q, summing the five probabilities gives Σ P⁴/Q³ ≤ 1.14 by the endpoint bounds in the test. Under P, the probability of a deployment error by the Q oracle is at most 1.14^(d/4) times the Q oracle risk to power 3/4 by Hölder on the product law. Choose a full-calibration minimax rule that follows both oracles whenever they agree, with a fixed convention for ties and impossible calibration inputs. On disagreement the cost of switching its decision under P is at most the P probability of error by the Q oracle on those syndromes. A bad calibration lift is independent of deployment under each law. Multiplying these bounds and dividing by the lower bound on R yields the claimed result, since

$0.57 \times 1.14^{1/4} \times 0.345^{3/4}/0.313 < 0.85.$

Revealing full words can only help. The rational inequalities and the bound at 255 are checked in `test_lift_constants`. The bound decreases thereafter. The CSV field `lift_log10_proxy` is a separate diagnostic based on retained conflict masses only.

## Can companion chains improve logical decisions?

![Paired controlled intervention on archived IBM records](../../results/theorem3/companions.png)

[Editable SVG](../../results/theorem3/companions.svg) · [Paired estimates](../../results/theorem3/ibm_paired.csv) · [By device and distance](../../results/theorem3/ibm_summary.csv) · [Counts per target](../../results/theorem3/ibm_targets.csv) · [Background fits](../../results/theorem3/ibm_fits.csv)

[ibm.py](ibm.py) applies a **controlled synthetic intervention on archived hardware observations**. It tests whether information about a deliberately shared temporal law helps on real measurement backgrounds. No new device jobs were submitted. The intervention cannot establish that natural IBM faults follow a renewal law.

The [public archive](https://zenodo.org/records/20768087) supplied 58 three-round jobs on Kingston and Pittsburgh at distances 5, 7, 9 and 11, with 332 target chains and 1,839,104 held-out target evaluations. For each prepared state the first half of the shots fits a background per chain, and the second half receives the intervention. The fitted model uses adjacent detector sign moments to estimate three check flip rates and four data increment rates with clipping. It ignores background correlations. The original observations retain them.

A fair coin selects recurrence 0.03 or 0.75 per shot and target. XOR the injected cumulative changes into all affected checks and the final data parity and update the logical label consistently. For a given target, reuse the same observations and random uniforms in both arms. For companions, reuse site uniforms but assign either the target law or their own independent coins. Take companions in cyclic order of sorted register names. This order has no physical proximity interpretation. Every chain serves as a target. Seed 817136 is combined with device index, distance and job ID.

All four rules use the same 16-state chain transfer for the fitted background. The Markov rule uses 0.03/0.97, the target-only rule mixes both laws equally before conditioning on the target, and the spatial rule updates the mixture by multiplying companion syndrome likelihoods. It assumes sharing in both arms. The independent arm therefore tests inappropriate pooling. The law-aware reference knows the injected law but still fits the background.

Compare zero through three companions on exactly the same 48 jobs with at least four chains, 311 targets and 1,679,360 evaluations. Larger companion counts through ten appear in the all-available summary with changing cohorts. The balanced comparison gives the following counts.

| Decoder | Shared errors | Independent errors |
|---|---:|---:|
| Markov | 22,451 | 22,451 |
| Target only | 20,627 | 20,627 |
| Three companions | 20,533 | 20,664 |
| Known injection law | 20,283 | 20,283 |

With sharing, three companions corrected 553 target-only failures and introduced 459. The net reduction was positive in all eight device-distance groups. The pooled reduction was **5.60 per 100,000** (95% interval 2.71 to 8.64), versus **−2.20** (−5.50 to 1.05) with independent laws. The paired difference was **7.80** (5.08 to 10.71). Law identification rose from 59.01% to 69.58% with sharing. The absolute logical gain is small. At one and two companions the shared gain intervals include zero.

The bars are pointwise percentile intervals from 5,000 paired resamples of whole jobs within device × distance, recomputing shot-weighted rates each time. Targets reuse shots. These intervals describe job variation for one injection seed and do not cover additional randomizations, device populations or multiple comparisons. Per-target decoder columns count errors. In the summary they give rates. `law_correct` counts correct identifications or gives their fraction.

## Noisy readout and spatial extent

[readout.py](readout.py) enumerates all observations of a repetition chain in blocks by forward transfer. Independent flips affect the first two cumulative checks at rate q and terminal data at r = 0.008. The last check is the parity of measured data. The target is the first measured error bit. For {0.03, 0.50} at distance 9 the [16,777,216 records per setting](../../results/theorem3/readout.csv) yield 12.48%, 13.34% and 9.73% relative excess for q = 0.001, 0.002 and 0.008 respectively. The short-chain ordering cannot diagnose the asymptotic transition.

[surface.py](surface.py) uses the rotated square geometry of Sections D.3–6. The central column has p = 0.03 and other sites have p = 0.005. The recurrence is 0.03 everywhere under A. Under B a centered strip takes recurrence 0.30, 0.50 or 0.75. Terminal flips have rate 0.008. Two separate questions are measured.

* [Logical risk](../../results/theorem3/surface_logical.csv) uses XOR convolution of all site distributions and check noise, with the measured top-row parity as label. At distance 3 with q = 0.008 and alternative 0.75, widening from one column to the full patch lowers equal-prior law error from 44.67% to 42.99% but raises relative minimax excess from 11.18% to 14.69%. Rows marked rounds = 1 retain only the terminal projection of the same three-round histories at distances 3 and 5. There q is unused.
* [Law identification](../../results/theorem3/surface_strip.csv) covers distances 5 through 1,023. Use disjoint four-site terminal checks at even interfaces, taking the pair containing the center and all other full pairs inside the strip. Compute equal-prior testing error from two independent binomial counts with different success rates. At distance 127 and alternative 0.75, error drops from 23.85% for one column to 0.0713% for the whole patch. This is a restricted observation experiment. It does not measure growing-distance logical risk or locate an asymptotic transition.

All exhaustive probability sums here use binary64 unless explicitly identified as rational.

## Reproduce

From this directory in a fresh Python environment, with assertions enabled, run the following. The recorded environment used Python 3.13.12. Set OPENBLAS_NUM_THREADS and OMP_NUM_THREADS to 1 to limit thread overhead. The scripts overwrite their own output tables in the results directory.

```sh
python -m pip install -e ../..
python -m pip install numpy==2.4.3 scipy==1.17.1 pandas==3.0.1 matplotlib==3.10.8
python interval.py
python budgets.py
python validate_budgets.py
python readout.py
python surface.py
```

To repeat the intervention, download the two original archives into a separate directory. The script checks the archive MD5 values against the pinned source metadata and streams the JSON inputs. Only derived tables are distributed here.

```sh
mkdir archives
curl -fL https://zenodo.org/records/20768087/files/ibm_kingston.tar.gz -o archives/ibm_kingston.tar.gz
curl -fL https://zenodo.org/records/20768087/files/ibm_pittsburgh.tar.gz -o archives/ibm_pittsburgh.tar.gz
python ibm.py archives
```

The following commands work directly with the committed tables, without the archives.

```sh
python -m unittest -v test_numerics
python plot.py
```
