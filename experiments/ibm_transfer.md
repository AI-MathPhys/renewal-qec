# IBM transfer test at a fixed 20% edge budget

On 53 five-round IBM jobs the sparse decoder retained 2,485 of 12,448 candidate temporal edges (19.96%). Giving each of nine configurations equal weight, mean logical error was 0.6393% for the sparse graph and 0.6416% for the full graph. The [analysis plan](https://github.com/AI-MathPhys/renewal-qec/blob/c9cc6d6815aad75639cb08d114dbef035c94827d/experiments/ibm_transfer.md) specified the cohort, selection procedure and primary comparison before this run. The study measures transfer within a single archive. It set no equivalence or noninferiority margin.

## Cohort and procedure

The [pinned index](https://github.com/Samuelstein1224/calibration-conditioned-decoding/blob/bbabf3158735d1a91f51a5573a34889446dcb0f7/experiment_data/index.csv) identifies all five-round jobs at distances 7, 9 and 11 on Kingston (7, 7, 9 jobs), Pittsburgh (8, 7, 9) and Fez (2, 2, 2). The sample spans both bases, both logical states and 262 parallel chains across jobs. The five budget sweeps and the nine temporal-order tests used separate device, distance and round combinations. The archive anonymizes job identities.

For each job and chain, [the decoder](ibm_transfer.py) preserves the order of entries within each prepared state and the 40/20/40 split from [experiment 24](24_hardware_geometry_selection.py). It fits the [lag-one graph](14_cross_hardware_benchmark.py) and same-site lag-two and lag-three candidates of fitted probability above 0.002 on the first partition. It ranks candidates by the fraction of validation decisions changed by removing that edge from the full graph. This uses up to 4,000 validation records, capped at 2,500 at distances 9 and 11. The highest scores are retained using NumPy ordering and rounding 20% to the nearest integer per chain, keeping at least one candidate when available. The test labels do not enter ranking. Controls use fitted probability and ten uniformly random subsets of the same size. Every decoder retains the lag-one graph.

## Results and interpretation

| Mean logical error | Earlier five configurations | Five-round transfer, nine configurations | Transfer, pooled decisions |
| --- | ---: | ---: | ---: |
| Lag one | 1.8848% | 0.7169% | 0.6511% |
| Full extension | 1.4037% | 0.6416% | 0.5203% |
| Decision sensitivity, 20% | 1.4195% | 0.6393% | 0.5387% |
| Fitted probability, 20% | 1.5225% | 0.6596% | 0.5512% |
| Random selection, 20% | 1.6316% | 0.6674% | 0.5740% |

The primary estimate of sparse minus full logical error is −0.00227 percentage points. Pruning reduced errors on 23 jobs, tied on 4 and increased errors on 26. Within each configuration the paired bootstrap resamples entire jobs 10,000 times, keeping parallel chains and methods together. Pointwise 95% percentile intervals are reported where at least three jobs are available. Fez has one X and one Z job per distance. The six individual gaps are given in [jobs.csv](../results/ibm_transfer/jobs.csv).

The ratio of mean gains over lag one was 103.0%, compared with 96.7% in the five budget-sweep configurations. Full augmentation increased error at all three Fez distances. Fez supplies one-third of the primary weight and 5.1% of test decisions. Pooling all 1,091,432 chain decisions from 235,978 physical executions gives 7,106 baseline, 5,679 full and 5,879 sparse errors. Under this weighting the sparse decoder retained 86.0% of the reduction, compared with 94.7% in the five budget-sweep configurations. The pooled estimate for that cohort combines the archived [rates](../results/hardware_geometry_selection.json) with [matching test denominators](../results/nested_cross_hardware.json) from the same split.

In an exploratory comparison restricted to Kingston and Pittsburgh, sparse minus full error averaged +0.0202 points (95% interval +0.0083 to +0.0412), retaining 84.8% of the mean gain. This bootstrap resamples jobs independently within each of the six configurations, then averages the six rates equally in every replicate. Intervals are conditional on the sampled configurations. Pooling and subset comparisons are secondary. The budget measures the number of added edges. No runtime or calibration-shot savings were measured.

## Reproduction

From the repository root, the following commands rebuild [configurations.csv](../results/ibm_transfer/configurations.csv), [summary.json](../results/ibm_transfer/summary.json) and [exploratory_six_intervals.json](../results/ibm_transfer/exploratory_six_intervals.json) using only NumPy, the saved [transfer output](../results/ibm_transfer/ibm_transfer.json), [job counts](../results/ibm_transfer/jobs.csv) and the budget-sweep results. The transfer output uses the key `shots` for held-out chain decisions. The CSV files distinguish circuit executions from chain decisions. A negative gap favors pruning. Gain ratios are omitted when the full graph does not improve on lag one.

```sh
python experiments/summarize_ibm_transfer.py --out-dir reproduced/ibm_transfer
python -m unittest discover -s tests -p test_ibm_transfer.py
python scripts/make_main_figures.py --figures 6
```

For a complete rerun, use the pinned index with original CRLF line endings and extract the three device archives from [Samuel Stein, Zenodo 20768087](https://doi.org/10.5281/zenodo.20768087) under a common directory containing the three `ibm_*` directories. The numerical run used Python 3.12.16, NumPy 2.2.6, SciPy 1.18.1, Stim 1.16.0 and PyMatching 2.4.0. Seed 314159 supplies separate streams per configuration for controls and resampling. The original [frozen decoder](https://github.com/AI-MathPhys/renewal-qec/blob/c9cc6d6815aad75639cb08d114dbef035c94827d/experiments/ibm_transfer.py) and the per-job counts agree on all nine configurations. The CLI can export the job counts as CSV and rejects incomplete input.

```sh
mkdir -p reproduced/ibm_transfer
python experiments/ibm_transfer.py index.csv
python experiments/ibm_transfer.py index.csv --raw data/raw_external/ibm_20768087 \
    --jobs-csv reproduced/ibm_transfer/jobs.csv > reproduced/ibm_transfer/ibm_transfer.json
python experiments/summarize_ibm_transfer.py --input-dir reproduced/ibm_transfer \
    --out-dir reproduced/ibm_transfer
```
