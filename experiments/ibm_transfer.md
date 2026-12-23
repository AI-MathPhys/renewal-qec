# Prospective IBM transfer check at a fixed 20% edge budget

This is an analysis plan for archived observations. Only the metadata inventory has been run on study data. No preregistration, independent replication, performance gain or equivalence claim follows from it.

## Cohort

The [pinned experiment index](https://github.com/Samuelstein1224/calibration-conditioned-decoding/blob/bbabf3158735d1a91f51a5573a34889446dcb0f7/experiment_data/index.csv) contains 53 five-round jobs at distances 7, 9 and 11 on Kingston (7, 7, 9), Pittsburgh (8, 7, 9) and Fez (2, 2, 2), covering 262 parallel chains across jobs. Include every indexed job at these nine configurations, both bases and both logical states. Jobs are anonymized. Confirm the history of the selected records before describing their outcomes as unseen.

This selection excludes the following earlier analyses.

* All three devices at (distance, rounds) = (5,5), (7,7), (9,9), (11,11) in experiments 14 and 17, including the five budget sweeps in experiment 24.
* All three devices at (9,7), (11,7), (11,9) in the separate order-selection test in experiment 17.
* Kingston and Pittsburgh at (5,3), (7,3), (9,3), (11,3) in the synthetic intervention.

## Procedure and endpoints

Within each job and chain, preserve the chronological 40/20/40 split within each prepared state from [experiment 24](24_hardware_geometry_selection.py). Fit the [lag-one graph](14_cross_hardware_benchmark.py) and all same-site lag-two and lag-three candidates with fitted probability above 0.002 on the first partition. Rank candidates by the fraction of validation decisions that change upon removal from the full graph. Use at most the first 4,000 validation records (2,500 for distances 9 and 11), preserving the original entry order. Retain the largest scores using the same NumPy ordering and nearest-integer 20% count, with at least one edge if available. Report realized counts. No test labels enter ranking. Compare with fitted probability and ten uniform random selections at the same budget.

The primary contrast is the unweighted mean across nine configurations of sparse minus full logical error, in percentage points. Report all signs, per-configuration risks and the paired difference for each job. For each configuration with at least three jobs, resample whole jobs with replacement 10,000 times, preserving joint predictions across methods and parallel chains. Report pointwise percentile intervals conditional on the sampled configurations. For Fez report both individual job differences. The analysis estimates a difference and sets no noninferiority margin. Its scope is transfer within this archive.

## Execution

Save the pinned index with original CRLF line endings. Install the repository with circuit dependencies and extract [Stein's archives](https://doi.org/10.5281/zenodo.20768087) under a common directory containing the three `ibm_*` directories. Record the Git revision and the output of `python -m pip freeze` before running.

```sh
python experiments/ibm_transfer.py index.csv
python experiments/ibm_transfer.py index.csv --raw data/raw_external/ibm_20768087 > ibm_transfer.json
```

The first command reads only the index. The second requires all 53 raw jobs and fails on an incomplete cohort. Seed 314159 supplies separate random streams per configuration for controls and intervals.
