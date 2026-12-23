# Temporal noise memory and calibration

The six vector figures below accompany the manuscript revision on spatial evidence, recurrence uncertainty and calibration. The [archived preprint](../renewal_qec_manuscript.pdf) and its [figure inventory](../../figures/README.md) keep their original artwork and checksums.

| Figure | Comparison | Main inputs |
| --- | --- | --- |
| [1](figures/fig1_witness.pdf) | Relative loss at low fault rates and an illustrative reversal | General theory and exact three-round probabilities |
| [2](figures/fig2_general_theory.pdf) | Burst duration, readout, spatial correlations and circuit noise | [Burst sweep](../../results/burst_results.csv), noisy and correlated theory, spatial mechanism transition and circuit robustness |
| [3](figures/fig3_memory_hierarchy.pdf) | Growth of spatial evidence versus the cost of truncating memory | [Theorem 3 tables](../../results/theorem3), truncation risks and memory hierarchy |
| [4](figures/fig4_scaling_phase_diagram.pdf) | Suppression over finite code sizes | Scaling phase diagram and threshold validation |
| [5](figures/fig5_decision_calibration.pdf) | Calibration at fixed logical tolerance | Adaptive repetition and surface-code experiments |
| [6](figures/fig6_experimental_hardware.pdf) | Temporal order, measurement architecture and edge selection | Nested cross-hardware, Rigetti reset, readout perturbation, geometry selection and [five-round IBM transfer](../../results/ibm_transfer/ibm_transfer.json) |

## Regeneration

Run these commands from the repository root with the plotting dependencies installed. The archived CSV uses decimal formatting after exact arithmetic.

    python experiments/burst_control.py > results/burst_results.csv
    python experiments/burst_control.py --witness
    python scripts/make_main_figures.py --revised
    python -m unittest discover -s tests -p test_burst_control.py
    python -m unittest discover -s tests -p test_theorem3_figures.py

The output directory is figures_reproduced/revised. The script reads the stored experiment outputs and regenerates the artwork independently of these PDFs. Figure 4 uses vector quadrilaterals for the categorical grid. Use the supplementary figure driver with the same revision flag for the companion figures.

## Interpretation of Figure 2(b)

The two hidden Markov chains have stationary fault probability p and immediate conditional return a. They emit faults only in the active state. Persistence probabilities 0.5 and 0.9 give mean active periods of 2 and 10 rounds. Both stationary two-round distributions coincide. A common randomized decoder sees that distribution and one full syndrome record on three independent sites with ideal checks. The rates and return probabilities are illustrative. No device parameters were fitted. Section A.8 of the supplement gives the model and the low-rate expansion.

The [enumerator](../../experiments/burst_control.py) checks the two-round laws and the return probabilities exactly. Its minimax solution includes a matching dual bound. The [cross-check](../../tests/test_burst_control.py) independently sums hidden-state paths and solves a linear program at all 36 finite-rate points. The remaining 12 rows use the analytic limit. Columns oracle_A_over_p2 and oracle_B_over_p2 contain risks divided by p squared or their limiting coefficients. The last column is relative excess in percent. The optional flag --exact outputs fractions.

At p = 0.001 and a = 0.45 the three-round and six-round excesses are 4.141% and 1.845%. At a = 0.09 the three-round excess vanishes. Panel 2(e) uses the dense pair sweep at p = 0.0001. Panel 2(f) uses the terminal surface circuit with all detectors.

## IBM cohorts in Figure 6

Panel (a) evaluates temporal order on nine confirmatory configurations. Panel (e) uses five previously studied configurations to assess which added edges to retain in the decoder. Its 96.7% is a ratio of mean gains over lag one. It measures neither accuracy equivalence nor savings in time.

Panel (f) evaluates the [fixed one-fifth budget](../../experiments/ibm_transfer.md) on all 53 five-round jobs at distances 7, 9 and 11. Positive differences favor the full graph. Whiskers are paired job-bootstrap intervals. Fez has only two jobs at each distance, shown as open circles. The diamonds summarize equal weighting of configurations and pooling of chain decisions. All nine configurations differ from those in panels (a) and (e).

To reproduce only this figure, run `python scripts/make_main_figures.py --revised --figures 6`. The [job counts](../../results/ibm_transfer/jobs.csv) and [derived tables](../../results/ibm_transfer) support the accompanying Supplementary Table S15. The original Rigetti and Google budget curves are in Supplementary Figure S13c.
