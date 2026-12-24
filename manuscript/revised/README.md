# Temporal memory and the information required for optimal quantum error correction

These vector figures accompany the revised manuscript. The [archived paper](../renewal_qec_manuscript.pdf) and its [figure gallery](../../figures/README.md) remain tied to LaTeX commit `1f51a05`. Use `--revised` for this edition. Omitting the flag reproduces the archived layouts.

| Figure | What to read | Inputs |
| --- | --- | --- |
| [2](figures/fig2_general_theory.pdf) | Panel b compares the best common rule with a first-order Markov rule matched to the shared two-round distribution. The two rules receive the same complete deployment record. | [Exact burst comparison](../../results/burst_comparison.csv) |
| [3](figures/fig3_memory_hierarchy.pdf) | Panels a–d show the recurrence cutoff, uniform risk and temporal truncation. Panels e–f vary the sharing of a synthetic recurrence law on recorded IBM backgrounds. These panels replace the former standalone S16. | [Theorem 3 inputs](../../results/theorem3/) |
| [5](figures/fig5_decision_calibration.pdf) | The print layout from the preceding draft carries forward unchanged. | [Repetition](../../results/adaptive_repetition.json) and [risk matrices](../../results/risk_matrix_and_info_bounds.json) |
| [6](figures/fig6_experimental_hardware.pdf) | Panel f compares decision sensitivity, fitted probability and random selection under the same edge budget, alongside the full graph. | [IBM job counts](../../results/ibm_transfer/jobs.csv) and [protocol](../../experiments/ibm_transfer.md) |
| [S7](figures/figS6_exact_bayes_validation.pdf) | Exact validation and the four surface-code comparisons previously in Figure 3e–h. The TeX source retains the historical filename `figS6_exact_bayes_validation.pdf`. | [Validation](../../results/exact_bayes_d3_validation.json) and [distance sweeps](../../results/memory_hierarchy_summary.json) |

Figures [1](../../figures/fig1_witness.pdf) and [4](../../figures/fig4_scaling_phase_diagram.pdf) are unchanged.

## Reproduce the draft figures

Follow the [installation instructions](../../REPRODUCIBILITY.md#installation) and run these commands at the repository root.

```sh
python scripts/make_main_figures.py --revised
python scripts/make_supplementary_figures.py --revised --figures S7
```

The output directory is `figures_reproduced/revised/`. Add `--out-dir <path>` to choose another directory. Without a figure selection the revised supplementary command draws S1 through S15. To obtain the original standalone companion-chain plot with the TeX filename, request `--revised --figures S16` explicitly.

## Check the comparisons

```sh
python experiments/burst_control.py --comparison > comparison.csv
cmp comparison.csv results/burst_comparison.csv
python -m unittest discover -s tests -p 'test_burst_control.py'
python -m unittest discover -s tests -p 'test_theorem3_figures.py'
python -m unittest discover -s tests -p 'test_ibm_panel.py'
```

At fault rate 0.001 and immediate return probability 0.45, extending the record from three rounds to six reduces worst-case relative excess for the best common rule from 4.14% to 1.84%. For the matched Markov decoder it increases from 8.46% to 27.52%. Each loss uses the oracle for the corresponding law as its denominator. The [calculation](../../experiments/burst_control.py) enumerates both laws for all twelve conditions. The [tests](../../tests/test_burst_control.py) check the risks independently.

The spatial intervention in Figure 3 uses synthetic faults on 48 archived jobs. The comparison in Figure 6f uses unmodified records from 53 five-round jobs. At the same budget the decision-based ranking has lower mean logical error than the probability and random rankings under both weighting conventions. Against the full graph, the sparse graph has slightly lower error with equal configuration weights and higher error when pooling all decisions. The protocol specified no equivalence margin.
