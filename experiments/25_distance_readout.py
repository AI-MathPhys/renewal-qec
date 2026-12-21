"""Reproduce the exhaustive detector-record comparison in Section B.5 (Table S2)."""
from argparse import ArgumentParser
from fractions import Fraction as F
import json
from pathlib import Path

from renewal_qec.circuit_exact import extract_stim_circuit_spec
from renewal_qec.distance_readout import compare


def run():
    results = []
    for task, distances in (("repetition_code:memory", [3, 5, 7]),
                            ("surface_code:rotated_memory_z", [3])):
        for d in distances:
            for noise, base in [("ideal", F(0)), ("readout", F(1, 500)),
                                ("readout", F(1, 50)), ("circuit", F(1, 500))]:
                scale = int(noise == "circuit")
                spec = extract_stim_circuit_spec(
                    task, d, 2, "terminal_K", "all", gate_scale=scale, meas_scale=1,
                    reset_scale=scale, term_data_scale=scale)
                row = dict(task=task, d=d, noise=noise, rate=float(base),
                           records=2**spec["m_bits"], **compare(spec, F(3, 100), base))
                print(task, d, noise, float(base),
                      *[round(row[h][key+"_excess"]*100, 5) for h in "AB"
                        for key in ("markov", "select", "mixture")], flush=True)
                results.append(row)
    return dict(K=2, p=.03, v_A=.03, v_B=.75, v_markov="3/97",
                option="terminal_K", detectors="all", results=results)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=Path(__file__).resolve().parents[1]
                        / "results/distance_readout.json")
    args = parser.parse_args()
    args.out.write_text(json.dumps(run(), indent=2, allow_nan=False)+"\n", encoding="utf-8")
