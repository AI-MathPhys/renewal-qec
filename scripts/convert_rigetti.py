"""Convert the two Zenodo 15364358 stability-8 HDF5 files to experiment NPZs."""
import argparse
from collections import Counter
import json
from pathlib import Path

import h5py
import numpy as np

from fetch_hardware import ROOT, inventory, verify


def ordered(group, order):
    # A qubit's columns are consecutive occurrences, including any terminal read.
    counts = Counter(order)
    if set(group) != set(counts):
        raise ValueError("Measured qubits disagree with the acquisition schedule")
    out = None
    for key, count in counts.items():
        a = group[key][()]
        if a.ndim != 2 or a.shape[1] != count:
            raise ValueError(f"Unexpected measurement shape for qubit {key}: {a.shape}")
        if out is None:
            out = np.empty((len(a), len(order)), dtype=a.dtype)
        if len(a) != len(out) or a.dtype != out.dtype:
            raise ValueError("Inconsistent shots or data types")
        out[:, [i for i, q in enumerate(order) if q == key]] = a
    return out


def convert(raw, dest):
    dest.mkdir(parents=True, exist_ok=True)
    for arm in ("with_resets", "without_resets"):
        key = f"stability_8_{arm}_raw_data.h5"
        verify(raw / key, inventory()[key])
        with h5py.File(raw / key, "r") as source:
            for name, circuit in source.items():
                if not name.startswith("circuit_"):
                    continue
                result = circuit["result"]
                attrs = result.attrs
                schedule = json.loads(attrs["measured_qubits"])
                order = [str(q) for row in schedule for q in row]
                hard = ordered(result["hard_measurements"], order)
                soft = ordered(result["soft_measurements"], order)
                if hard.shape != soft.shape or bool(attrs["use_resets"]) != (arm == "with_resets"):
                    raise ValueError(f"Inconsistent data for {arm} {name}")
                stim = circuit["stim_circuits/stim_circuit_0"].asstr()[()]
                target = dest / f"{arm}_{name}.npz"
                np.savez(target, hard=hard, soft_re=soft.real, soft_im=soft.imag,
                         stim_circuit=stim, rounds=int(attrs["rounds"]),
                         use_resets=bool(attrs["use_resets"]))
                print(target.name, hard.shape, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--raw", type=Path, default=ROOT / "data/downloads")
    parser.add_argument("--out", type=Path,
                        default=ROOT / "data/raw_external/rigetti_15364358/extracted_npz")
    args = parser.parse_args()
    convert(args.raw, args.out)
