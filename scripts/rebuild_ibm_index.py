"""Reconstruct the pinned IBM job index from the three original device archives."""
import argparse
import csv
import json
from pathlib import Path, PurePosixPath
import tarfile

from fetch_hardware import ROOT, inventory, verify


def jobs(raw):
    for key, item in inventory().items():
        if not key.endswith(".tar.gz"):
            continue
        verify(raw / key, item)
        with tarfile.open(raw / key) as archive:
            for member in archive:
                path = PurePosixPath(member.name)
                if path.name != "bitstrings.json" or not member.isfile():
                    continue
                if len(path.parts) != 4 or not path.parts[1].startswith("d") or "_r" not in path.parts[1]:
                    continue
                entries = json.load(archive.extractfile(member))
                meta = entries[0]["metadata"]
                regs = entries[0]["per_shot_cregs"]
                states = sorted({str(entry["metadata"].get("logical_state","")) for entry in entries})
                yield (str(path.parent), path.parts[0], *path.parts[1][1:].split("_r"),
                       meta.get("basis",""), ";".join(states), sum(k.startswith("c_data_") for k in regs),
                       len(next(iter(regs.values()))))


def rebuild(raw, out):
    rows = sorted(jobs(raw))
    with out.open("w", newline="", encoding="utf-8") as f:
        writer = csv.writer(f)
        writer.writerow("path backend d rounds basis logical_states n_chains shots".split())
        writer.writerows(rows)
    verify(out, inventory()["index.csv"])
    print(f"Verified index with {len(rows)} jobs")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--raw", type=Path, default=ROOT / "data/downloads")
    parser.add_argument("--out", type=Path, default=Path("index.csv"))
    args = parser.parse_args()
    rebuild(args.raw, args.out)
