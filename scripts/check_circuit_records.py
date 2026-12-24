"""Tie the original circuit records to the processed batches used by experiment 07."""
import argparse
import hashlib
import io
import json
from pathlib import Path
from zipfile import ZipFile

import numpy as np


def check(archive, data):
    base = "replay/results/structural_scaling_v29"
    with ZipFile(archive) as z:
        checks = {name: digest for digest, name in (line.split("  ", 1) for line in
                  z.read("REPLAY_SHA256SUMS.txt").decode().splitlines())}
        if (len(z.namelist()) != len(checks) + 1 or
                set(z.namelist()) != set(checks) | {"REPLAY_SHA256SUMS.txt"}):
            raise ValueError("Unexpected replay archive members")
        for name, expected in checks.items():
            if hashlib.sha256(z.read(name)).hexdigest() != expected:
                raise ValueError(name)

        def read(path):
            return z.read(base + "/" + path)

        def sealed(path):
            seal = json.loads(read(path + "/complete.json"))["sha256"]
            contents = {}
            for key, digest in seal.items():
                blob = read(path + "/" + key)
                if hashlib.sha256(blob).hexdigest() != digest:
                    raise ValueError(f"Changed {path}/{key}")
                contents[key] = blob
            return contents

        summary = json.loads((data / "scaling_summary/scaling_analysis.json").read_bytes())
        original = read("analysis.json")
        if hashlib.sha256(original).hexdigest() not in summary.pop("_archive_sha256").values():
            raise ValueError("Analysis digest mismatch")
        full = json.loads(original)
        jobs = full.pop("jobs")
        if full != summary or len(jobs) != 360:
            raise ValueError("Analysis mismatch")
        expanded = {p.relative_to(data / "expanded_replay").as_posix(): p
                    for p in (data / "expanded_replay").glob("*/*.npz")}
        matched = {p.name: p for p in (data / "circuit_replay/batches").glob("*.npz")}
        if len(expanded) != 760 or len(matched) != 80:
            raise ValueError("Incomplete replay")
        for batch in range(120):
            for kind in ("independent", "shared"):
                sealed(f"calibration_{kind}_r{batch:03d}")
        records = 0
        for job, entry in jobs.items():
            batch, d = map(int, job.split(":"))
            for key, counts in entry["cells"].items():
                coupling, basis, profile = key.split("_", 2)
                path = f"batch_{batch:03d}_d{d:02d}/cell_{coupling}_{basis}/{profile}"
                blobs = sealed(path)
                source = hashlib.sha256(blobs["samples.npz"]).hexdigest()
                with np.load(io.BytesIO(blobs["samples.npz"])) as samples:
                    truth = samples["logical_truth"].reshape(64)
                with np.load(io.BytesIO(blobs["predictions.npz"])) as preds:
                    ren = preds["renewal__completed"] != truth
                    hmm = preds["hmm__completed"] != truth
                    fb = preds["fallback"] != truth
                observed = dict(n=len(truth), renewal_errors=int(ren.sum()), hmm_errors=int(hmm.sum()),
                                benefit=int((~ren & hmm).sum()), harm=int((ren & ~hmm).sum()),
                                both_errors=int((ren & hmm).sum()), correlated_errors=int(fb.sum()))
                if observed != counts:
                    raise ValueError(f"Counts differ at {job} {key}")
                records += len(truth)
                name = f"d{d:02d}_{key}/b{batch:03d}.npz"
                if name in expanded:
                    with np.load(expanded.pop(name)) as result:
                        if str(result["source_sha"]) != source:
                            raise ValueError(name)
                        np.testing.assert_array_equal(ren, result["old_ren_err"])
                        np.testing.assert_array_equal(hmm, result["old_hmm_err"])
                        np.testing.assert_array_equal(fb, result["fallback_err"])
                name = f"b{batch:03d}_d{d:02d}.npz"
                if key == "shared_x_matched" and name in matched:
                    if matched.pop(name).read_bytes() != z.read("replay/results/memory_v31/circuit/" + name):
                        raise ValueError(name)
        if expanded or matched or records != 276480:
            raise ValueError("Unaccounted replay records")
        print(f"Checked 240 fits, {records:,} test records, 760 expanded and 80 matched batches.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--data", type=Path, default=Path("data"))
    args = parser.parse_args()
    check(args.archive, args.data)
