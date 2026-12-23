"""Fixed 20% temporal-edge transfer check on the r=5 cohort. See ibm_transfer.md."""
from __future__ import annotations

import argparse
import csv
import hashlib
import importlib.util
import itertools
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
INDEX_SHA256 = "b421c1f5a91038dc850010940564d282f933b3f80fbaef9b1beca8befb2bb47d"
EXPECTED = {"ibm_fez": (2, 2, 2), "ibm_kingston": (7, 7, 9), "ibm_pittsburgh": (8, 7, 9)}
MODELS = ("lag_one", "full", "loo20", "prob20", "random20")


def inventory(path):
    if hashlib.sha256(path.read_bytes()).hexdigest() != INDEX_SHA256:
        raise ValueError("Index differs from the pinned snapshot. Preserve the original CRLF bytes.")
    with path.open(newline="") as f:
        rows = list(csv.DictReader(f))
    configs = {}
    for dev, counts in EXPECTED.items():
        for d, expected in zip((7, 9, 11), counts):
            name = f"{dev}/d{d}_r5"
            jobs = [r for r in rows if r["backend"] == dev and int(r["d"]) == d and r["rounds"] == "5"]
            if len(jobs) != expected or {r["path"] for r in jobs} != {
                f"{name}/job_{i}" for i in range(1, expected + 1)
            }:
                raise ValueError(name)
            configs[name] = jobs
    return configs


def split(entries, dk, d):
    """Preserve the entry order and the within-state chronological split in experiment 24."""
    import numpy as np
    synkey = dk.replace("c_data_", "c_syndrome_")
    chunks = [[], [], []]
    for entry in entries:
        meta = entry["metadata"]
        if (int(meta["D"]), int(meta["n_syndrome_rounds"])) != (d, 5):
            raise ValueError("Job metadata mismatch")
        regs = entry["per_shot_cregs"]
        data = np.asarray(regs[dk], dtype=np.uint8)
        syn = np.asarray(regs[synkey], dtype=np.uint8).reshape(len(data), 5, d - 1)[:, ::-1, :]
        tail = syn[:, -1, :] ^ data[:, :-1] ^ data[:, 1:]
        det = np.concatenate([syn[:, :1], syn[:, 1:] ^ syn[:, :-1], tail[:, None, :]], axis=1)
        obs = data[:, 0] ^ int(meta["logical_state"])
        a, b = int(.4 * len(obs)), int(.6 * len(obs))
        chunks[0].append(det[:a])
        chunks[1].append(det[a:b])
        chunks[2].append((det[b:], obs[b:]))
    test, labels = zip(*chunks[2])
    return tuple(np.concatenate(t) for t in (chunks[0], chunks[1], test, labels))


def score(chain, exp14, rng):
    import numpy as np
    import pymatching
    import stim

    train, val, test, labels = chain
    n, t, sites = train.shape
    fit = train.reshape(n, -1)
    cap = 2500 if sites + 1 >= 9 else 4000
    val = val[:cap].reshape(-1, t * sites)
    test = test.reshape(-1, t * sites)
    mu = fit.mean(axis=0)
    centered = fit - mu
    cov = (centered.T @ centered) / n
    base = exp14._build_ibm_rep_dem(mu, cov, t, sites, max_dt=1)
    candidates = []
    for u, lag in itertools.product(range(t * sites), (2, 3)):
        v = u + lag * sites
        if v < t * sites:
            p = exp14.rq.spitz_lag_edge_prob(float(mu[u]), float(mu[v]), float(cov[u, v]))
            if p > .002:
                candidates.append((min(float(p), .45), u, v))

    def decode(indices, data):
        dem = base.flattened()
        for i in indices:
            p, u, v = candidates[i]
            dem.append("error", p, [stim.target_relative_detector_id(u), stim.target_relative_detector_id(v)])
        return pymatching.Matching.from_detector_error_model(dem).decode_batch(data)[:, 0]

    count = len(candidates)
    all_edges = list(range(count))
    k = max(1, round(.2 * count)) if count else 0
    pred = decode(all_edges, val)
    influence = [np.mean(pred != decode(all_edges[:i] + all_edges[i+1:], val)) for i in all_edges]
    picks = [[], all_edges, np.argsort(influence)[::-1][:k],
             np.argsort([p for p, _, _ in candidates])[::-1][:k]]
    draws = [rng.choice(count, size=k, replace=False) for _ in range(10)] if count else [[]]
    # All choices are fixed before use of the final logical labels.
    errors = [float(np.count_nonzero(decode(x, test) != labels)) for x in picks]
    errors.append(float(np.mean([np.count_nonzero(decode(x, test) != labels) for x in draws])))
    return np.array([len(labels), count, k, *errors], dtype=float)


def summarize(snapshots, rng):
    import numpy as np
    arr = np.asarray(snapshots)
    n, m, k, *counts = arr.sum(axis=0)
    rates = dict(zip(MODELS, 100 * np.array(counts) / n))
    # Paired changes, positive when pruning increases error relative to the full graph.
    delta = rates["loo20"] - rates["full"]
    ci = None
    if len(arr) >= 3:
        idx = rng.integers(len(arr), size=(10000, len(arr)))
        resampled = arr[idx].sum(axis=1)
        ci = np.quantile(100 * (resampled[:, 5] - resampled[:, 4]) / resampled[:, 0], [.025, .975]).tolist()
    return dict(shots=int(n), candidates=int(m), retained=int(k), error_percent=rates,
                sparse_minus_full_pp=delta, paired_snapshot_95_pp=ci,
                snapshot_differences_pp=(100 * (arr[:, 5] - arr[:, 4]) / arr[:, 0]).tolist())


def _configuration(rows, root, exp14, rng, records):
    """Preserve the original chain order and RNG stream while exporting job counts."""
    import numpy as np
    snapshots = []
    for row in rows:
        payload = (root / row["path"] / "bitstrings.json").read_bytes()
        digest = hashlib.sha256(payload).hexdigest() if records is not None else None
        entries = json.loads(payload)
        del payload
        keys = [sorted(k for k in e["per_shot_cregs"] if k.startswith("c_data_")) for e in entries]
        if (sorted(int(e["metadata"]["logical_state"]) for e in entries) != [0, 1]
                or keys[0] != keys[1] or len(keys[0]) != int(row["n_chains"])):
            raise ValueError(f"Unmatched state or chain structure in {row['path']}")
        shots = int(row["shots"])
        for key in keys[0]:
            sizes = [len(e["per_shot_cregs"][key]) for e in entries]
            if sizes != [shots] * 2 or min(sizes) < 125:
                raise ValueError(f"Unmatched or insufficient shots in {row['path']}")
        chains = [score(split(entries, key, int(row["d"])), exp14, rng) for key in keys[0]]
        counts = np.sum(chains, axis=0)
        snapshots.append(counts)
        if records is not None:
            if any(e["metadata"]["basis"] != row["basis"] for e in entries):
                raise ValueError(f"Basis does not match the index in {row['path']}")
            n, candidates, retained, *errors = counts
            record = dict(path=row["path"], basis=row["basis"], chains=len(chains),
                          shots_per_state=shots, heldout_executions=2 * (shots - int(.6 * shots)),
                          heldout_chain_decisions=int(n), candidates=int(candidates), retained=int(retained))
            for model, value in zip(MODELS, errors):
                record["errors_" + model] = float(value) if model == "random20" else int(value)
            record["sparse_minus_full_pp"] = 100 * (errors[2] - errors[1]) / n
            record["bitstrings_sha256"] = digest
            records.append(record)
    return snapshots


def write_rows(path, rows):
    with path.open("w", newline="", encoding="utf-8") as stream:
        writer = csv.DictWriter(stream, fieldnames=rows[0].keys())
        writer.writeheader()
        writer.writerows(rows)


def run(configs, root, jobs_csv=None):
    import numpy as np
    import pymatching
    import stim
    spec = importlib.util.spec_from_file_location("exp14", HERE / "14_cross_hardware_benchmark.py")
    exp14 = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(exp14)
    seeds = np.random.SeedSequence(314159).spawn(2 * len(configs))
    result = {}
    records = [] if jobs_csv is not None else None
    for i, (name, rows) in enumerate(configs.items()):
        rng = np.random.default_rng(seeds[2*i])
        snapshots = _configuration(rows, root, exp14, rng, records)
        result[name] = summarize(snapshots, np.random.default_rng(seeds[2*i+1]))
    if jobs_csv is not None:
        write_rows(jobs_csv, records)
    return dict(configurations=result, index_sha256=INDEX_SHA256,
                versions=dict(python=sys.version, numpy=np.__version__, stim=stim.__version__,
                              pymatching=pymatching.__version__),
                mean_sparse_minus_full_pp=float(np.mean([x["sparse_minus_full_pp"] for x in result.values()])))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("index", type=Path)
    p.add_argument("--raw", type=Path, help="Root with ibm_<backend> directories. Omit to inspect metadata only.")
    p.add_argument("--jobs-csv", type=Path, help="Also save paired counts and bitstring hashes per job.")
    args = p.parse_args()
    if args.jobs_csv is not None and args.raw is None:
        p.error("--jobs-csv requires --raw")
    configs = inventory(args.index)
    if args.raw is None:
        print(json.dumps({"metadata_only": True, "jobs_by_config": {k: len(v) for k,v in configs.items()},
                          "jobs": sum(map(len, configs.values())),
                          "chains": sum(int(r["n_chains"]) for jobs in configs.values() for r in jobs)}, indent=2))
        return
    missing = [r["path"] for rows in configs.values() for r in rows if not (args.raw / r["path"] / "bitstrings.json").is_file()]
    if missing:
        p.error("Incomplete cohort, missing jobs: " + ", ".join(missing))
    print(json.dumps(run(configs, args.raw, args.jobs_csv), indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
