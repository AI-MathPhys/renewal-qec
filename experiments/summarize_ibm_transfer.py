"""Rebuild the IBM transfer tables from saved job counts, without the raw archives."""
import argparse
import csv
import json
from pathlib import Path

import numpy as np

if __package__:
    from . import ibm_transfer as transfer
else:
    import ibm_transfer as transfer

RESULTS = Path(__file__).resolve().parents[1] / "results"
FIELDS = ("heldout_chain_decisions", *("errors_" + model for model in transfer.MODELS))


def metrics(rates):
    lag, full, sparse, prob, rand = map(float, rates)
    return dict(zip(transfer.MODELS, rates)) | dict(
        full_gain_pp=lag - full, loo20_gain_pp=lag - sparse, gap_pp=sparse - full,
        gain_retained_pct=100 * (lag - sparse) / (lag - full) if lag > full else None,
        prob20_minus_loo20_pp=prob - sparse, random20_minus_loo20_pp=rand - sparse,
    )


def counts(jobs):
    return np.array([[float(row[key]) for key in FIELDS] for row in jobs])


def pooled(jobs):
    totals = counts(jobs).sum(axis=0)
    return 100 * totals[1:] / totals[0]


def earlier_five(results):
    # Experiment 17 uses the same 40/20/40 split. Its final test counts give
    # the denominators needed to pool the five Experiment 24 budget sweeps.
    prior = json.loads((results / "hardware_geometry_selection.json").read_text())
    nested = json.loads((results / "nested_cross_hardware.json").read_text())
    lookup = {row["condition_id"]: row for row in nested["ibm_conditions"]}
    values, weights = [], {}
    for row in prior["ibm_conditions"]:
        if not row["budget_sweep"]:
            continue
        name = row["condition_id"]
        other = lookup[name]
        if any(row[key] != other[key] for key in ("n_snapshots", "n_chains")):
            raise ValueError(f"Different job cohorts for {name}")
        weights[name] = other["n_final_test_shots"]
        budget = row["budget_sweep"]["20pct"]
        methods = ("unlab_loo_decision", "strongest_corr", "random_matched")
        values.append([row["base_err_pct"], row["full_ext_err_pct"],
                       *(budget[m]["err_pct"] for m in methods)])
    if len(weights) != 5:
        raise ValueError("Expected five prior IBM budget sweeps")
    return metrics(np.mean(values, axis=0)), metrics(np.average(values, axis=0, weights=list(weights.values()))), weights


def six_intervals(replicates):
    """Exploratory stratified uncertainty for configurations with >= 3 jobs."""
    lag, full, sparse, prob, rand = np.mean(replicates, axis=0).T
    if not np.all(lag > full):
        raise ValueError("Retained gain is undefined in at least one resample")
    contrasts = dict(sparse_minus_full_pp=sparse - full,
                     gain_retained_pct=100 * (lag - sparse) / (lag - full),
                     probability_minus_sparse_pp=prob - sparse, random_minus_sparse_pp=rand - sparse)
    return {k: np.quantile(v, [.025, .975]).tolist() for k, v in contrasts.items()}


def sign_counts(values):
    values = np.array(values)
    return [int(test.sum()) for test in (values < 0, values == 0, values > 0)]


def build(source, out, results=RESULTS):
    report = json.loads((source / "ibm_transfer.json").read_text())
    cfg = report["configurations"]
    expected = {f"{dev}/d{d}_r5": n for dev, ns in transfer.EXPECTED.items()
                for d, n in zip((7, 9, 11), ns)}
    if report["index_sha256"] != transfer.INDEX_SHA256 or set(cfg) != set(expected):
        raise ValueError("Unexpected IBM cohort")
    with (source / "jobs.csv").open(newline="") as stream:
        jobs = list(csv.DictReader(stream))
    if len(jobs) != sum(expected.values()) or len({j["path"] for j in jobs}) != len(jobs):
        raise ValueError("Incomplete or duplicate jobs")

    rows, rates, replicates = [], {}, []
    by_basis = {"X": [], "Z": []}
    seeds = np.random.SeedSequence(314159).spawn(2 * len(cfg))
    for i, (name, n_jobs) in enumerate(expected.items()):
        r = cfg[name]
        sub = [j for j in jobs if j["path"].rsplit("/", 1)[0] == name]
        if {j["path"] for j in sub} != {f"{name}/job_{n}" for n in range(1, n_jobs + 1)}:
            raise ValueError(f"Incorrect job membership in {name}")
        for key, field in [("heldout_chain_decisions", "shots"), ("candidates", "candidates"), ("retained", "retained")]:
            if sum(int(j[key]) for j in sub) != r[field]:
                raise ValueError(f"Unmatched {key} in {name}")
        rate = rates[name] = np.array([r["error_percent"][k] for k in transfer.MODELS])
        np.testing.assert_allclose(pooled(sub), rate, atol=1e-12, rtol=0)
        job_gap = [float(j["sparse_minus_full_pp"]) for j in sub]
        np.testing.assert_allclose(job_gap, r["snapshot_differences_pp"], atol=1e-12, rtol=0)
        w = counts(sub)
        np.testing.assert_allclose(job_gap, 100 * (w[:, 3] - w[:, 2]) / w[:, 0], atol=1e-12, rtol=0)
        for basis in by_basis:
            by_basis[basis].append(pooled([j for j in sub if j["basis"] == basis]))
        ci = r["paired_snapshot_95_pp"]
        if n_jobs >= 3:
            rng = np.random.default_rng(seeds[2*i + 1])
            b = w[rng.integers(n_jobs, size=(10000, n_jobs))].sum(axis=1)
            boot = b[:, 1:] * 100 / b[:, 0, None]
            np.testing.assert_allclose(np.quantile(boot[:, 2] - boot[:, 1], [.025, .975]), ci, atol=1e-12)
            replicates.append(boot)
        elif ci is not None:
            raise ValueError(f"Expected separate job gaps for {name}")
        low, high = ci or (None, None)
        rows.append(dict(config=name, jobs=n_jobs, heldout_executions=sum(int(j["heldout_executions"]) for j in sub),
                         heldout_chain_decisions=r["shots"], candidates=r["candidates"], retained=r["retained"],
                         edge_fraction_pct=100 * r["retained"] / r["candidates"])
                    | metrics(rate) | dict(gap_lower95_pp=low, gap_upper95_pp=high))

    def aggregate(names):
        return metrics(np.mean([rates[k] for k in names], axis=0))

    previous, weighted, sizes = earlier_five(results)
    summary = dict(earlier_five=previous, primary_nine=aggregate(rates),
                   earlier_pooled=weighted, earlier_decision_counts=sizes)
    np.testing.assert_allclose(summary["primary_nine"]["gap_pp"], report["mean_sparse_minus_full_pp"], atol=1e-12)
    for dev in ("fez", "kingston", "pittsburgh"):
        summary[dev] = aggregate(k for k in rates if dev in k)
    summary["without_fez"] = aggregate(k for k in rates if "fez" not in k)
    summary["pooled_chain_decisions"] = metrics(pooled(jobs))
    for basis, values in by_basis.items():
        summary["only_" + basis] = metrics(np.mean(values, axis=0))
    for d in (7, 9, 11):
        summary[f"distance_{d}"] = aggregate(k for k in rates if f"/d{d}_" in k)
    summary["omit_each_config"] = {key: aggregate(k for k in rates if k != key) for key in rates}
    fields = ("chains", "candidates", "retained", "heldout_executions", "heldout_chain_decisions")
    summary["counts"] = {k: sum(int(j[k]) for j in jobs) for k in fields} | dict(
        jobs=len(jobs), jobs_sparse_better_equal_worse=sign_counts([float(j["sparse_minus_full_pp"]) for j in jobs]),
        configurations_sparse_better_equal_worse=sign_counts([c["gap_pp"] for c in rows]))
    intervals = six_intervals(replicates)
    out.mkdir(parents=True, exist_ok=True)
    transfer.write_rows(out / "configurations.csv", rows)
    for file, data in [("summary.json", summary), ("exploratory_six_intervals.json", intervals)]:
        (out / file).write_text(json.dumps(data, indent=2, allow_nan=False))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input-dir", type=Path, default=RESULTS / "ibm_transfer")
    parser.add_argument("--out-dir", type=Path, required=True)
    args = parser.parse_args()
    build(args.input_dir, args.out_dir)
