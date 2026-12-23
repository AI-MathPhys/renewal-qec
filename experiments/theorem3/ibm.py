"""Controlled renewal intervention on parallel IBM chains. No network access."""
import argparse
import hashlib
import json
import re
import tarfile
from pathlib import Path

import numpy as np
import pandas as pd

from common import save, site

MD5 = {"kingston": "7ed09b461e962c174cedb6c7ee44018b",
       "pittsburgh": "be1614be0ab19664517b760a8b2bf5bd"}
LAWS = [.03, .75]
SEED = 817136
XOR = np.arange(16)[:, None] ^ np.arange(16)


def fit(y, data):
    # Approximate the archived background by iid site increments and iid
    # readout noise. Fit per chain, pooling both prepared states and positions.
    inc = np.diff(y.astype(int), axis=1, prepend=0) % 2
    z = 1. - 2.*inc
    # Adjacent temporal detectors share one measurement error. Ratio of
    # products of means to the mean product estimates (1-2q)^2.
    u = z.mean(axis=(0, 2))
    cov = (z[:, :-1] * z[:, 1:]).mean(axis=(0, 2))
    ratio = (u[:-1] * u[1:]) / np.maximum(.01, cov)
    q = np.clip((1-np.sqrt(np.clip(ratio, 0, 1)))/2, .001, .2)
    # Each detector also contains two neighboring data increments.
    s = 1-2*q
    x = (1 - np.sqrt(np.clip(u / (np.r_[1., s]*np.r_[s, 1.]), 0, 1)))/2
    return np.clip(x, .001, .25), q, data.mean()


def background(x):
    bits = (np.arange(16)[:, None] >> np.arange(4)) & 1
    changes = np.diff(bits, axis=1, prepend=0) % 2
    return np.prod(np.where(changes, x, 1-x), axis=1)


def likelihood(y, x, q, v):
    """Exact chain transfer for the *fitted* model. Return both endpoint masses."""
    n, _, edges = y.shape
    inj = np.zeros(16)
    inj[np.arange(8) + 8*(np.arange(8) >> 2)] = site(v)
    prior = background(x)[XOR] @ inj
    masks = np.arange(8)[:, None] >> np.arange(3) & 1
    noise = np.r_[np.prod(np.where(masks, q, 1-q), axis=1), np.zeros(8)]
    code = (y.transpose(0, 2, 1) @ np.array([1, 2, 4, 8], dtype=np.uint8))
    # Track terminal class at the right end, then recover the left from parity.
    alpha = np.broadcast_to(prior, (n, 16))
    for j in range(edges):
        alpha = (
            np.take_along_axis(alpha @ noise[XOR], XOR[code[:, j]], axis=1) * prior)
    parity = np.bitwise_xor.reduce(y[:, -1], axis=1)
    masses = alpha.reshape(n, 2, 8).sum(axis=2)
    return np.take_along_axis(masses, parity[:, None] ^ np.arange(2), axis=1)


def inject(y, obs, uniform, v):
    # Capture the same cumulative data changes in the last check and data row.
    e = np.searchsorted(np.cumsum(site(v)), uniform)
    b = ((e[:, None] >> np.array([0, 1, 2, 2])[None, :, None]) & 1).astype(np.uint8)
    return y ^ b[:, :, :-1] ^ b[:, :, 1:], obs ^ b[:, -1, 0]


def read(bs, key, d):
    train, test = [], []
    for entry in bs:
        meta, regs = entry["metadata"], entry["per_shot_cregs"]
        assert meta["D"] == d and meta["n_syndrome_rounds"] == 3
        data = np.asarray(regs[key], np.uint8) ^ meta["logical_state"]
        syn = np.asarray(regs[key.replace("c_data_", "c_syndrome_")], np.uint8)
        syn = syn.reshape(-1, 3, d-1)[:, ::-1]
        y = np.concatenate((syn, (data[:, :-1] ^ data[:, 1:])[:, None]), axis=1)
        h = len(data)//2
        train.append((y[:h], data[:h]))
        test.append((y[h:], data[h:, 0]))
    return [np.concatenate(z) for z in zip(*train)] + [np.concatenate(z) for z in zip(*test)]


def snapshot(bs, dev, d, job):
    keys = sorted(k for k in bs[0]["per_shot_cregs"] if k.startswith("c_data_"))
    assert {e["metadata"]["logical_state"] for e in bs} == {0, 1}
    rng = np.random.default_rng([SEED, list(MD5).index(dev), d, job])
    fitted, rows = [], []
    for i, key in enumerate(keys):
        yt, dt, y, truth = read(bs, key, d)
        x, q, raw = fit(yt, dt)
        n = len(y)
        stats = dict(device=dev, d=d, job=job, basis=bs[0]["metadata"]["basis"],
                     chains=len(keys), target=i, shots=n)
        fitted.append(dict(**stats, data_error=raw, **{f"x{j}":v for j,v in enumerate(x)},
                           **{f"q{j}":v for j,v in enumerate(q)}))
        unif = rng.random((n, d))
        scores, outcomes, markov = [], [], []
        for v in LAWS:
            sy, obs = inject(y, truth, unif, v)
            scores.append(np.stack([likelihood(sy, x, q, w) for w in LAWS], axis=1))
            outcomes.append(obs)
            markov.append(likelihood(sy, x, q, .03/.97).argmax(axis=1))
        rows.append((stats, np.stack(scores), np.stack(outcomes), np.stack(markov)))
    # Two potential outcomes per chain. Independent fair coin per shot and chain.
    # Both arms use precisely the same target and the same companion uniforms.
    assignment = rng.integers(2, size=(len(keys), n))
    ix = np.arange(n)
    ratios = []
    for _, scores, _, _ in rows:
        mass = scores.sum(axis=-1)
        assert np.all(mass > 0)
        ratios.append(np.log(mass[:, :, 1]) - np.log(mass[:, :, 0]))
    for i, (stats, scores, obs, markov) in enumerate(rows):
        a = assignment[i]
        y = obs[a, ix]
        u = scores[a, ix]
        target = u.sum(axis=1).argmax(axis=1) != y
        known = u[ix, a].argmax(axis=1) != y
        mk = markov[a, ix] != y
        for arm in ["shared", "independent"]:
            logbf = np.zeros(n)
            for k in range(len(keys)):
                if k:
                    j = (i+k) % len(keys)
                    logbf += ratios[j][a if arm == "shared" else assignment[j], ix]
                weight = np.exp(np.minimum(0., -logbf))
                other = np.exp(np.minimum(0., logbf))
                dec = (weight[:, None]*u[:, 0] + other[:, None]*u[:, 1]).argmax(axis=1)
                err = dec != y
                correct = ((ratios[i][a, ix]+logbf > 0) == a)
                if not k:
                    assert np.array_equal(err, target)
                yield dict(**stats, arm=arm, k=k, law_B=int(a.sum()), law_correct=int(correct.sum()),
                           markov=int(mk.sum()), target_only=int(target.sum()), spatial=int(err.sum()),
                           known=int(known.sum()), saved=int((target & ~err).sum()),
                           harmed=int((err & ~target).sum())), fitted[i]


def summarize(rows):
    df = pd.DataFrame(rows)
    outputs = []
    for cohort in ["all", "balanced"]:
        sub = df if cohort == "all" else df[(df.chains >= 4) & (df.k <= 3)]
        for (dev, d, arm, k), x in sub.groupby(["device", "d", "arm", "k"]):
            jobs = x.groupby("job").sum(numeric_only=True)
            totals = jobs.sum()
            out = dict(cohort=cohort, device=dev, d=d, arm=arm, k=k,
                       jobs=len(jobs), targets=len(x), shots=int(totals.shots))
            for col in ["markov", "target_only", "spatial", "known", "law_correct"]:
                out[col] = totals[col]/totals.shots
            out["gain"] = out["target_only"]-out["spatial"]
            out["saved"], out["harmed"] = int(totals.saved), int(totals.harmed)
            outputs.append(out)
    save("ibm_summary", outputs)
    # Pair arms and resample whole snapshots within device and distance.
    x = df[(df.chains >= 4) & (df.k <= 3)]
    totals = []
    for k in range(4):
        blocks = []
        rng = np.random.default_rng(SEED+74)
        for _, z in x[x.k == k].groupby(["device", "d"]):
            jobs = z.groupby(["job", "arm"]).sum(numeric_only=True).unstack()
            a, b = [jobs.xs(arm, axis=1, level=1) for arm in ["shared", "independent"]]
            assert (a.target_only == b.target_only).all()
            mat = np.column_stack((a.shots, a.target_only-a.spatial, b.target_only-b.spatial,
                                   a.law_correct-b.law_correct))
            ix = rng.integers(len(mat), size=(5000, len(mat)))
            blocks.append(np.vstack((mat.sum(0), mat[ix].sum(1))))
        count, sh, ind, acc = np.sum(blocks, axis=0).T
        for metric, val in [("shared_gain",sh),("independent_gain",ind),
                            ("gain_difference",sh-ind),("law_accuracy_difference",acc)]:
            lo, hi = np.quantile(val[1:]/count[1:], [.025,.975])
            totals.append(dict(k=k, metric=metric, target_shots=int(count[0]),
                               estimate=val[0]/count[0], low=lo, high=hi))
    save("ibm_paired", totals)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("archives", type=Path)
    args = parser.parse_args()
    rows, fits = [], []
    for dev, md5 in MD5.items():
        path = args.archives / f"ibm_{dev}.tar.gz"
        if hashlib.md5(path.read_bytes()).hexdigest() != md5:
            raise ValueError(f"Archive mismatch: {dev}")
        with tarfile.open(path, "r|gz") as stream:
            for m in stream:
                match = re.search(r"/d(5|7|9|11)_r3/job_(\d+)/bitstrings.json$", m.name)
                if not match:
                    continue
                d, job = map(int, match.groups())
                print(dev, d, job, flush=True)
                bs = json.load(stream.extractfile(m))
                for row, fitrow in snapshot(bs, dev, d, job):
                    rows.append(row)
                    if row["arm"] == "shared" and not row["k"]:
                        fits.append(fitrow)
    save("ibm_targets", rows)
    save("ibm_fits", fits)
    summarize(rows)


if __name__ == "__main__":
    main()
