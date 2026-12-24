"""Run a label-free edge comparison on synthetic data or a local IBM job."""
import argparse
import json
from pathlib import Path

import numpy as np
import renewal_qec as rq


def ibm_chain(path):
    entries = json.loads(path.read_bytes())
    key = next(k for k in entries[0]["per_shot_cregs"] if k.startswith("c_data_"))
    parts = [[], [], [], []]
    for record in entries:
        regs, meta = record["per_shot_cregs"], record["metadata"]
        data = np.asarray(regs[key], dtype=np.uint8)
        raw = np.asarray(regs[key.replace("c_data_", "c_syndrome_")])
        checks = raw.reshape(len(data), meta["n_syndrome_rounds"], meta["D"]-1)[:, ::-1, :]
        y = rq.repetition_detectors(checks, data)
        a, b = int(.4*len(y)), int(.6*len(y))
        for group, values in zip(parts, (y[:a], y[a:b], y[b:], data[b:, 0] ^ meta["logical_state"])):
            group.append(values)
    train, val, test, truth = map(np.concatenate, parts)
    return train, val[:2500 if data.shape[1] >= 9 else 4000], test, truth


def synthetic():
    rng = np.random.default_rng(31)
    data = rng.binomial(1, .025, (2000, 6, 7)).astype(np.uint8)
    y = data[:, :, :-1] ^ data[:, :, 1:]
    correlated = rng.binomial(1, .03, (2000, 4, 6)).astype(np.uint8)
    y[:, :4] ^= correlated
    y[:, 2:] ^= correlated
    truth = np.bitwise_xor.reduce(data[:, :, 0], axis=1)
    return y[:800], y[800:1200], y[1200:], truth[1200:]


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--job", type=Path, help="IBM job bitstrings.json (one chain)")
args = parser.parse_args()
train, val, test, truth = ibm_chain(args.job) if args.job else synthetic()
selector = rq.DecisionAwareSelector(budget=.20, seed=13).fit(train, validation=val)
methods = ("lag_one", "full", "leave_one_out", "probability", "random")
models = {m: selector.build_decoder(m) for m in methods}
for name, decoder in models.items():
    print(name, len(decoder.edges), "extra edges, error fraction", np.mean(decoder.predict(test) != truth))
