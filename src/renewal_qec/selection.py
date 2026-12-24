"""Decision-sensitive edge selection for a single repetition-code chain."""
from __future__ import annotations

from dataclasses import dataclass
from typing import NamedTuple

import numpy as np

from .hardware import spitz_lag_edge_prob


def _bits(x, ndim):
    a = np.asarray(x)
    if a.ndim != ndim or not a.size or a.dtype.kind not in "biuf" or not np.all((a == 0) | (a == 1)):
        raise ValueError(f"Expected a nonempty {ndim}-dimensional binary array")
    return np.ascontiguousarray(a, dtype=np.uint8)


def _backend():
    try:
        import stim
        import pymatching
    except ImportError as exc:
        raise ImportError("Install the circuit dependencies with pip install 'renewal-qec[circuit]'") from exc
    return stim, pymatching


def repetition_detectors(checks, final_data):
    """Convert chronological parity measurements to detectors for a known even initial parity.

    Inputs have shapes (shots, rounds, checks) and (shots, checks+1).
    Returns the initial check bits, consecutive XORs and terminal parity residual.
    For the IBM convention the first data bit XOR prepared bit is the logical label.
    """
    y, x = _bits(checks, 3), _bits(final_data, 2)
    if x.shape != (len(y), y.shape[2] + 1):
        raise ValueError("Final data must have one more site than checks and the same shot count")
    terminal = y[:, -1] ^ x[:, :-1] ^ x[:, 1:]
    return np.concatenate((y[:, :1], y[:, 1:] ^ y[:, :-1], terminal[:, None]), axis=1)


class TemporalEdge(NamedTuple):
    probability: float
    u: int
    v: int


@dataclass(frozen=True)
class RepetitionDecoder:
    """A fitted PyMatching decoder, predicting one logical flip per shot."""

    shape: tuple[int, int]
    edges: tuple[TemporalEdge, ...]
    _matching: object

    def predict(self, detectors):
        y = _bits(detectors, 3)
        if y.shape[1:] != self.shape:
            raise ValueError(f"Expected detector shape (shots, {self.shape[0]}, {self.shape[1]})")
        return self._matching.decode_batch(y.reshape(len(y), -1))[:, 0]


def _decoder(base, shape, edges):
    stim, pm = _backend()
    dem = base.flattened()
    for p, u, v in edges:
        dem.append("error", p, [stim.target_relative_detector_id(u), stim.target_relative_detector_id(v)])
    return RepetitionDecoder(shape, edges, pm.Matching.from_detector_error_model(dem))


class DecisionAwareSelector:
    """Rank same-check temporal edges without logical labels (Table S15).

    Supply binary (shots, detector layers, checks) data. Layers include the
    terminal detector. With one input the final 1/3 is reserved for ranking.
    Supply separate validation data to control splitting and shot order.
    LOO scores are fractions of full-graph decisions changed by deleting
    one edge. They measure sensitivity, not improvement in accuracy.
    """

    def __init__(self, *, max_lag=3, budget=0.2, method="leave_one_out",
                 threshold=0.002, seed=0):
        if type(max_lag) is not int or max_lag < 2:
            raise ValueError("max_lag must be an integer >= 2")
        if not 0 <= budget <= 1 or not 0 <= threshold < 0.5:
            raise ValueError("Expected 0 <= budget <= 1 and 0 <= threshold < 0.5")
        if method not in ("leave_one_out", "probability", "random", "full", "lag_one"):
            raise ValueError("Unknown selection method")
        self.max_lag, self.budget, self.method = max_lag, budget, method
        self.threshold, self.seed = threshold, seed

    def fit(self, detectors, *, validation=None):
        train = _bits(detectors, 3)
        if validation is None:
            cut = 2 * len(train) // 3
            train, val = train[:cut], train[cut:]
        else:
            val = _bits(validation, 3)
        if len(train) < 2 or train.shape[1:] != val.shape[1:]:
            raise ValueError("Need at least two training shots and compatible validation data")
        n, t, sites = train.shape
        if t < 2:
            raise ValueError("At least two detector layers are required")
        flat = train.reshape(n, -1)
        mu = flat.mean(axis=0)
        centered = flat - mu
        cov = centered.T @ centered / n
        base = _repetition_dem(mu, cov, t, sites, max_dt=1)
        candidates = []
        for u in range(t * sites):
            for lag in range(2, min(t - 1, self.max_lag) + 1):
                v = u + lag * sites
                if v >= t * sites:
                    break
                p = spitz_lag_edge_prob(float(mu[u]), float(mu[v]), float(cov[u, v]))
                if p > self.threshold:
                    candidates.append(TemporalEdge(min(float(p), .45), u, v))
        shape = (t, sites)
        edges = tuple(candidates)
        pred = _decoder(base, shape, edges).predict(val)
        scores = tuple(float(np.mean(pred != _decoder(base, shape, edges[:i] + edges[i+1:]).predict(val)))
                       for i in range(len(edges)))
        self.shape_, self.candidates_, self.influence_, self._base = shape, edges, scores, base
        return self

    def build_decoder(self, method=None, *, rng=None):
        """Build one of five frozen graphs. Supply a Generator for sequential random draws."""
        if not hasattr(self, "_base"):
            raise RuntimeError("Call fit before building a decoder")
        method = self.method if method is None else method
        n = len(self.candidates_)
        k = max(1, round(self.budget * n)) if n and self.budget else 0
        if method == "lag_one":
            indices = ()
        elif method == "full":
            indices = range(n)
        elif method == "random":
            indices = np.random.default_rng(self.seed if rng is None else rng).choice(n, k, replace=False) if k else ()
        elif method in ("probability", "leave_one_out"):
            scores = self.influence_ if method == "leave_one_out" else [e.probability for e in self.candidates_]
            indices = np.argsort(scores)[::-1][:k]
        else:
            raise ValueError("Unknown selection method")
        return _decoder(self._base, self.shape_, tuple(self.candidates_[i] for i in indices))

    def predict(self, detectors):
        return self.build_decoder().predict(detectors)


def _repetition_dem(
    mu: np.ndarray,
    cov: np.ndarray,
    t_len: int,
    n_checks: int,
    max_dt: int,
    extra_thresh: float = 0.005,
):
    stim, _ = _backend()
    dem = stim.DetectorErrorModel()
    for t in range(t_len):
        for c in range(n_checks):
            u = t * n_checks + c
            if c == 0:
                dem.append(
                    "error",
                    float(np.clip(mu[u] * 0.25, 1e-4, 0.45)),
                    [stim.target_relative_detector_id(u), stim.target_logical_observable_id(0)],
                )
            if c == n_checks - 1:
                dem.append(
                    "error",
                    float(np.clip(mu[u] * 0.25, 1e-4, 0.45)),
                    [stim.target_relative_detector_id(u)],
                )
            if c + 1 < n_checks:
                v = t * n_checks + (c + 1)
                pe = spitz_lag_edge_prob(float(mu[u]), float(mu[v]), float(cov[u, v]))
                dem.append(
                    "error",
                    float(np.clip(pe if pe > 0 else 1e-3, 1e-4, 0.45)),
                    [stim.target_relative_detector_id(u), stim.target_relative_detector_id(v)],
                )
            for dt in range(1, max_dt + 1):
                if t + dt < t_len:
                    v = (t + dt) * n_checks + c
                    pe = spitz_lag_edge_prob(float(mu[u]), float(mu[v]), float(cov[u, v]))
                    if dt == 1 or pe > extra_thresh:
                        dem.append(
                            "error",
                            float(np.clip(pe if pe > 0 else 1e-3, 1e-4, 0.45)),
                            [stim.target_relative_detector_id(u), stim.target_relative_detector_id(v)],
                        )
                    if dt == 1 and c + 1 < n_checks:
                        vd = (t + 1) * n_checks + (c + 1)
                        pd = spitz_lag_edge_prob(float(mu[u]), float(mu[vd]), float(cov[u, vd]))
                        if pd > 0.002:
                            dem.append(
                                "error",
                                float(np.clip(pd, 1e-4, 0.45)),
                                [stim.target_relative_detector_id(u), stim.target_relative_detector_id(vd)],
                            )
                    if dt == 1 and c - 1 >= 0:
                        vd = (t + 1) * n_checks + (c - 1)
                        pd = spitz_lag_edge_prob(float(mu[u]), float(mu[vd]), float(cov[u, vd]))
                        if pd > 0.002:
                            dem.append(
                                "error",
                                float(np.clip(pd, 1e-4, 0.45)),
                                [stim.target_relative_detector_id(u), stim.target_relative_detector_id(vd)],
                            )
    return dem
