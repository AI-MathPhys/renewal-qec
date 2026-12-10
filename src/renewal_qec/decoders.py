"""Temporal message-passing, density-ratio exchange, and MWPM readout decoders.

Implements:
- ``excluding_products`` and ``padded_products``: Exact leave-one-out product helpers
  with explicit zero-count handling so zero factors do not corrupt cavity divisions.
- ``block_extrinsic``: Exact single-round cavity (extrinsic) posterior ratios for
  any ``EdgeHMM`` or ``BlockHMM`` temporal source model.
- ``LiftKernel`` and ``SharedBP``: Spatial belief-propagation lifting between
  merged DEM hyperedges and round-indexed data-qubit / horizontal-pair blocks,
  preserving leave-own-evidence cavity structure and pushforward marginals.
- ``Exchange`` and ``GraphReadout``: Multi-pass density-ratio exchange coupled to
  PyMatching minimum-weight perfect matching (MWPM).
- ``TemporalOffSource`` and ``ReplayArm``: Matched 2-pass Exchange + MWPM decoder
  arms used in the 4-arm temporal-memory replay study (``Renewal``, ``HMM``,
  ``Renewal off``, ``HMM off``).
"""

from __future__ import annotations

from dataclasses import dataclass
import time
from typing import Any

import numpy as np

from renewal_qec.calibration import build_temporal_source
from renewal_qec.circuit import CircuitModel, parity_dem, row_pairs


def llr(p: np.ndarray | float) -> np.ndarray | float:
    """Convert probability ``p`` to log-likelihood ratio ``log((1-p)/p)``."""
    q = np.clip(p, 1e-9, 1.0 - 1e-9)
    return np.log((1.0 - q) / q)


def excluding_products(factors: np.ndarray, eps: float = 1e-300) -> np.ndarray:
    """For each column ``j`` of ``factors`` (shape ``(n_rows, k)``), return ``prod_{m != j} factors[:, m]``.

    Handles exact zeros via explicit zero-counting rather than division by a clamped product.
    """
    arr = np.asarray(factors, dtype=float)
    assert arr.ndim == 2
    n_rows, k = arr.shape
    if k == 0:
        return np.empty_like(arr)
    if k == 1:
        return np.ones_like(arr)

    zero_mask = np.abs(arr) <= eps
    zero_count = zero_mask.sum(axis=1)
    safe = np.where(zero_mask, 1.0, arr)
    signs = np.prod(np.where(arr < 0.0, -1.0, 1.0), axis=1)
    logs = np.sum(np.log(np.clip(np.abs(safe), eps, None)), axis=1)

    out = np.zeros_like(arr)
    no_zero = zero_count == 0
    if np.any(no_zero):
        row_signs = signs[no_zero, None] * np.where(
            arr[no_zero] < 0.0, -1.0, 1.0
        )
        row_logs = logs[no_zero, None] - np.log(
            np.clip(np.abs(arr[no_zero]), eps, None)
        )
        out[no_zero] = row_signs * np.exp(np.clip(row_logs, -700.0, 700.0))

    one_zero = zero_count == 1
    if np.any(one_zero):
        rows = np.where(one_zero)[0]
        cols = np.argmax(zero_mask[one_zero], axis=1)
        prod_other = signs[one_zero] * np.exp(
            np.clip(logs[one_zero], -700.0, 700.0)
        )
        out[rows, cols] = prod_other
    return out


def padded_products(
    values: np.ndarray, cols: np.ndarray, valid: np.ndarray, eps: float = 1e-300
) -> np.ndarray:
    """Evaluate leave-one-out products on ragged neighbor index arrays ``cols`` with mask ``valid``."""
    gathered = np.where(valid, values[:, cols], 1.0)
    excl = excluding_products(gathered.reshape(-1, cols.shape[1]), eps=eps).reshape(
        gathered.shape
    )
    return np.where(valid, excl, 1.0)


def block_extrinsic(
    model: Any,
    l0: np.ndarray,
    l1: np.ndarray,
    rounds: int,
    p0: float,
) -> np.ndarray:
    """Compute cavity (leave-round-t-out) probability ratios ``(p_ext / (1-p_ext)) / (p0 / (1-p0))``."""
    post = np.clip(model.posteriors(l0, l1), 1e-6, 1.0 - 1e-6)
    r_post = post / (1.0 - post)
    r_in = np.clip(l1 / np.maximum(l0, 1e-12), 1e-6, 1e6)
    r_prior = max(p0, 1e-6) / max(1.0 - p0, 1e-6)
    r_ext = np.clip(r_post / r_in, 1e-6, 1e6)
    return np.clip(r_ext / r_prior, 0.15, 6.5)


@dataclass
class Snapshot:
    """Snapshot of a spatial belief-propagation pass on a detector error model."""

    prior: np.ndarray
    posterior: np.ndarray
    extrinsic_llr: np.ndarray
    converged: np.ndarray
    iterations: np.ndarray
    check_matrix: np.ndarray
    obs_matrix: np.ndarray
    priors: np.ndarray


class SharedBP:
    """Damped min-sum / sum-product belief propagation over a parity-check matrix."""

    def __init__(self, dem: Any, max_iter: int = 14, damping: float = 0.35) -> None:
        mechs: list[tuple[tuple[int, ...], tuple[int, ...], float]] = []
        num_det = int(dem.num_detectors)
        num_obs = int(dem.num_observables)
        for inst in dem.flattened():
            if inst.type != "error":
                continue
            p = float(inst.args_copy()[0])
            d = tuple(
                sorted(
                    t.val
                    for t in inst.targets_copy()
                    if t.is_relative_detector_id()
                )
            )
            o = tuple(
                sorted(
                    t.val
                    for t in inst.targets_copy()
                    if t.is_logical_observable_id()
                )
            )
            if d or o:
                mechs.append((d, o, p))
        self.mechs = mechs
        n_err = len(mechs)
        H = np.zeros((num_det, n_err), dtype=np.uint8)
        O = np.zeros((max(num_obs, 1), n_err), dtype=np.uint8)
        priors = np.zeros(n_err, dtype=float)
        for j, (d, o, p) in enumerate(mechs):
            for x in d:
                H[x, j] = 1
            for x in o:
                O[x, j] = 1
            priors[j] = float(min(max(p, 1e-9), 0.499))
        self.H = H
        self.O = O
        self.priors = priors
        self.max_iter = max_iter
        self.damping = damping

        check_neighbors = [np.where(H[c] == 1)[0] for c in range(num_det)]
        max_deg = max((len(nb) for nb in check_neighbors), default=1)
        cols = np.zeros((num_det, max_deg), dtype=np.int64)
        valid = np.zeros((num_det, max_deg), dtype=bool)
        for c, nb in enumerate(check_neighbors):
            cols[c, : len(nb)] = nb
            valid[c, : len(nb)] = True
        self.cols = cols
        self.valid = valid

    def run(
        self, det: np.ndarray, prior_override: np.ndarray | None = None
    ) -> Snapshot:
        """Run vectorized belief propagation on detector shots ``det``."""
        shots = det.shape[0]
        n_det, n_err = self.H.shape
        p = (
            np.broadcast_to(self.priors[None, :], (shots, n_err)).copy()
            if prior_override is None
            else np.clip(prior_override, 1e-9, 0.499)
        )
        l_prior = llr(p)
        msg_c2v = np.zeros((shots, n_det, n_err), dtype=float)
        sign_det = 1.0 - 2.0 * det.astype(float)
        H_mask = self.H[None, :, :] == 1
        conv = np.zeros(shots, dtype=bool)
        iters = np.full(shots, self.max_iter, dtype=int)

        for it in range(1, self.max_iter + 1):
            total_llr = l_prior + msg_c2v.sum(axis=1)
            v2c = np.where(H_mask, total_llr[:, None, :] - msg_c2v, 0.0)
            tanh_v = np.tanh(0.5 * np.clip(v2c, -20.0, 20.0))
            flat = tanh_v.reshape(shots * n_det, n_err)
            excl = padded_products(flat, self.cols, self.valid).reshape(
                shots, n_det, self.cols.shape[1]
            )
            new_c2v = np.zeros_like(msg_c2v)
            rows = np.arange(n_det)[:, None]
            prod_val = np.clip(
                sign_det[:, :, None] * excl, -1.0 + 1e-7, 1.0 - 1e-7
            )
            updates = 2.0 * np.arctanh(prod_val)
            for r_idx in range(n_det):
                nb = self.cols[r_idx, self.valid[r_idx]]
                new_c2v[:, r_idx, nb] = updates[:, r_idx, : len(nb)]
            msg_c2v = (
                1.0 - self.damping
            ) * new_c2v + self.damping * msg_c2v

            post_llr = l_prior + msg_c2v.sum(axis=1)
            hard = (post_llr < 0.0).astype(np.uint8)
            syn = (hard @ self.H.T) % 2
            newly = (np.all(syn == det, axis=1)) & (~conv)
            iters[newly] = it
            conv |= newly
            if np.all(conv):
                break

        ext_llr = msg_c2v.sum(axis=1)
        post_llr = l_prior + ext_llr
        post_p = 1.0 / (1.0 + np.exp(np.clip(post_llr, -30.0, 30.0)))
        return Snapshot(
            prior=p,
            posterior=post_p,
            extrinsic_llr=ext_llr,
            converged=conv,
            iterations=iters,
            check_matrix=self.H,
            obs_matrix=self.O,
            priors=self.priors,
        )


class LiftKernel:
    """Exact leave-one-out lifting kernel between merged DEM mechanisms and temporal blocks."""

    def __init__(
        self,
        cm: CircuitModel,
        dem: Any,
        p_data: float,
        shared_fraction: float,
    ) -> None:
        self.cm = cm
        self.rounds = cm.rounds
        self.n_data = cm.n_data
        self.pairs = row_pairs(cm) if shared_fraction > 0 else []
        self.n_pairs = len(self.pairs)
        self.n_blocks = self.n_data + self.n_pairs
        sf = float(min(max(shared_fraction, 0.0), 0.85))
        paired = {q for ab in self.pairs for q in ab}
        self.p_single = p_data * (1.0 - 0.65 * sf)
        self.p_pair = p_data * 0.65 * sf
        self.p_unpaired = p_data

        sig_to_edge: dict[tuple[tuple[int, ...], tuple[int, ...]], int] = {}
        edge_priors: list[float] = []
        for idx, inst in enumerate(dem.flattened()):
            if inst.type != "error":
                continue
            d = tuple(
                sorted(
                    t.val
                    for t in inst.targets_copy()
                    if t.is_relative_detector_id()
                )
            )
            o = tuple(
                sorted(
                    t.val
                    for t in inst.targets_copy()
                    if t.is_logical_observable_id()
                )
            )
            sig_to_edge[(d, o)] = len(edge_priors)
            edge_priors.append(float(inst.args_copy()[0]))
        self.edge_priors = np.asarray(edge_priors, dtype=float)
        self.n_edges = len(edge_priors)

        block_edge = np.full((self.rounds, self.n_blocks), -1, dtype=np.int64)
        block_prior = np.zeros((self.rounds, self.n_blocks), dtype=float)
        edge_members: list[list[tuple[int, int]]] = [
            [] for _ in range(self.n_edges)
        ]

        for r in range(self.rounds):
            for i in range(self.n_data):
                d, o = cm.data_mechs[r][i]
                key = (tuple(d), tuple(o))
                p = self.p_single if i in paired else self.p_unpaired
                block_prior[r, i] = p
                if key in sig_to_edge:
                    e = sig_to_edge[key]
                    block_edge[r, i] = e
                    edge_members[e].append((r, i))
            for k, (a, b) in enumerate(self.pairs):
                da, oa = cm.data_mechs[r][a]
                db, ob = cm.data_mechs[r][b]
                key = (
                    tuple(sorted(set(da) ^ set(db))),
                    tuple(sorted(set(oa) ^ set(ob))),
                )
                b_idx = self.n_data + k
                block_prior[r, b_idx] = self.p_pair
                if key in sig_to_edge:
                    e = sig_to_edge[key]
                    block_edge[r, b_idx] = e
                    edge_members[e].append((r, b_idx))

        self.block_edge = block_edge
        self.block_prior = np.clip(block_prior, 1e-6, 0.49)
        self.edge_members = edge_members

        edge_bg = np.zeros(self.n_edges, dtype=float)
        for e in range(self.n_edges):
            mem = edge_members[e]
            if not mem:
                edge_bg[e] = self.edge_priors[e]
            else:
                p_mem = float(
                    0.5
                    * (
                        1.0
                        - np.prod([1.0 - 2.0 * self.block_prior[r, b] for r, b in mem])
                    )
                )
                denom = max(1.0 - 2.0 * p_mem, 1e-6)
                edge_bg[e] = float(
                    np.clip((self.edge_priors[e] - p_mem) / denom, 0.0, 0.49)
                )
        self.edge_bg = edge_bg

    def lift_evidence(
        self, snap: Snapshot
    ) -> tuple[np.ndarray, np.ndarray]:
        """Lift merged DEM extrinsic LLRs to per-round, per-block binary likelihoods ``(l0, l1)``."""
        shots = snap.extrinsic_llr.shape[0]
        ext_p = 1.0 / (1.0 + np.exp(np.clip(snap.extrinsic_llr, -25.0, 25.0)))
        edge_ratio = np.clip(ext_p / np.maximum(1.0 - ext_p, 1e-9), 1e-4, 1e4)
        l0 = np.ones((shots, self.rounds, self.n_blocks), dtype=float)
        l1 = np.ones((shots, self.rounds, self.n_blocks), dtype=float)

        for e, mem in enumerate(self.edge_members):
            if not mem:
                continue
            r_e = edge_ratio[:, e]
            bg = self.edge_bg[e]
            ps = np.array([self.block_prior[r, b] for r, b in mem], dtype=float)
            s_factors = 1.0 - 2.0 * ps
            excl_s = excluding_products(s_factors[None, :])[0] * (1.0 - 2.0 * bg)
            for idx, (r, b) in enumerate(mem):
                q_other = 0.5 * (1.0 - excl_s[idx])
                p0 = (1.0 - q_other) + q_other * r_e
                p1 = q_other + (1.0 - q_other) * r_e
                norm = np.maximum(p0 + p1, 1e-12)
                l0[:, r, b] = p0 / norm
                l1[:, r, b] = p1 / norm
        return l0, l1

    def pushforward_priors(self, block_ratios: np.ndarray) -> np.ndarray:
        """Map temporal cavity density ratios ``block_ratios`` back to merged DEM edge priors."""
        shots = block_ratios.shape[0]
        p0 = self.block_prior[None, :, :]
        odds = (p0 / (1.0 - p0)) * np.clip(block_ratios, 0.08, 12.0)
        p_blk = np.clip(odds / (1.0 + odds), 1e-6, 0.49)
        out = np.broadcast_to(self.edge_priors[None, :], (shots, self.n_edges)).copy()
        for e, mem in enumerate(self.edge_members):
            if not mem:
                continue
            s_prod = np.ones(shots, dtype=float) * (1.0 - 2.0 * self.edge_bg[e])
            for r, b in mem:
                s_prod *= 1.0 - 2.0 * p_blk[:, r, b]
            out[:, e] = np.clip(0.5 * (1.0 - s_prod), 1e-6, 0.49)
        return out


class TemporalOffSource:
    """Temporally factorized source replacing ``P(z_{1:T})`` with the product of its round marginals."""

    def __init__(self, base_source: Any, rounds: int, p0: float) -> None:
        self.base_source = base_source
        self.rounds = rounds
        self.p0 = p0
        l0 = np.full((1, rounds), 0.5, dtype=float)
        l1 = np.full((1, rounds), 0.5, dtype=float)
        self.round_marginals = np.clip(
            base_source.posteriors(l0, l1)[0], 1e-6, 1.0 - 1e-6
        )

    def posteriors(self, l0: np.ndarray, l1: np.ndarray) -> np.ndarray:
        """Posterior marginals under independent round priors ``self.round_marginals``."""
        p_t = self.round_marginals[None, :]
        w0 = (1.0 - p_t) * l0
        w1 = p_t * l1
        return w1 / np.maximum(w0 + w1, 1e-15)


class ReplayArm:
    """Matched 2-pass density-ratio Exchange + PyMatching decoder arm."""

    def __init__(
        self,
        cm: CircuitModel,
        fit: dict[str, Any],
        temporal_on: bool = True,
        passes: int = 2,
    ) -> None:
        self.cm = cm
        self.fit = fit
        self.temporal_on = temporal_on
        self.passes = passes
        self.rate = float(fit["rate"])
        self.shared_fraction = float(fit.get("shared_fraction", 0.55))
        self.dem = parity_dem(cm, self.rate, self.shared_fraction)
        self.bp = SharedBP(self.dem, max_iter=14, damping=0.35)
        self.kernel = LiftKernel(cm, self.dem, self.rate, self.shared_fraction)
        base_src = build_temporal_source(fit, cm.rounds)
        self.source = (
            base_src
            if temporal_on
            else TemporalOffSource(base_src, cm.rounds, self.rate)
        )

    def decode_batch(
        self, det: np.ndarray
    ) -> tuple[np.ndarray, float]:
        """Decode detector batch ``det`` and return ``(predicted_obs, elapsed_seconds)``."""
        import pymatching
        import stim

        t0 = time.perf_counter()
        shots = det.shape[0]
        priors: np.ndarray | None = None
        for _ in range(self.passes):
            snap = self.bp.run(det, prior_override=priors)
            l0, l1 = self.kernel.lift_evidence(snap)
            flat_l0 = np.transpose(l0, (0, 2, 1)).reshape(-1, self.cm.rounds)
            flat_l1 = np.transpose(l1, (0, 2, 1)).reshape(-1, self.cm.rounds)
            ratios_flat = block_extrinsic(
                self.source, flat_l0, flat_l1, self.cm.rounds, self.rate
            )
            ratios = np.transpose(
                ratios_flat.reshape(shots, self.kernel.n_blocks, self.cm.rounds),
                (0, 2, 1),
            )
            priors = self.kernel.pushforward_priors(ratios)

        final_snap = self.bp.run(det, prior_override=priors)
        comb_llr = np.clip(
            llr(final_snap.prior) + 0.65 * final_snap.extrinsic_llr,
            -25.0,
            25.0,
        )
        comb_p = 1.0 / (1.0 + np.exp(comb_llr))

        preds = np.zeros((shots, self.cm.num_observables), dtype=np.uint8)
        mechs = self.bp.mechs
        for s in range(shots):
            dem_s = stim.DetectorErrorModel()
            ps = comb_p[s]
            for j, (d, o, _) in enumerate(mechs):
                p = float(min(max(ps[j], 1e-9), 0.499))
                t = [stim.target_relative_detector_id(x) for x in d] + [
                    stim.target_logical_observable_id(x) for x in o
                ]
                dem_s.append("error", p, t)
            m = pymatching.Matching.from_detector_error_model(dem_s)
            preds[s] = m.decode(det[s])
        elapsed = time.perf_counter() - t0
        return preds[:, 0], float(elapsed)
