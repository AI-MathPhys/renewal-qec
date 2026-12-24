"""Self-contained, C++-backed two-pass density-ratio Exchange decoder and Markov-surrogate tools.

Supports arbitrary stationary ``BlockHMM`` temporal priors (independent, spatial-only order-0,
exact k-th order Markov surrogates preserving (k+1)-round block marginals, syndrome-calibrated
renewal EdgeHMMs, unconstrained general HMMs, and exact ground-truth oracle priors) inside an
identical two-pass belief-propagation + PyMatching inference engine.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

import numpy as np
from scipy.optimize import minimize
from scipy.special import expit
import stim

from renewal_qec.models import (
    BlockHMM,
    EdgeHMM,
    build_general,
    markov_surrogate,
    stationary_distribution,
)


def _llr(p: np.ndarray | float) -> np.ndarray | float:
    q = np.clip(p, 1e-12, 1.0 - 1e-12)
    return np.log1p(-q) - np.log(q)


def marginal_pair_parameters(probabilities: np.ndarray) -> np.ndarray:
    """Exact two-bit Walsh-Hadamard inversion from [P(00), P(10), P(01), P(11)] to independent
    single-site and simultaneous pair-flip probabilities (p_1, p_2, p_12)."""
    p = np.asarray(probabilities, dtype=float)
    q1 = p[0] - p[1] + p[2] - p[3]
    q2 = p[0] + p[1] - p[2] - p[3]
    q12 = p[0] - p[1] - p[2] + p[3]
    if min(q1, q2, q12) <= 0.0:
        raise ValueError(f"Pair distribution outside positive Fourier chart: {p}")
    r = np.array([q1 * q12 / q2, q2 * q12 / q1, q1 * q2 / q12], dtype=float)
    if np.any(r < -1e-10) or np.any(r > 1.0 + 1e-10):
        raise ValueError(f"Pair distribution has no nonnegative flip factorization: {p}, r={r}")
    return (1.0 - np.sqrt(np.clip(r, 0.0, 1.0))) / 2.0


def stationary_coupled_block(local: EdgeHMM, width: int, theta: float) -> BlockHMM:
    """Construct a strictly stationary singleton (width=1) or comonotonically coupled pair (width=2)
    ``BlockHMM``, solving for the exact stationary joint hidden-state distribution when width=2."""
    bh = BlockHMM.coupled(local, width=width, theta=theta)
    if width == 1:
        return bh
    total_t = bh.matrices.sum(axis=0)
    pi = stationary_distribution(total_t)
    return BlockHMM(bh.matrices.copy(), pi, 2)


def _dem_components(inst: Any) -> list[tuple[tuple[int, ...], tuple[int, ...]]]:
    parts: list[list[Any]] = [[]]
    for t in inst.targets_copy():
        if t.is_separator():
            parts.append([])
        else:
            parts[-1].append(t)
    out = []
    for part in parts:
        ds = tuple(sorted(t.val for t in part if t.is_relative_detector_id()))
        ls = tuple(sorted(t.val for t in part if t.is_logical_observable_id()))
        if ds or ls:
            out.append((ds, ls))
    return out


def _padded_excluding_products(
    values: np.ndarray, positions: np.ndarray, background: np.ndarray
) -> np.ndarray:
    """Vectorized zero-safe leave-one-out products across merged DEM columns."""
    valid = positions >= 0
    v = np.ones(positions.shape, dtype=float)
    v[valid] = values[positions[valid]]
    left = np.concatenate((np.ones((len(v), 1)), np.cumprod(v[:, :-1], axis=1)), axis=1)
    right = np.concatenate((np.cumprod(v[:, :0:-1], axis=1)[:, ::-1], np.ones((len(v), 1))), axis=1)
    result = np.zeros(len(values), dtype=float)
    result[positions[valid]] = (background[:, None] * left * right)[valid]
    return result


@dataclass
class RotatedMemoryCircuit:
    """Stim rotated surface-code circuit with exact per-(round, data_qubit) fault signatures."""

    distance: int
    rounds: int
    p_base: float
    basis: str = "x"

    def __post_init__(self) -> None:
        b = self.basis.lower()
        assert b in ("x", "z")
        self.basis = b
        self.pauli = "Z_ERROR" if b == "x" else "X_ERROR"
        self.base = stim.Circuit.generated(
            f"surface_code:rotated_memory_{b}",
            rounds=self.rounds,
            distance=self.distance,
            after_clifford_depolarization=self.p_base,
            before_measure_flip_probability=self.p_base,
            after_reset_flip_probability=self.p_base,
            before_round_data_depolarization=0.0,
        )
        # Extract data qubit indices in row-major (y, x) order
        coords = self.base.get_final_qubit_coordinates()
        flat = list(self.base.flattened())
        last_m = [inst for inst in flat if inst.name in ("M", "MX", "MZ")][-1]
        data_qs = sorted(
            [t.value for t in last_m.targets_copy()],
            key=lambda q: (coords[q][1], coords[q][0]),
        )
        self.data = data_qs
        self.n = len(data_qs)
        assert self.n == self.distance * self.distance
        self.coords = {q: coords[q][:2] for q in data_qs}

        # Build noiseless probe template locating round-start insertion points (TICK before each round)
        # Match memory_v31 convention: inject data Pauli right before each stabilizer round (T rounds).
        self.signatures: list[tuple[tuple[int, ...], int]] = self._compute_signatures()
        self.num_detectors = int(self.base.num_detectors)
        self.base_dem = self.base.detector_error_model(decompose_errors=True).flattened()

        # Precompute sparse injection matrix over GF(2) for fast vectorized sampling
        self._det_lists = [sig[0] for sig in self.signatures]
        self._obs_arr = np.array([sig[1] for sig in self.signatures], dtype=np.uint8)
        self.base_sampler = self.base.compile_detector_sampler()

    def _compute_signatures(self) -> list[tuple[tuple[int, ...], int]]:
        """Extract exact (detector_tuple, obs_parity) for each (t, site) data-Pauli injection."""
        ideal = stim.Circuit.generated(
            f"surface_code:rotated_memory_{self.basis}",
            rounds=self.rounds,
            distance=self.distance,
        ).flattened()
        # Locate every reset/round boundary where before_round_data_depolarization sits in Stim:
        # In Stim's rotated_memory_{x,z}, each measurement cycle begins right after the initial reset
        # (round 0) and right after each intermediate MR/MRX/MRZ (rounds 1..T-1).
        insert_after: list[int] = []
        for idx, inst in enumerate(ideal):
            if inst.name in ("R", "RX", "RZ") and not insert_after:
                insert_after.append(idx)
            elif inst.name in ("MR", "MRX", "MRZ") and len(insert_after) < self.rounds:
                insert_after.append(idx)
        assert len(insert_after) == self.rounds, (
            f"Found {len(insert_after)} round boundaries, expected {self.rounds}"
        )
        # Single fast tagged-circuit DEM extraction using distinct probabilities? Even safer & exact:
        # Use Stim's FlipSimulator or TableauSimulator? FlipSimulator takes <1 ms for all n*T faults!
        n_total = self.rounds * self.n
        pos_to_t = {pos: t for t, pos in enumerate(insert_after)}
        pauli_char = "Z" if self.basis == "x" else "X"
        sim = stim.FlipSimulator(
            batch_size=n_total,
            disable_stabilizer_randomization=True,
        )
        for idx, inst in enumerate(ideal):
            sim.do(inst)
            if idx in pos_to_t:
                t = pos_to_t[idx]
                for si, q in enumerate(self.data):
                    sim.set_pauli_flip(pauli_char, qubit_index=q, instance_index=t * self.n + si)
        det_mat = sim.get_detector_flips().T   # shape (n_total, n_det)
        obs_mat = sim.get_observable_flips().T  # shape (n_total, n_obs)
        sigs: list[tuple[tuple[int, ...], int]] = []
        for k in range(n_total):
            ds = tuple(int(x) for x in np.flatnonzero(det_mat[k]))
            ob = int(obs_mat[k, 0])
            sigs.append((ds, ob))
        return sigs

    def horizontal_blocks(self, shared: bool) -> tuple[tuple[int, ...], ...]:
        """Disjoint horizontal adjacent pairs per row (+1 singleton per row) if shared, else singletons."""
        if not shared:
            return tuple((i,) for i in range(self.n))
        rows: dict[float, list[tuple[float, int]]] = {}
        for i, q in enumerate(self.data):
            x, y = self.coords[q]
            rows.setdefault(round(y, 3), []).append((x, i))
        blocks: list[tuple[int, ...]] = []
        for y in sorted(rows):
            ordered = [i for _, i in sorted(rows[y])]
            for j in range(0, len(ordered), 2):
                blocks.append(tuple(ordered[j : j + 2]))
        return tuple(blocks)

    def sample(
        self,
        blocks: tuple[tuple[int, ...], ...],
        laws_by_width: dict[int, BlockHMM],
        n_shots: int,
        seed: int,
    ) -> tuple[np.ndarray, np.ndarray]:
        """Sample exact paired (syndromes [n_shots, n_det], observables [n_shots]) uint8 arrays."""
        rng = np.random.default_rng(seed)
        bg_sampler = self.base.compile_detector_sampler(seed=int(rng.integers(0, 2**31 - 1)))
        det_bg, obs_bg = bg_sampler.sample(shots=n_shots, separate_observables=True)
        det = det_bg.astype(np.uint8, copy=True)
        obs = obs_bg[:, 0].astype(np.uint8, copy=True)

        # Sample stationary BlockHMM trajectories vectorized over all blocks of the same width
        z_site = np.zeros((n_shots, self.rounds, self.n), dtype=np.uint8)
        for width in sorted({len(b) for b in blocks}):
            group = [b for b in blocks if len(b) == width]
            law = laws_by_width[width]
            m = len(law.matrices)
            g_len = len(group)
            total_b = n_shots * g_len
            # Flatten joint (symbol, next_state) transition CDF per old state
            flat_t = law.matrices.transpose(1, 0, 2).reshape(law.states, m * law.states)
            cdf_t = np.cumsum(flat_t, axis=1)
            cdf_t[:, -1] = 1.0
            cdf_init = np.cumsum(law.initial)
            cdf_init[-1] = 1.0
            u0 = rng.random(total_b)
            state = np.searchsorted(cdf_init, u0, side="right")
            state = np.minimum(state, law.states - 1)
            sym_out = np.empty((self.rounds, total_b), dtype=np.uint8)
            for t in range(self.rounds):
                u = rng.random(total_b)
                # Vectorized categorical sampling via row CDF comparison
                idx = (cdf_t[state] < u[:, None]).sum(axis=1)
                idx = np.minimum(idx, m * law.states - 1)
                sym_out[t] = idx // law.states
                state = idx % law.states
            sym_out = sym_out.reshape(self.rounds, n_shots, g_len).transpose(1, 0, 2)
            for gi, sites in enumerate(group):
                for ki, s_idx in enumerate(sites):
                    z_site[:, :, s_idx] = (sym_out[:, :, gi] >> ki) & 1

        # XOR injected data-qubit signatures onto background detections/observables
        z_flat = z_site.reshape(n_shots, self.rounds * self.n)
        for k in range(self.rounds * self.n):
            active = np.flatnonzero(z_flat[:, k])
            if not len(active):
                continue
            ds = self._det_lists[k]
            for d_id in ds:
                det[active, d_id] ^= 1
            if self._obs_arr[k]:
                obs[active] ^= 1
        return det, obs


def build_spatial_dem(
    circuit: RotatedMemoryCircuit,
    blocks: tuple[tuple[int, ...], ...],
    laws_by_width: dict[int, BlockHMM],
) -> stim.DetectorErrorModel:
    """Build decomposed circuit DEM augmenting background with exact per-round block marginals."""
    out = stim.DetectorErrorModel()
    for inst in circuit.base_dem:
        out.append(inst)
    margs = {w: laws_by_width[w].marginals(circuit.rounds) for w in laws_by_width}
    # Add single-qubit and decomposed pair generator mechanisms
    for sites in blocks:
        w = len(sites)
        mg = margs[w]
        for t in range(circuit.rounds):
            if w == 1:
                p1 = float(np.clip(mg[t, 1], 0.0, 0.499999))
                if p1 > 0.0:
                    ds, ob = circuit.signatures[t * circuit.n + sites[0]]
                    tgs = [stim.target_relative_detector_id(d) for d in ds]
                    if ob:
                        tgs.append(stim.target_logical_observable_id(0))
                    if tgs:
                        out.append("error", p1, tgs)
            else:
                p1, p2, p12 = marginal_pair_parameters(mg[t])
                s0 = circuit.signatures[t * circuit.n + sites[0]]
                s1 = circuit.signatures[t * circuit.n + sites[1]]
                for pr, (ds, ob) in ((p1, s0), (p2, s1)):
                    pr = float(np.clip(pr, 0.0, 0.499999))
                    if pr > 0.0:
                        tgs = [stim.target_relative_detector_id(d) for d in ds]
                        if ob:
                            tgs.append(stim.target_logical_observable_id(0))
                        if tgs:
                            out.append("error", pr, tgs)
                p12 = float(np.clip(p12, 0.0, 0.499999))
                if p12 > 0.0:
                    d_xor = sorted(set(s0[0]) ^ set(s1[0]))
                    ob_xor = s0[1] ^ s1[1]
                    if len(d_xor) <= 2:
                        tgs = [stim.target_relative_detector_id(d) for d in d_xor]
                        if ob_xor:
                            tgs.append(stim.target_logical_observable_id(0))
                        if tgs:
                            out.append("error", p12, tgs)
                    else:
                        # Decompose into two graphlike single-qubit targets separated by ^
                        tgs0 = [stim.target_relative_detector_id(d) for d in s0[0]]
                        if s0[1]:
                            tgs0.append(stim.target_logical_observable_id(0))
                        tgs1 = [stim.target_relative_detector_id(d) for d in s1[0]]
                        if s1[1]:
                            tgs1.append(stim.target_logical_observable_id(0))
                        tgs = tgs0 + [stim.target_separator()] + tgs1
                        out.append("error", p12, tgs)
    return _merge_parity_dem(out)


def _merge_parity_dem(dem: stim.DetectorErrorModel) -> stim.DetectorErrorModel:
    """Combine identical error mechanisms by exact independent XOR probability, keeping decomposition."""
    merged: dict[tuple[tuple[int, ...], int], tuple[float, list[tuple[tuple[int, ...], tuple[int, ...]]]]] = {}
    out = stim.DetectorErrorModel()
    for inst in dem.flattened():
        if inst.type == "detector" or inst.type == "logical_observable":
            out.append(inst)
            continue
        if inst.type != "error":
            continue
        p = float(inst.args_copy()[0])
        if p <= 0.0:
            continue
        comps = _dem_components(inst)
        ds: set[int] = set()
        ob = 0
        for h, l in comps:
            ds.symmetric_difference_update(h)
            for lv in l:
                ob ^= 1
        if not ds and not ob:
            continue
        key = (tuple(sorted(ds)), ob)
        if key in merged:
            op, ocomps = merged[key]
            # Prefer shorter decomposition if available
            best_c = comps if len(comps) < len(ocomps) else ocomps
            merged[key] = (op + p - 2.0 * op * p, best_c)
        else:
            merged[key] = (p, comps)
    # Preserve insertion order for all unique detector supports (exact invariance for d >= 5),
    # while ordering any opposite-observable pair sharing identical detector support (e.g.
    # d = 3 shared X where d_eff = 2) with lower probability first so BeliefMatching's
    # last-write-wins column merge retains the Bayes-optimal (higher-probability) observable.
    by_ds: dict[tuple[int, ...], list[tuple[tuple[tuple[int, ...], int], tuple[float, list]]]] = {}
    for k, val in merged.items():
        by_ds.setdefault(k[0], []).append((k, val))
    ordered_items = []
    for ds_k, grp in by_ds.items():
        if len(grp) > 1:
            grp.sort(key=lambda kv: kv[1][0])
        ordered_items.extend(grp)
    for (_, _), (p, comps) in ordered_items:
        p = float(np.clip(p, 1e-12, 0.499999))
        tgs = []
        for ci, (h, l) in enumerate(comps):
            if ci > 0:
                tgs.append(stim.target_separator())
            for d in h:
                tgs.append(stim.target_relative_detector_id(d))
            for lv in l:
                tgs.append(stim.target_logical_observable_id(lv))
        out.append("error", p, tgs)
    return out


class FastLiftKernel:
    """Exact leave-one-out generator cavity marginals for any stationary ``BlockHMM``."""

    def __init__(self, law: BlockHMM, rounds: int) -> None:
        self.law = law
        self.rounds = rounds
        self.is_memoryless = (law.states == 1)
        marginal = law.marginals(rounds)
        self.masks = np.array([1] if law.width == 1 else [1, 2, 3], dtype=int)
        self.p = (
            marginal[:, 1, None].copy()
            if law.width == 1
            else np.array([marginal_pair_parameters(row) for row in marginal], dtype=float)
        )
        self.bits = (np.arange(1 << len(self.masks))[:, None] >> np.arange(len(self.masks))) & 1
        self.symbol = np.bitwise_xor.reduce(self.bits * self.masks, axis=1)
        self.config = np.prod(
            np.where(self.bits[None, :, :], self.p[:, None, :], 1.0 - self.p[:, None, :]),
            axis=-1,
        )
        self.q0 = np.stack(
            [self.config[:, self.symbol == z].sum(axis=-1) for z in range(1 << law.width)],
            axis=-1,
        )
        if np.any(self.q0 <= 0.0):
            raise ValueError("Lift requires full single-round symbol support")
        if not np.allclose(self.q0, marginal, atol=1e-12, rtol=1e-11):
            raise ArithmeticError("Spatial generator law does not match block marginals")

    def cavity(self, incoming: np.ndarray) -> np.ndarray:
        if self.is_memoryless:
            return np.broadcast_to(self.p, incoming.shape).copy()
        batch, length, width = incoming.shape
        likelihood = np.stack([expit(incoming), expit(-incoming)], axis=-1)
        weights = np.broadcast_to(self.config, (batch, *self.config.shape)).copy()
        for j in range(width):
            weights *= likelihood[:, :, j, :][:, :, self.bits[:, j]]
        n_sym = 1 << self.law.width
        q = np.stack(
            [weights[:, :, self.symbol == z].sum(axis=-1) for z in range(n_sym)],
            axis=-1,
        )
        evidence = np.maximum(q, 1e-300) / self.q0[None, :, :]
        alpha = np.zeros((length + 1, batch, self.law.states), dtype=float)
        alpha[0] = self.law.initial
        for t in range(length):
            nxt = sum(self.law.right(alpha[t], z) * evidence[:, t, z, None] for z in range(n_sym))
            scale = nxt.sum(axis=1, keepdims=True)
            # Zero-guard fallback for extreme clipped evidence on hard dead-time transitions
            bad = scale[:, 0] <= 1e-300
            if np.any(bad):
                nxt[bad] = self.law.initial
                scale[bad] = 1.0
            alpha[t + 1] = nxt / scale
        beta = np.ones((batch, self.law.states), dtype=float)
        response = np.empty_like(evidence)
        for t in range(length - 1, -1, -1):
            for z in range(n_sym):
                response[:, t, z] = (self.law.right(alpha[t], z) * beta).sum(axis=-1) / self.q0[t, z]
            nb = sum(self.law.left(beta, z) * evidence[:, t, z, None] for z in range(n_sym))
            scale = nb.sum(axis=1, keepdims=True)
            bad = scale[:, 0] <= 1e-300
            if np.any(bad):
                nb[bad] = 1.0
                scale[bad] = 1.0
            beta = nb / scale
        result = np.empty_like(incoming)
        for j in range(width):
            w = response[:, :, self.symbol] * self.config[None, :, :]
            for k in range(width):
                if k != j:
                    w *= likelihood[:, :, k, :][:, :, self.bits[:, k]]
            zero = w[:, :, self.bits[:, j] == 0].sum(axis=-1)
            one = w[:, :, self.bits[:, j] == 1].sum(axis=-1)
            denom = zero + one
            result[:, :, j] = np.where(denom > 1e-300, one / np.maximum(denom, 1e-300), self.p[None, :, j])
        return np.clip(result, 1e-12, 1.0 - 1e-12)


class FastExchange:
    """Two-pass density-ratio BP + exact BlockHMM cavity + PyMatching readout."""

    def __init__(
        self,
        circuit: RotatedMemoryCircuit,
        blocks: tuple[tuple[int, ...], ...],
        laws_by_width: dict[int, BlockHMM],
        iterations: int = 20,
        always_pass2: bool = True,
        msg_damping: float = 1.0,
    ) -> None:
        from beliefmatching import BeliefMatching
        from beliefmatching.belief_matching import create_decoder
        import pymatching

        self._pm = pymatching
        self.always_pass2 = always_pass2
        self.msg_damping = float(msg_damping)
        self.dem = build_spatial_dem(circuit, blocks, laws_by_width)
        bm = BeliefMatching(
            self.dem,
            max_bp_iters=iterations,
            bp_method="product_sum",
            schedule="parallel",
            omp_thread_count=1,
        )
        self.m = bm._matrices
        self.bp1 = bm._bpd
        self.bp2 = create_decoder(
            pcm=self.m.check_matrix,
            priors=self.m.priors,
            max_iter=iterations,
            bp_method="product_sum",
            schedule="parallel",
            omp_thread_count=1,
            input_vector_type="syndrome",
        )
        self.prior_llr = _llr(self.m.priors)

        # Map support tuple -> column index
        mapping: dict[tuple[int, ...], tuple[int, int]] = {}
        cm_csc = self.m.check_matrix.tocsc()
        om_csc = self.m.observables_matrix.tocsc()
        for j in range(cm_csc.shape[1]):
            ds = tuple(int(r) for r in cm_csc.indices[cm_csc.indptr[j] : cm_csc.indptr[j + 1]])
            ob = int(om_csc.data[om_csc.indptr[j] : om_csc.indptr[j + 1]].sum() % 2)
            mapping[ds] = (j, ob)

        self.background_char = np.ones(len(self.m.priors), dtype=float)
        for inst in circuit.base_dem:
            if inst.type != "error":
                continue
            ds_set: set[int] = set()
            for h, _ in _dem_components(inst):
                ds_set.symmetric_difference_update(h)
            if not ds_set:
                continue
            j, _ = mapping[tuple(sorted(ds_set))]
            self.background_char[j] *= 1.0 - 2.0 * float(inst.args_copy()[0])

        self.groups: list[tuple[FastLiftKernel, np.ndarray]] = []
        reconstructed = self.background_char.copy()
        for width in sorted({len(b) for b in blocks}):
            group = [b for b in blocks if len(b) == width]
            kernel = FastLiftKernel(laws_by_width[width], circuit.rounds)
            indices = np.full((len(group), circuit.rounds, len(kernel.masks)), -1, dtype=int)
            for b_idx, sites in enumerate(group):
                for t in range(circuit.rounds):
                    for a_idx, mask in enumerate(kernel.masks):
                        ds_set = set()
                        lbl = 0
                        for k_idx, site in enumerate(sites):
                            if (mask >> k_idx) & 1:
                                h, l = circuit.signatures[t * circuit.n + site]
                                ds_set.symmetric_difference_update(h)
                                lbl ^= l
                        if not ds_set and not lbl:
                            continue
                        j, _ = mapping[tuple(sorted(ds_set))]
                        indices[b_idx, t, a_idx] = j
                        reconstructed[j] *= 1.0 - 2.0 * kernel.p[t, a_idx]
            self.groups.append((kernel, indices))

        self.reconstruction_error = float(np.max(np.abs((1.0 - reconstructed) / 2.0 - self.m.priors)))
        if self.reconstruction_error > 1e-10:
            raise ArithmeticError(f"Source/background merge mismatch: {self.reconstruction_error}")

        self.offsets = np.cumsum([0] + [idx.size for _, idx in self.groups])
        self.indices = np.concatenate([idx.ravel() for _, idx in self.groups])
        self.base_generators = np.concatenate(
            [np.broadcast_to(k.p, idx.shape).ravel() for k, idx in self.groups]
        )
        columns: dict[int, list[int]] = {}
        for j, col in enumerate(self.indices):
            if col >= 0:
                columns.setdefault(int(col), []).append(j)
        self.columns = [(col, np.array(ids, dtype=int)) for col, ids in sorted(columns.items())]
        max_len = max((len(ids) for _, ids in self.columns), default=1)
        self.positions = np.full((len(self.columns), max_len), -1, dtype=int)
        for r_idx, (_, ids) in enumerate(self.columns):
            self.positions[r_idx, : len(ids)] = ids
        self.column_background = np.array(
            [self.background_char[col] for col, _ in self.columns], dtype=float
        )
        self.all_memoryless = all(k.is_memoryless for k, _ in self.groups)

    def _merged(self, generators: np.ndarray) -> np.ndarray:
        ch = self.background_char.copy()
        valid = self.indices >= 0
        np.multiply.at(ch, self.indices[valid], (1.0 - 2.0 * generators)[valid])
        return np.clip((1.0 - ch) / 2.0, 1e-12, 1.0 - 1e-12)

    def _cavity_from_llrs(
        self, post_llrs: np.ndarray, chan_llrs: np.ndarray, prev_generators: np.ndarray
    ) -> tuple[np.ndarray, np.ndarray]:
        clipped = np.clip(post_llrs - chan_llrs, -35.0, 35.0)
        others = _padded_excluding_products(
            1.0 - 2.0 * prev_generators, self.positions, self.column_background
        )
        valid = self.indices >= 0
        j = np.maximum(self.indices, 0)
        arg = np.tanh(clipped[j] / 2.0) * np.clip(others, -1.0, 1.0)
        incoming = 2.0 * np.arctanh(np.clip(arg, -1.0 + 1e-15, 1.0 - 1e-15))
        incoming[~valid] = 0.0
        pieces = []
        for a, (kernel, indices) in enumerate(self.groups):
            sl = slice(self.offsets[a], self.offsets[a + 1])
            cav = kernel.cavity(incoming[sl].reshape(indices.shape))
            if self.msg_damping < 1.0:
                l_cav = _llr(cav)
                l_base = _llr(kernel.p)[None, :, :]
                cav = expit(-(l_base + self.msg_damping * (l_cav - l_base)))
            pieces.append(cav.ravel())
        gens = np.concatenate(pieces)
        return self._merged(gens), gens

    def _match_from_llrs(self, syndrome: np.ndarray, llrs: np.ndarray) -> int:
        with np.errstate(over="ignore"):
            probs = 1.0 / (1.0 + np.exp(np.clip(llrs, -40.0, 40.0)))
        ep = np.clip(self.m.hyperedge_to_edge_matrix @ probs, 1e-14, 1.0 - 1e-14)
        mg = self._pm.Matching.from_check_matrix(
            self.m.edge_check_matrix,
            weights=-np.log(ep),
            faults_matrix=self.m.edge_observables_matrix,
            use_virtual_boundary_node=True,
        )
        return int(mg.decode(syndrome)[0])

    def pass1_batch(self, syndromes: np.ndarray) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
        """Run pass-1 BP once per shot so priors sharing identical single-round marginals reuse it."""
        n_shots = len(syndromes)
        n_vars = len(self.m.priors)
        llrs = np.empty((n_shots, n_vars), dtype=float)
        conv = np.zeros(n_shots, dtype=bool)
        obs_if_conv = np.zeros(n_shots, dtype=np.uint8)
        for i in range(n_shots):
            y = np.ascontiguousarray(syndromes[i], dtype=np.uint8)
            if not y.any():
                conv[i] = True
                obs_if_conv[i] = 0
                llrs[i] = self.prior_llr
                continue
            x1 = np.asarray(self.bp1.decode(y), dtype=np.uint8)
            llrs[i] = np.asarray(self.bp1.log_prob_ratios, dtype=float)
            c1 = bool(self.bp1.converge)
            conv[i] = c1
            if c1:
                obs_if_conv[i] = int((self.m.observables_matrix @ x1)[0] % 2)
        return self.m.priors.copy(), llrs, conv, obs_if_conv

    def decode_one(
        self,
        syndrome: np.ndarray,
        pass1_item: tuple[np.ndarray, bool, int] | None = None,
    ) -> int:
        y = np.ascontiguousarray(syndrome, dtype=np.uint8)
        if not y.any():
            return 0
        if pass1_item is not None:
            llrs1, conv1, obs1 = pass1_item
        else:
            x1 = np.asarray(self.bp1.decode(y), dtype=np.uint8)
            llrs1 = np.asarray(self.bp1.log_prob_ratios, dtype=float)
            conv1 = bool(self.bp1.converge)
            obs1 = int((self.m.observables_matrix @ x1)[0] % 2) if conv1 else 0

        if self.all_memoryless:
            if conv1:
                return obs1
            return self._match_from_llrs(y, llrs1)

        if conv1 and not self.always_pass2:
            return obs1

        q1, g1 = self._cavity_from_llrs(llrs1, self.prior_llr, self.base_generators)
        self.bp2.update_channel_probs(q1)
        x2 = np.asarray(self.bp2.decode(y), dtype=np.uint8)
        llrs2 = np.asarray(self.bp2.log_prob_ratios, dtype=float)
        conv2 = bool(self.bp2.converge)
        if conv2:
            return int((self.m.observables_matrix @ x2)[0] % 2)
        q2, _ = self._cavity_from_llrs(llrs2, _llr(q1), g1)
        ratios = llrs2 + (_llr(q2) - _llr(q1))
        return self._match_from_llrs(y, ratios)

    def decode_batch(
        self,
        syndromes: np.ndarray,
        pass1_cache: tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray] | None = None,
    ) -> np.ndarray:
        out = np.empty(len(syndromes), dtype=np.uint8)
        if pass1_cache is not None:
            ref_priors, llrs_all, conv_all, obs_all = pass1_cache
            if ref_priors.shape != self.m.priors.shape or not np.allclose(
                ref_priors, self.m.priors, atol=1e-11, rtol=1e-10
            ):
                raise ValueError("pass1_cache priors do not match decoder single-round priors")
            for i in range(len(syndromes)):
                out[i] = self.decode_one(
                    syndromes[i], (llrs_all[i], bool(conv_all[i]), int(obs_all[i]))
                )
            return out
        for i in range(len(syndromes)):
            out[i] = self.decode_one(syndromes[i])
        return out


def fit_syndrome_only_renewal_and_hmm(
    circ_cal: RotatedMemoryCircuit,
    blocks_cal: tuple[tuple[int, ...], ...],
    y_cal: np.ndarray,
    max_lag: int,
    shared: bool,
    seed: int = 0,
) -> tuple[dict[int, BlockHMM], dict[int, BlockHMM], dict[str, Any]]:
    """Strictly unlabeled syndrome-only parity-moment calibration on a 2D rotated surface code.

    Generalizes Proposition S7 to arbitrary 2D stabilizer overlap masks ``(width, u, v, k)``:
    for any two interior detectors ``(d1, t)`` and ``(d2, t+k)`` overlapping on a subset of
    independent blocks, exact block-spin ratios ``E[chi_B(u,t) chi_B(v,t+k)] / (E[chi_B(u)] E[chi_B(v)])``
    cancel all non-overlapping blocks and isolate ``(p, h, theta)`` from unlabeled syndromes alone.
    """
    n_det = circ_cal.num_detectors
    bg_s = np.ones(n_det, dtype=float)
    det_to_ts: list[list[tuple[int, int]]] = [[] for _ in range(n_det)]
    for t in range(circ_cal.rounds):
        for s in range(circ_cal.n):
            for d_id in circ_cal.signatures[t * circ_cal.n + s][0]:
                det_to_ts[d_id].append((t, s))

    site_to_blk: dict[int, tuple[int, int, int]] = {}
    for bi, sites in enumerate(blocks_cal):
        for ki, s in enumerate(sites):
            site_to_blk[s] = (bi, ki, len(sites))

    # Collect interior single-round detectors (weight 2 or 4)
    int_dets: list[tuple[int, int, tuple[int, ...]]] = []
    for d_id in range(n_det):
        ts = det_to_ts[d_id]
        if len(ts) in (2, 4) and len({t for t, _ in ts}) == 1:
            t_d = ts[0][0]
            if 1 <= t_d <= circ_cal.rounds - 2:
                int_dets.append((d_id, t_d, tuple(sorted(s for _, s in ts))))

    pair_bg_err: dict[tuple[int, int], list[float]] = {}
    for inst in circ_cal.base_dem:
        if inst.type != "error":
            continue
        p = float(inst.args_copy()[0])
        ds_set: set[int] = set()
        for h, _ in _dem_components(inst):
            ds_set.symmetric_difference_update(h)
        ds = sorted(ds_set)
        for d_id in ds:
            bg_s[d_id] *= 1.0 - 2.0 * p
        if len(ds) >= 2:
            for i in range(len(ds)):
                for j in range(i + 1, len(ds)):
                    pair_bg_err.setdefault((ds[i], ds[j]), []).append(p)

    def bg_pair(a: int, b: int) -> float:
        lo, hi = (a, b) if a < b else (b, a)
        val = bg_s[lo] * bg_s[hi]
        for p in pair_bg_err.get((lo, hi), ()):
            f = 1.0 - 2.0 * p
            if abs(f) > 1e-12:
                val /= f * f
        return val

    spins = 1.0 - 2.0 * y_cal.astype(np.float64)
    emp_m = spins.mean(axis=0)
    by_supp_t = {(supp, t_d): d_id for d_id, t_d, supp in int_dets}
    supps = sorted({supp for _, _, supp in int_dets})

    def supp_masks(supp: tuple[int, ...]) -> dict[int, tuple[int, int]]:
        """Map block_idx -> (width, bitmask) for qubits in supp."""
        bm: dict[int, tuple[int, int]] = {}
        for q in supp:
            bi, ki, w = site_to_blk[q]
            prev = bm.get(bi, (w, 0))[1]
            bm[bi] = (w, prev | (1 << ki))
        return bm

    smasks = {s: supp_masks(s) for s in supps}

    # 1. Single-detector expectations grouped by (n_single_masks, n_pair_masks)
    single_groups: dict[tuple[int, int], list[float]] = {}
    for d_id, _, supp in int_dets:
        bm = smasks[supp]
        ns = sum(1 for w, mk in bm.values() if mk in (1, 2))
        np_ = sum(1 for w, mk in bm.values() if w == 2 and mk == 3)
        single_groups.setdefault((ns, np_), []).append(emp_m[d_id] / bg_s[d_id])
    emp_single = [(ns, np_, float(np.mean(v)), len(v)) for (ns, np_), v in sorted(single_groups.items())]

    # 2. Equal-time & lagged cross-check (and distinct-check) ratios grouped by canonical overlap signature!
    # Also include same-check lag >= 2 (since background has dt <= 1, bg_pair is strictly exact!)
    ratio_groups: dict[tuple[tuple[tuple[int, int, int], ...], int], list[float]] = {}
    for s1 in supps:
        bm1 = smasks[s1]
        for s2 in supps:
            bm2 = smasks[s2]
            ov = sorted(set(bm1) & set(bm2))
            if not ov:
                continue
            # Canonicalize (width, u, v): swap u,v symmetry on pair bits (1 <-> 2)
            def canon_uv(w: int, u: int, v: int) -> tuple[int, int, int]:
                if w == 1:
                    return (1, 1, 1)
                if u == 2:
                    u, v = 1, (2 if v == 1 else (1 if v == 2 else 3))
                return (2, u, v)
            sig = tuple(sorted(canon_uv(bm1[b][0], bm1[b][1], bm2[b][1]) for b in ov))
            k_start = 0 if (s1 < s2) else 1
            if s1 == s2:
                k_start = 1
            for k in range(k_start, max_lag + 2):
                for t in range(1, circ_cal.rounds - 1 - k):
                    d1 = by_supp_t.get((s1, t))
                    d2 = by_supp_t.get((s2, t + k))
                    if d1 is None or d2 is None:
                        continue
                    num = float(np.mean(spins[:, d1] * spins[:, d2])) / bg_pair(d1, d2)
                    den = (emp_m[d1] / bg_s[d1]) * (emp_m[d2] / bg_s[d2])
                    if abs(den) > 1e-6:
                        ratio_groups.setdefault((sig, k), []).append(num / den)

    # Collapse to compact list: (sig_tuple, k, mean_ratio, weight)
    emp_ratios = [
        (sig, k, float(np.mean(vals)), min(float(len(vals)), 50.0))
        for (sig, k), vals in sorted(ratio_groups.items())
    ]
    needed_lags = max_lag + 1
    # Sign table for width=2 masks u in {1,2,3} and symbols z in {0,1,2,3}
    _sgn2 = np.array([
        [1, -1, 1, -1],   # u=1
        [1, 1, -1, -1],   # u=2
        [1, -1, -1, 1],   # u=3
    ], dtype=float)

    def _bh_loss(local: EdgeHMM, theta: float) -> float:
        p = float(local.initial @ local.transitions[1].sum(axis=1))
        if not (1e-4 < p < 0.25):
            return 1e6
        m1 = 1.0 - 2.0 * p
        # Single-site lag-k spin ratios
        t1_all = local.transitions.sum(axis=0)
        s1_mat = local.transitions[0] - local.transitions[1]
        v1 = local.initial @ s1_mat
        r1_k = {0: 1.0 / max(m1 * m1, 1e-10)}
        for k in range(1, needed_lags + 1):
            r1_k[k] = float((v1 @ s1_mat).sum()) / max(m1 * m1, 1e-10)
            v1 = v1 @ t1_all

        if shared:
            bh2 = stationary_coupled_block(local, 2, theta)
            m2 = bh2.matrices  # [4, S, S]
            t2_all = m2.sum(axis=0)
            s2_mats = {u: np.tensordot(_sgn2[u - 1], m2, axes=([0], [0])) for u in (1, 2, 3)}
            e2 = {u: float((bh2.initial @ s2_mats[u]).sum()) for u in (1, 2, 3)}
            mp = e2[3]
            # Precompute lag-k powers via iterative left multiplication for u in (1, 3)
            r2_uvk: dict[tuple[int, int, int], float] = {}
            for u in (1, 3):
                for v in (1, 2, 3):
                    # lag 0: chi(u) * chi(v) = chi(u ^ v)
                    uv = u ^ v
                    e_uv = 1.0 if uv == 0 else e2[uv]
                    r2_uvk[(u, v, 0)] = e_uv / max(e2[u] * e2[v], 1e-10)
                vec = bh2.initial @ s2_mats[u]
                for k in range(1, needed_lags + 1):
                    for v in (1, 2, 3):
                        r2_uvk[(u, v, k)] = float((vec @ s2_mats[v]).sum()) / max(e2[u] * e2[v], 1e-10)
                    vec = vec @ t2_all
        else:
            mp = m1 * m1
            r2_uvk = {}

        loss = 0.0
        for ns, np_, tgt, wt in emp_single:
            pred = (m1 ** ns) * (mp ** np_)
            loss += wt * 4.0 * (pred - tgt) ** 2
        for sig, k, tgt, wt in emp_ratios:
            pred = 1.0
            for w, u, v in sig:
                pred *= r1_k[k] if w == 1 else r2_uvk[(u, v, k)]
            loss += wt * (pred - tgt) ** 2
        return float(loss)

    rng = np.random.default_rng(seed)
    n_states = max_lag + 1

    # 1. Fit capped renewal EdgeHMM (+ theta if shared)
    best_ren = (1e18, None, 0.0)
    starts = [
        np.r_[np.full(n_states - 1, -1.0), -3.5],
        np.r_[np.full(max(0, n_states - 2), -7.0), 1.0, -4.5],
        np.r_[-0.4, np.full(max(0, n_states - 2), -2.2), -4.0][:n_states],
    ]
    for _ in range(3):
        starts.append(rng.normal(loc=-2.0, scale=2.0, size=n_states))
    for st in starts:
        x0 = np.r_[st, 0.2] if shared else st
        def ren_obj(x):
            h = np.clip(expit(np.clip(x[:n_states], -12.0, 5.0)), 0.0, 0.96)
            h[-1] = max(h[-1], 1e-4)
            th = float(min(expit(np.clip(x[-1], -8.0, 4.0)), 0.90)) if shared else 0.0
            try:
                return _bh_loss(EdgeHMM.from_renewal(h), th)
            except Exception:
                return 1e6
        res = minimize(ren_obj, x0, method="Nelder-Mead", options={"maxiter": 400, "xatol": 2e-3})
        if res.fun < best_ren[0]:
            h = np.clip(expit(np.clip(res.x[:n_states], -12.0, 5.0)), 0.0, 0.96)
            h[-1] = max(h[-1], 1e-4)
            th = float(min(expit(np.clip(res.x[-1], -8.0, 4.0)), 0.90)) if shared else 0.0
            best_ren = (float(res.fun), EdgeHMM.from_renewal(h), th)

    _, ren_local, ren_theta = best_ren
    assert ren_local is not None

    # 2. Fit unconstrained n_states-state general EdgeHMM (+ theta) on the exact same loss
    from renewal_qec.models import encode_general
    n_hmm_p = n_states + 2 * n_states * (n_states - 1)
    warm = encode_general(ren_local, smoothing=1e-3)
    th_logit = float(np.log(max(ren_theta, 0.05) / max(1.0 - ren_theta, 0.05)))
    best_hmm = (1e18, None, 0.0)
    for trial in range(3):
        xp = (warm + rng.normal(0.0, 0.15, size=n_hmm_p)) if trial == 0 else (rng.normal(0.0, 1.2, size=n_hmm_p))
        if trial > 0:
            xp[:n_states] -= 2.0
        x0 = np.r_[xp, th_logit] if shared else xp
        bnds = [(-12.0, 12.0)] * n_hmm_p + ([(-8.0, 4.0)] if shared else [])
        def hmm_obj(x):
            th = float(min(expit(np.clip(x[-1], -8.0, 4.0)), 0.90)) if shared else 0.0
            try:
                return _bh_loss(build_general(np.clip(x[:n_hmm_p], -12.0, 12.0), n_states), th)
            except Exception:
                return 1e6
        res = minimize(hmm_obj, x0, method="L-BFGS-B", bounds=bnds, options={"maxiter": 60})
        if res.fun < best_hmm[0]:
            th = float(min(expit(np.clip(res.x[-1], -8.0, 4.0)), 0.90)) if shared else 0.0
            best_hmm = (float(res.fun), build_general(np.clip(res.x[:n_hmm_p], -12.0, 12.0), n_states), th)

    _, hmm_local, hmm_theta = best_hmm
    assert hmm_local is not None

    widths = sorted({len(b) for b in blocks_cal})
    ren_laws = {w: stationary_coupled_block(ren_local, w, ren_theta) for w in widths}
    hmm_laws = {w: stationary_coupled_block(hmm_local, w, hmm_theta) for w in widths}
    diag = {
        "n_ratio_groups": len(emp_ratios),
        "max_observed_lag": max((row[1] for row in emp_ratios), default=0),
        "ren_loss": best_ren[0],
        "ren_hazards": [float(x) for x in ren_local.transitions[1].sum(axis=1)],
        "ren_theta": ren_theta,
        "hmm_loss": best_hmm[0],
        "hmm_rate": float(hmm_local.initial @ hmm_local.transitions[1].sum(axis=1)),
        "hmm_theta": hmm_theta,
    }
    return ren_laws, hmm_laws, diag
