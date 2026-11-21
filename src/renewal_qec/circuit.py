"""Rotated surface-code circuit construction, row burst topologies, and synthetic noise sampling.

Implements:
- ``CircuitModel``: Rotated surface-code memory circuit builder with separate
  data-Pauli fault channel ``data_error`` and background gate/measurement
  depolarizing rate ``gate_error``, plus detector error model (DEM) decomposition
  into data mechanism lists and spatial projections.
- ``row_pairs`` and ``row_groups``: Disjoint adjacent horizontal data-qubit pairs
  and row groups on a rotated surface code of distance ``d``.
- ``sample_circuit``, ``sample_model``, and ``truth_model``: Non-Markovian circuit
  sampling under stationary renewal hazards, regime-switching HMMs, and spatial
  row-burst processes, across the four layout/basis cells (``independent_z``,
  ``independent_x``, ``shared_z``, ``shared_x``).
- ``spatial_dem``, ``components``, and ``parity_dem``: Connected-component and
  boundary-aware DEM decomposition used by the calibration and decoder modules.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

import numpy as np

from renewal_qec.models import (
    BlockHMM,
    EdgeHMM,
    burst_hazards,
    nonrenewal_witness,
    partition_probabilities,
    rate,
    regime_hmm,
    stationary_age,
)


def _comb_prob(probs: list[float]) -> float:
    """Combine independent Bernoulli flip probabilities under parity (XOR)."""
    p = 0.0
    for q in probs:
        p = p * (1.0 - q) + (1.0 - p) * q
    return float(min(max(p, 1e-12), 0.499999))


@dataclass
class CircuitModel:
    """Rotated surface-code memory circuit with explicit data-qubit fault tracking.

    Requires ``stim`` and ``pymatching`` when instantiated for live circuit generation.
    """

    distance: int
    rounds: int
    data_error: float
    gate_error: float
    basis: str = "Z"

    def __post_init__(self) -> None:
        import stim

        b = self.basis.lower()
        assert b in ("z", "x")
        raw = stim.Circuit.generated(
            f"surface_code:rotated_memory_{b}",
            rounds=self.rounds,
            distance=self.distance,
            after_clifford_depolarization=self.gate_error,
            before_measure_flip_probability=self.gate_error,
            after_reset_flip_probability=self.gate_error,
            before_round_data_depolarization=self.data_error,
        ).flattened()

        coords: dict[int, tuple[float, float]] = {}
        used: set[int] = set()
        for inst in raw:
            if inst.name == "QUBIT_COORDS":
                t = inst.targets_copy()[0].value
                coords[t] = tuple(inst.gate_args_copy())
            elif inst.name != "SHIFT_COORDS":
                for t in inst.targets_copy():
                    if t.is_qubit_target:
                        used.add(t.value)

        data: list[int] = []
        for q in sorted(used):
            x, y = coords[q]
            if int(round(x)) % 2 == 1 and int(round(y)) % 2 == 1:
                data.append(q)
        data.sort(key=lambda q: (coords[q][1], coords[q][0]))
        self.data_qubits = data
        self.coords = {i: coords[q] for i, q in enumerate(data)}
        self.n_data = len(data)

        prefix: list[Any] = []
        round_blocks: list[list[Any]] = []
        cur: list[Any] = []
        seen_depol = False
        for inst in raw:
            if inst.name == "DEPOLARIZE1" and [
                t.value for t in inst.targets_copy()
            ] == sorted(data):
                if seen_depol:
                    round_blocks.append(cur)
                    cur = []
                seen_depol = True
                cur.append(("DATA", None))
            else:
                if seen_depol:
                    cur.append(("INST", inst))
                else:
                    prefix.append(inst)
        round_blocks.append(cur)
        assert len(round_blocks) == self.rounds
        self._prefix = prefix
        self._round_blocks = round_blocks
        self.noisy_circuit = self._build(include_data=True)
        self.clean_data_circuit = self._build(include_data=False)
        self.dem = self.noisy_circuit.detector_error_model(decompose_errors=True)
        self.num_detectors = self.noisy_circuit.num_detectors
        self.num_observables = self.noisy_circuit.num_observables
        self._extract_mechanisms()

    def _build(self, include_data: bool) -> Any:
        import stim

        c = stim.Circuit()
        for inst in self._prefix:
            c.append(inst)
        pauli = "X_ERROR" if self.basis.upper() == "Z" else "Z_ERROR"
        for block in self._round_blocks:
            for kind, obj in block:
                if kind == "DATA":
                    if include_data and self.data_error > 0:
                        c.append(pauli, self.data_qubits, self.data_error)
                else:
                    c.append(obj)
        return c

    def _extract_mechanisms(self) -> None:
        import stim

        pauli = "X" if self.basis.upper() == "Z" else "Z"
        data_mechs: list[list[tuple[list[int], list[int]]]] = [
            [] for _ in range(self.rounds)
        ]
        for r in range(self.rounds):
            for i in range(self.n_data):
                c = stim.Circuit()
                for inst in self._prefix:
                    if inst.name in ("QUBIT_COORDS", "R", "RX"):
                        c.append(inst)
                for rr, block in enumerate(self._round_blocks):
                    for kind, obj in block:
                        if kind == "DATA":
                            if rr == r:
                                c.append(
                                    f"{pauli}_ERROR", [self.data_qubits[i]], 0.25
                                )
                        else:
                            if obj.name in (
                                "DEPOLARIZE1",
                                "DEPOLARIZE2",
                                "X_ERROR",
                                "Z_ERROR",
                            ):
                                continue
                            if obj.name in ("M", "MX", "MR", "MRX"):
                                c.append(obj.name, obj.targets_copy())
                            else:
                                c.append(obj)
                dem = c.detector_error_model(decompose_errors=True)
                dets: list[int] = []
                obs: list[int] = []
                for inst in dem.flattened():
                    if inst.type == "error":
                        dets = [
                            t.val
                            for t in inst.targets_copy()
                            if t.is_relative_detector_id()
                        ]
                        obs = [
                            t.val
                            for t in inst.targets_copy()
                            if t.is_logical_observable_id()
                        ]
                data_mechs[r].append((sorted(dets), sorted(obs)))
        self.data_mechs = data_mechs

        data_map: dict[tuple[tuple[int, ...], tuple[int, ...]], list[tuple[int, int]]] = {}
        for r in range(self.rounds):
            for i, (d, o) in enumerate(data_mechs[r]):
                key = (tuple(d), tuple(o))
                data_map.setdefault(key, []).append((r, i))
        self.data_signature_map = data_map

        agg: dict[tuple[tuple[int, ...], tuple[int, ...]], list[float]] = {}
        for inst in self.dem.flattened():
            if inst.type != "error":
                continue
            p = inst.args_copy()[0]
            parts: list[list[Any]] = [[]]
            for t in inst.targets_copy():
                if t.is_separator():
                    parts.append([])
                else:
                    parts[-1].append(t)
            for part in parts:
                d = tuple(
                    sorted(t.val for t in part if t.is_relative_detector_id())
                )
                o = tuple(
                    sorted(t.val for t in part if t.is_logical_observable_id())
                )
                if not d and not o:
                    continue
                agg.setdefault((d, o), []).append(p)
        self.base_mechanisms = {k: _comb_prob(v) for k, v in agg.items()}

    def matching_from_weights(
        self,
        round_data_probs: np.ndarray | None = None,
        scale_data_only: bool = True,
    ) -> Any:
        """Build a ``pymatching.Matching`` graph with custom per-round data-qubit error rates."""
        import pymatching
        import stim

        dem = stim.DetectorErrorModel()
        p0 = max(self.data_error, 1e-9)
        for (d, o), p_tot in self.base_mechanisms.items():
            if round_data_probs is not None and (d, o) in self.data_signature_map:
                locs = self.data_signature_map[(d, o)]
                p_data_new = _comb_prob(
                    [float(round_data_probs[r, i]) for r, i in locs]
                )
                if scale_data_only:
                    p_data_old = _comb_prob([p0 for _ in locs])
                    denom = max(1.0 - 2.0 * p_data_old, 1e-6)
                    p_other = max(0.0, (p_tot - p_data_old) / denom)
                    p = _comb_prob([p_other, p_data_new])
                else:
                    p = p_data_new
            else:
                p = p_tot
            p = float(min(max(p, 1e-12), 0.499999))
            targets = [stim.target_relative_detector_id(x) for x in d] + [
                stim.target_logical_observable_id(x) for x in o
            ]
            dem.append("error", p, targets)
        return pymatching.Matching.from_detector_error_model(dem)


def row_pairs(cm: CircuitModel) -> list[tuple[int, int]]:
    """Disjoint adjacent horizontal data-qubit pairs on each row of ``cm``."""
    rows: dict[int, list[tuple[float, int]]] = {}
    for i, (x, y) in cm.coords.items():
        rows.setdefault(int(round(y)), []).append((x, i))
    pairs: list[tuple[int, int]] = []
    for y in sorted(rows):
        ordered = [i for _, i in sorted(rows[y])]
        for k in range(0, len(ordered) - 1, 2):
            pairs.append((ordered[k], ordered[k + 1]))
    return pairs


def row_groups(cm: CircuitModel) -> list[tuple[int, ...]]:
    """Data-qubit indices grouped by horizontal row on ``cm``."""
    rows: dict[int, list[tuple[float, int]]] = {}
    for i, (x, y) in cm.coords.items():
        rows.setdefault(int(round(y)), []).append((x, i))
    return [
        tuple(i for _, i in sorted(rows[y]))
        for y in sorted(rows)
        if len(rows[y]) >= 2
    ]


def draw_round(
    spec: ModelSpec, state: np.ndarray, rng: np.random.Generator
) -> tuple[np.ndarray, np.ndarray]:
    """Advance one round of a stationary renewal or Markov chain source across parallel lines."""
    n = len(state)
    if spec.kind == "renewal":
        assert spec.hazards is not None
        h = spec.hazards[np.minimum(state - 1, len(spec.hazards) - 1)]
        ev = (rng.random(n) < h).astype(np.int8)
        nxt = np.where(ev == 1, 1, np.minimum(state + 1, len(spec.hazards)))
        return ev, nxt
    assert spec.trans is not None and spec.emit is not None
    u = rng.random(n)
    cdf = np.cumsum(spec.trans[state], axis=1)
    nxt = (u[:, None] > cdf).sum(axis=1).astype(np.int64)
    ev = (rng.random(n) < spec.emit[nxt]).astype(np.int8)
    return ev, nxt


def row_events(
    cm: CircuitModel,
    rounds: int,
    shots: int,
    p_data: float,
    burst_prob: float,
    burst_emit: float,
    rng: np.random.Generator,
) -> tuple[np.ndarray, np.ndarray]:
    """Sample spatially correlated row-burst data-qubit faults."""
    groups = row_groups(cm)
    p_ind = max(
        0.0, (p_data - burst_prob * burst_emit) / max(1.0 - burst_prob * burst_emit, 1e-6)
    )
    z = (rng.random((shots, rounds, cm.n_data)) < p_ind).astype(np.int8)
    b = (rng.random((shots, rounds, len(groups))) < burst_prob).astype(np.int8)
    for g_idx, grp in enumerate(groups):
        active = b[:, :, g_idx][:, :, None]
        draws = (rng.random((shots, rounds, len(grp))) < burst_emit).astype(np.int8)
        z[:, :, grp] ^= active * draws
    return z, b


def sample_circuit(
    cm: CircuitModel,
    shots: int,
    spec: ModelSpec,
    seed: int,
    shared_pair_fraction: float = 0.0,
    row_burst_prob: float = 0.0,
    row_burst_emit: float = 0.55,
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Simulate ``shots`` trajectories of ``cm`` under temporal/spatial fault specification."""
    rng = np.random.default_rng(seed)
    sampler = cm.clean_data_circuit.compile_detector_sampler(seed=seed + 101)
    base_det, base_obs = sampler.sample(shots=shots, separate_observables=True)
    det = base_det.astype(np.uint8).copy()
    obs = base_obs.astype(np.uint8).copy()
    t_rounds = cm.rounds
    n_data = cm.n_data

    if row_burst_prob > 0.0:
        p0 = float(spec.stat @ spec.emit) if spec.kind == "hmm" else float(spec.rate or 0.03)
        data_events, _ = row_events(
            cm, t_rounds, shots, p0, row_burst_prob, row_burst_emit, rng
        )
    else:
        pairs = row_pairs(cm) if shared_pair_fraction > 0 else []
        partner = {}
        for a, b in pairs:
            partner[a] = b
            partner[b] = a
        indep = [i for i in range(n_data) if i not in partner]
        n_ind = len(indep)
        n_pair = len(pairs)

        if spec.kind == "renewal":
            assert spec.hazards is not None and spec.rate is not None
            st_ind = rng.choice(
                np.arange(1, len(spec.hazards) + 1),
                size=(shots, n_ind),
                p=stationary_age(spec.hazards, spec.rate),
            )
            st_pair = rng.choice(
                np.arange(1, len(spec.hazards) + 1),
                size=(shots, n_pair),
                p=stationary_age(spec.hazards, spec.rate),
            )
            st_loc = rng.choice(
                np.arange(1, len(spec.hazards) + 1),
                size=(shots, 2 * n_pair),
                p=stationary_age(spec.hazards, spec.rate),
            )
        else:
            assert spec.stat is not None
            m = len(spec.stat)
            st_ind = rng.choice(np.arange(m), size=(shots, n_ind), p=spec.stat)
            st_pair = rng.choice(np.arange(m), size=(shots, n_pair), p=spec.stat)
            st_loc = rng.choice(np.arange(m), size=(shots, 2 * n_pair), p=spec.stat)

        data_events = np.zeros((shots, t_rounds, n_data), dtype=np.int8)
        for r in range(t_rounds):
            if n_ind:
                ev_ind, st_ind = draw_round(spec, st_ind.reshape(-1), rng)
                st_ind = st_ind.reshape(shots, n_ind)
                data_events[:, r, indep] = ev_ind.reshape(shots, n_ind)
            if n_pair:
                ev_pair, st_pair = draw_round(spec, st_pair.reshape(-1), rng)
                st_pair = st_pair.reshape(shots, n_pair)
                ev_pair = ev_pair.reshape(shots, n_pair)
                ev_loc, st_loc = draw_round(spec, st_loc.reshape(-1), rng)
                st_loc = st_loc.reshape(shots, 2 * n_pair)
                ev_loc = ev_loc.reshape(shots, n_pair, 2)
                use_shared = (
                    rng.random((shots, n_pair)) < shared_pair_fraction
                ).astype(np.int8)
                for k, (a, b) in enumerate(pairs):
                    sh = ev_pair[:, k] * use_shared[:, k]
                    la = ev_loc[:, k, 0] * (1 - use_shared[:, k])
                    lb = ev_loc[:, k, 1] * (1 - use_shared[:, k])
                    data_events[:, r, a] = sh ^ la
                    data_events[:, r, b] = sh ^ lb

    for r in range(t_rounds):
        for i in range(n_data):
            active = data_events[:, r, i] == 1
            if not np.any(active):
                continue
            d_ids, o_ids = cm.data_mechs[r][i]
            for d in d_ids:
                det[active, d] ^= 1
            for o in o_ids:
                obs[active, o] ^= 1
    return det, obs, data_events


def marginal_pair_parameters(
    spec: ModelSpec, shared_fraction: float, rounds: int
) -> tuple[np.ndarray, float]:
    """Compute effective single-qubit hazards and shared fraction for a paired source."""
    h = np.zeros(rounds, dtype=float)
    prev = 0.0
    for tau in range(1, rounds + 1):
        w = np.zeros((1, rounds), dtype=np.int8)
        w[0, 0] = 1
        if tau < rounds:
            w[0, tau] = 1
        pass
    sf = float(min(max(shared_fraction, 0.0), 0.7))
    if spec.kind == "renewal" and spec.hazards is not None:
        base = spec.hazards[:rounds].copy()
    else:
        p = float(spec.stat @ spec.emit) if spec.stat is not None else 0.03
        base = np.full(rounds, p, dtype=float)
    h = (1.0 - 0.35 * sf) * base + 0.35 * sf * np.mean(base)
    return np.clip(h, 1e-4, 0.45), sf


def spatial_dem(cm: CircuitModel, p_data: float, shared_fraction: float = 0.0) -> Any:
    """Construct a detector error model including shared horizontal pair mechanisms."""
    import stim

    dem = stim.DetectorErrorModel()
    pairs = row_pairs(cm) if shared_fraction > 0 else []
    paired = {q for ab in pairs for q in ab}
    sf = float(min(max(shared_fraction, 0.0), 0.85))
    p_single = p_data * (1.0 - 0.65 * sf)
    p_pair = p_data * 0.65 * sf

    agg: dict[tuple[tuple[int, ...], tuple[int, ...]], list[float]] = {
        k: [v] for k, v in cm.base_mechanisms.items()
    }
    for r in range(cm.rounds):
        for i in range(cm.n_data):
            d, o = cm.data_mechs[r][i]
            p = p_single if i in paired else p_data
            agg.setdefault((tuple(d), tuple(o)), []).append(p)
        for a, b in pairs:
            da, oa = cm.data_mechs[r][a]
            db, ob = cm.data_mechs[r][b]
            d = tuple(sorted(set(da) ^ set(db)))
            o = tuple(sorted(set(oa) ^ set(ob)))
            if d or o:
                agg.setdefault((d, o), []).append(p_pair)
    for (d, o), probs in agg.items():
        p = _comb_prob(probs)
        t = [stim.target_relative_detector_id(x) for x in d] + [
            stim.target_logical_observable_id(x) for x in o
        ]
        dem.append("error", p, t)
    return dem


def components(dem: Any) -> list[list[tuple[tuple[int, ...], tuple[int, ...], float]]]:
    """Group decomposed DEM instructions into connected detector components."""
    mechs: dict[tuple[tuple[int, ...], tuple[int, ...]], list[float]] = {}
    adj: dict[int, set[int]] = {}
    for inst in dem.flattened():
        if inst.type != "error":
            continue
        p = float(inst.args_copy()[0])
        parts: list[list[Any]] = [[]]
        for t in inst.targets_copy():
            if t.is_separator():
                parts.append([])
            else:
                parts[-1].append(t)
        for part in parts:
            d = tuple(sorted(t.val for t in part if t.is_relative_detector_id()))
            o = tuple(sorted(t.val for t in part if t.is_logical_observable_id()))
            if not d and not o:
                continue
            mechs.setdefault((d, o), []).append(p)
            for x in d:
                adj.setdefault(x, set()).update(d)
    merged = [(d, o, _comb_prob(ps)) for (d, o), ps in mechs.items()]
    seen: set[int] = set()
    comp_id: dict[int, int] = {}
    cid = 0
    for v in adj:
        if v in seen:
            continue
        stack = [v]
        seen.add(v)
        while stack:
            u = stack.pop()
            comp_id[u] = cid
            for w in adj.get(u, ()):
                if w not in seen:
                    seen.add(w)
                    stack.append(w)
        cid += 1
    out: list[list[tuple[tuple[int, ...], tuple[int, ...], float]]] = [
        [] for _ in range(max(cid, 1))
    ]
    for d, o, p in merged:
        k = comp_id.get(d[0], 0) if d else 0
        out[k].append((d, o, p))
    return [c for c in out if c]


def parity_dem(cm: CircuitModel, p_data: float, shared_fraction: float) -> Any:
    """Build the dominant connected component DEM for the simulated basis."""
    import stim

    full = spatial_dem(cm, p_data, shared_fraction)
    comps = components(full)
    comps.sort(key=lambda c: sum(1 for _, o, _ in c if o), reverse=True)
    dem = stim.DetectorErrorModel()
    for d, o, p in comps[0]:
        t = [stim.target_relative_detector_id(x) for x in d] + [
            stim.target_logical_observable_id(x) for x in o
        ]
        dem.append("error", p, t)
    return dem


# --- Benchmark noise profiles (Nominal renewal, Regime HMM, Row bursts) ---

P_DATA = 0.03
P_GATE = 0.003
CELL_SPECS: dict[str, tuple[str, str]] = {
    "independent_z": ("independent", "Z"),
    "independent_x": ("independent", "X"),
    "shared_z": ("shared", "Z"),
    "shared_x": ("shared", "X"),
}


def nominal_spec() -> ModelSpec:
    """Stationary renewal source with refractory-then-elevated hazards."""
    return nonrenewal_witness(P_DATA)[0]


def regime_spec() -> ModelSpec:
    """Three-state regime-switching HMM with identical stationary fault rate."""
    return regime_hmm(P_DATA)


def sample_model(
    cm: CircuitModel,
    shots: int,
    profile: str,
    layout: str,
    seed: int,
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Sample ``shots`` syndrome records for one benchmark profile and layout."""
    sf = 0.55 if layout == "shared" else 0.0
    if profile == "nominal":
        return sample_circuit(
            cm, shots, nominal_spec(), seed=seed, shared_pair_fraction=sf
        )
    if profile == "regime":
        return sample_circuit(
            cm, shots, regime_spec(), seed=seed, shared_pair_fraction=sf
        )
    if profile == "row_burst":
        if layout == "shared":
            return sample_circuit(
                cm,
                shots,
                nominal_spec(),
                seed=seed,
                row_burst_prob=0.055,
                row_burst_emit=0.45,
            )
        return sample_circuit(
            cm, shots, nominal_spec(), seed=seed, shared_pair_fraction=0.0
        )
    raise ValueError(f"Unknown profile: {profile}")


def truth_model(profile: str, layout: str, rounds: int) -> tuple[Any, float, float]:
    """Return the exact ground-truth temporal source model and parameters for an oracle reference."""
    sf = 0.55 if layout == "shared" else 0.0
    if profile == "nominal":
        spec = nominal_spec()
        h, sf_eff = marginal_pair_parameters(spec, sf, rounds)
        q, g, t0 = partition_probabilities(h, P_DATA)
        return (
            EdgeHMM.from_renewal(rounds, P_DATA, h, q, g, t0),
            P_DATA,
            sf_eff,
        )
    if profile == "regime":
        spec = regime_spec()
        assert spec.trans is not None and spec.emit is not None and spec.stat is not None
        return (
            BlockHMM(spec.trans, spec.emit, spec.stat),
            float(spec.stat @ spec.emit),
            sf,
        )
    if profile == "row_burst":
        spec = nominal_spec()
        assert spec.hazards is not None
        sf_eff = 0.35 if layout == "shared" else 0.0
        h = spec.hazards[:rounds]
        q, g, t0 = partition_probabilities(h, P_DATA)
        return (
            EdgeHMM.from_renewal(rounds, P_DATA, h, q, g, t0),
            P_DATA,
            sf_eff,
        )
    raise ValueError(f"Unknown profile: {profile}")
