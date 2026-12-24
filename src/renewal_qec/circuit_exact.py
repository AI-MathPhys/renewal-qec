"""Exact circuit-level Stim FWHT engine preserving mutually exclusive Pauli channels.

Supports Experiment 21 (Supplementary Section A.6.1): superimposing two K-round
indistinguishable dead-time renewal fault laws on full Stim syndrome-extraction
circuits (single- and two-qubit gate depolarization, ancilla reset/initialization
flips, intermediate syndrome measurement flips, and terminal data-qubit readout
flips) without independent-Pauli or DEM-decomposition approximations.

Key exactness properties:
- Every Stim noise instruction (``DEPOLARIZE1``, ``DEPOLARIZE2``, ``X_ERROR``,
  ``Y_ERROR``, ``Z_ERROR``) is kept as a single mutually exclusive categorical
  channel whose exact Walsh-Hadamard characteristic function is
  ``1 - 2 * sum_{o: hit(o)} p_o``.
- All Pauli-to-(detector, observable) propagation masks are extracted directly
  from the noiseless Stim circuit skeleton via ``stim.FlipSimulator``.
- Computations default to 80-bit extended precision (``np.longdouble`` on x86_64)
  with cancellation-free closed-form LP minimax evaluation (``sum(min(W0, W1))``
  instead of ``1 - sum(max(W0, W1))``), plus arbitrary-precision ``Decimal``
  and direct brute-force cross-checks.
"""

from __future__ import annotations

from fractions import Fraction as F
from math import lcm
from decimal import Decimal, getcontext
import itertools
from typing import Any, Sequence

import numpy as np


def fwht_inplace_generic(a: np.ndarray) -> np.ndarray:
    """In-place Walsh-Hadamard transform supporting ``float64`` or ``longdouble``."""
    n = a.shape[0]
    h = 1
    while h < n:
        a = a.reshape(-1, 2, h)
        x = a[:, 0, :].copy()
        y = a[:, 1, :]
        a[:, 0, :] = x + y
        a[:, 1, :] = x - y
        a = a.reshape(n)
        h <<= 1
    return a


def _popcount_parity_u32(idx: np.ndarray, mask: int) -> np.ndarray:
    x = idx & np.uint32(mask)
    x ^= x >> np.uint32(16)
    x ^= x >> np.uint32(8)
    x ^= x >> np.uint32(4)
    x ^= x >> np.uint32(2)
    x ^= x >> np.uint32(1)
    return (x & np.uint32(1)).astype(np.int32)


def exact_minimax_lp(
    w0_a: np.ndarray,
    w1_a: np.ndarray,
    w0_b: np.ndarray,
    w1_b: np.ndarray,
    tie_tol: float = 1e-26,
) -> dict[str, float | int]:
    """Exact cancellation-free randomized minimax absolute and relative excess risk.

    Uses ``R* = sum_y min(W0(y), W1(y))`` in ``np.longdouble`` (avoiding catastrophic
    cancellation from ``1 - sum(max)`` at small ``p``) and solves the exact 1D
    randomized minimax LP in closed form by sorting reversing records by their
    excess-risk ratio ``|W1_A - W0_A| / |W1_B - W0_B|``.
    """
    w0a = np.asarray(w0_a, dtype=np.longdouble)
    w1a = np.asarray(w1_a, dtype=np.longdouble)
    w0b = np.asarray(w0_b, dtype=np.longdouble)
    w1b = np.asarray(w1_b, dtype=np.longdouble)

    ra_star = np.sum(np.minimum(w0a, w1a))
    rb_star = np.sum(np.minimum(w0b, w1b))
    da = w1a - w0a
    db = w1b - w0b
    tol = np.longdouble(tie_tol)
    rev = (da * db < 0) & (np.abs(da) > tol) & (np.abs(db) > tol)
    n_rev = int(np.sum(rev))

    if ra_star <= 0 or rb_star <= 0 or n_rev == 0:
        return {
            "bayes_risk_a": float(ra_star),
            "bayes_risk_b": float(rb_star),
            "minimax_abs_excess": 0.0,
            "minimax_rel_excess": 0.0,
            "n_reversing_records": n_rev,
        }

    g_a = np.abs(da[rev])
    g_b = np.abs(db[rev])

    def _solve_1d_minimax(a_vec: np.ndarray, b_vec: np.ndarray) -> float:
        order = np.argsort(a_vec / b_vec)
        a_s = a_vec[order]
        b_s = b_vec[order]
        zero = np.array([np.longdouble(0.0)], dtype=np.longdouble)
        cum_a = np.concatenate([zero, np.cumsum(a_s)])
        tot_b = np.sum(b_s)
        cum_b_rem = tot_b - np.concatenate([zero, np.cumsum(b_s)])
        diff = cum_a - cum_b_rem
        idx_ge = int(np.searchsorted(diff, np.longdouble(0.0), side="left"))
        if idx_ge == 0:
            return float(max(cum_a[0], cum_b_rem[0]))
        if idx_ge > len(a_s):
            return float(max(cum_a[-1], cum_b_rem[-1]))
        k = idx_ge - 1
        denom = a_s[k] + b_s[k]
        t = (cum_b_rem[k] - cum_a[k]) / denom if denom > 0 else np.longdouble(0.0)
        t = min(max(t, np.longdouble(0.0)), np.longdouble(1.0))
        val = max(cum_a[k] + t * a_s[k], cum_b_rem[k] - t * b_s[k])
        return float(max(np.longdouble(0.0), val))

    return {
        "bayes_risk_a": float(ra_star),
        "bayes_risk_b": float(rb_star),
        "minimax_abs_excess": _solve_1d_minimax(g_a, g_b),
        "minimax_rel_excess": _solve_1d_minimax(g_a / ra_star, g_b / rb_star),
        "n_reversing_records": n_rev,
    }


def extract_stim_circuit_spec(
    task: str,
    distance: int,
    K: int,
    option: str = "terminal_K",
    det_subset: str = "all",
    gate_scale: float = 1.0,
    meas_scale: float = 1.0,
    reset_scale: float = 1.0,
    term_data_scale: float = 1.0,
) -> dict[str, Any]:
    """Extract exact renewal propagation masks and mutually exclusive Stim noise channels.

    Parameters
    ----------
    task:
        Stim circuit generator name, e.g. ``"repetition_code:memory"`` or
        ``"surface_code:rotated_memory_z"``.
    distance:
        Code distance (e.g. ``3``).
    K:
        Calibration horizon (``K >= 2``); renewal process has ``T = K + 1`` rounds.
    option:
        - ``"terminal_K"``: ``K`` ancilla extraction rounds (``z_0..z_{K-1}``
          before each round) plus final renewal fault ``z_K`` before destructive
          terminal data-qubit readout ``M`` (exact circuit realization of the
          ``K``-intermediate + terminal-round model in Theorems S2--S3).
        - ``"standard_K_plus_1"``: standard Stim ``rounds = K + 1`` memory circuit
          with ``z_0..z_K`` placed at the ``K + 1`` ``before_round_data_depolarization``
          slots, followed by terminal data readout.
    det_subset:
        ``"all"`` (all Stim detectors) or ``"z_only"`` (exact marginalization onto
        Z-stabilizer detectors sharing spatial coordinates with round-0 checks).
    gate_scale, meas_scale, reset_scale, term_data_scale:
        Multipliers relative to ``p_base`` for each circuit-level noise class
        (all ``1.0`` for full circuit-level noise; individually toggleable for
        component ablations).
    """
    if option not in ("terminal_K", "standard_K_plus_1"):
        raise ValueError(f"Unknown circuit option: {option}")
    n_stim_rounds = K + 1 if option == "standard_K_plus_1" else K
    try:
        import stim
    except ImportError as exc:
        raise ImportError("Install 'renewal-qec[circuit]' for circuit extraction") from exc
    raw = stim.Circuit.generated(
        task,
        rounds=n_stim_rounds,
        distance=distance,
        after_clifford_depolarization=1e-3,
        before_measure_flip_probability=1e-3,
        after_reset_flip_probability=1e-3,
        before_round_data_depolarization=1e-3,
    ).flattened()

    insts = list(raw)
    final_m_idx = max(i for i, inst in enumerate(insts) if inst.name in ("M", "MX"))
    data_qubits = [t.value for t in insts[final_m_idx].targets_copy()]
    data_slot_indices = [
        i
        for i, inst in enumerate(insts)
        if inst.name == "DEPOLARIZE1" and [t.value for t in inst.targets_copy()] == data_qubits
    ]
    if len(data_slot_indices) != n_stim_rounds:
        raise RuntimeError(f"Expected {n_stim_rounds} data slots, found {len(data_slot_indices)}")

    coords = raw.get_detector_coordinates()
    if det_subset == "all":
        keep_dets = list(range(raw.num_detectors))
    elif det_subset == "z_only":
        z_xy = {tuple(coords[d][:-1]) for d in range(raw.num_detectors) if int(round(coords[d][-1])) == 0}
        keep_dets = [d for d in range(raw.num_detectors) if tuple(coords[d][:-1]) in z_xy]
    else:
        raise ValueError(f"Unknown det_subset: {det_subset}")

    m_bits = len(keep_dets)
    keep_t = [int(round(coords[d][-1])) for d in keep_dets]
    cal_bits = [bit for bit, t in enumerate(keep_t) if t < K]

    noise_names = {"DEPOLARIZE1", "DEPOLARIZE2", "X_ERROR", "Y_ERROR", "Z_ERROR"}
    clean_insts: list[stim.CircuitInstruction] = []
    orig_to_clean: dict[int, int] = {}
    for idx_i, inst in enumerate(insts):
        orig_to_clean[idx_i] = len(clean_insts)
        if inst.name in noise_names:
            continue
        if inst.name in ("M", "MX", "MY", "MZ", "MR", "MRX", "MRY", "MRZ"):
            if len(inst.gate_args_copy()) != 0:
                raise RuntimeError(f"Unexpected inline measurement noise on {inst}")
            clean_insts.append(stim.CircuitInstruction(inst.name, inst.targets_copy()))
        else:
            clean_insts.append(inst)

    queries: list[tuple[int, list[tuple[str, int]]]] = []
    ren_qids = np.zeros((len(data_qubits), K + 1), dtype=int)
    for t in range(n_stim_rounds):
        cpos = orig_to_clean[data_slot_indices[t]]
        for j, q in enumerate(data_qubits):
            ren_qids[j, t] = len(queries)
            queries.append((cpos, [("X", q)]))
    if option == "terminal_K":
        cpos_f = orig_to_clean[final_m_idx]
        for j, q in enumerate(data_qubits):
            ren_qids[j, K] = len(queries)
            queries.append((cpos_f, [("X", q)]))

    bg_meta: list[tuple[float, list[int], str]] = []
    data_slot_set = set(data_slot_indices)
    component_counts = {"gate": 0, "meas": 0, "reset": 0, "term_data": 0}
    for idx_i, inst in enumerate(insts):
        if idx_i in data_slot_set or inst.name not in noise_names:
            continue
        cpos = orig_to_clean[idx_i]
        tgs = [t.value for t in inst.targets_copy()]
        nxt = insts[idx_i + 1].name if idx_i + 1 < len(insts) else ""
        prv = insts[idx_i - 1].name if idx_i > 0 else ""

        if inst.name in ("DEPOLARIZE1", "DEPOLARIZE2"):
            comp = "gate"
            scale_mult = gate_scale
        elif inst.name in ("X_ERROR", "Y_ERROR", "Z_ERROR") and nxt in ("M", "MX"):
            comp = "term_data"
            scale_mult = term_data_scale
        elif inst.name in ("X_ERROR", "Y_ERROR", "Z_ERROR") and nxt in ("MR", "MRX"):
            comp = "meas"
            scale_mult = meas_scale
        elif inst.name in ("X_ERROR", "Y_ERROR", "Z_ERROR") and prv in ("R", "RX", "MR", "MRX"):
            comp = "reset"
            scale_mult = reset_scale
        else:
            raise RuntimeError(f"Unclassified noise instruction: {prv} -> {inst} -> {nxt}")

        if scale_mult <= 0.0:
            continue

        if inst.name in ("X_ERROR", "Y_ERROR", "Z_ERROR"):
            pauli = inst.name[0]
            for q in tgs:
                qid = len(queries)
                queries.append((cpos, [(pauli, q)]))
                bg_meta.append((scale_mult, [qid], comp))
                component_counts[comp] += 1
        elif inst.name == "DEPOLARIZE1":
            for q in tgs:
                qids = []
                for pauli in ("X", "Y", "Z"):
                    qids.append(len(queries))
                    queries.append((cpos, [(pauli, q)]))
                bg_meta.append((scale_mult / 3.0, qids, comp))
                component_counts[comp] += 1
        elif inst.name == "DEPOLARIZE2":
            for k in range(0, len(tgs), 2):
                q1, q2 = tgs[k], tgs[k + 1]
                qids = []
                for p1 in ("I", "X", "Y", "Z"):
                    for p2 in ("I", "X", "Y", "Z"):
                        if p1 == "I" and p2 == "I":
                            continue
                        ops = ([] if p1 == "I" else [(p1, q1)]) + ([] if p2 == "I" else [(p2, q2)])
                        qids.append(len(queries))
                        queries.append((cpos, ops))
                bg_meta.append((scale_mult / 15.0, qids, comp))
                component_counts[comp] += 1

    n_q = len(queries)
    by_pos: dict[int, list[tuple[int, list[tuple[str, int]]]]] = {}
    for qid, (cpos, ops) in enumerate(queries):
        by_pos.setdefault(cpos, []).append((qid, ops))

    sim = stim.FlipSimulator(batch_size=n_q, num_qubits=raw.num_qubits, disable_stabilizer_randomization=True)
    for cpos, cinst in enumerate(clean_insts):
        for qid, ops in by_pos.get(cpos, ()):
            for pauli, q in ops:
                sim.set_pauli_flip(pauli, qubit_index=q, instance_index=qid)
        sim.do(cinst)
    det_flips = sim.get_detector_flips()
    obs_flips = sim.get_observable_flips()

    q_dmask = np.zeros(n_q, dtype=np.uint32)
    q_obit = np.zeros(n_q, dtype=np.int32)
    for qid in range(n_q):
        dm = 0
        for bit, d in enumerate(keep_dets):
            if det_flips[d, qid]:
                dm |= 1 << bit
        q_dmask[qid] = dm
        q_obit[qid] = int(obs_flips[0, qid])

    ren_dmasks = q_dmask[ren_qids]
    ren_obits = q_obit[ren_qids]

    # Compress identical outcome masks within each mutually exclusive channel,
    # keeping exact integer numerators over denominator 15 for Decimal exactness.
    raw_channels: list[list[tuple[float, int, int]]] = []
    grouped: dict[tuple[tuple[int, int, int], ...], int] = {}
    exact_15_compatible = all(
        abs(sc * 15.0 - round(sc * 15.0)) < 1e-12 for sc, _, _ in bg_meta
    )
    for scale, qids, _ in bg_meta:
        agg: dict[tuple[int, int], float] = {}
        for qid in qids:
            dm = int(q_dmask[qid])
            ob = int(q_obit[qid])
            if dm == 0 and ob == 0:
                continue
            agg[(dm, ob)] = agg.get((dm, ob), 0.0) + scale
        if not agg:
            continue
        ch = [(val, dm, ob) for (dm, ob), val in sorted(agg.items())]
        raw_channels.append(ch)
        if exact_15_compatible:
            key = tuple(sorted((int(round(val * 15.0)), dm, ob) for val, dm, ob in ch))
            grouped[key] = grouped.get(key, 0) + 1

    if exact_15_compatible:
        bg_grouped = [([(w15 / 15.0, dm, ob) for w15, dm, ob in key], mult) for key, mult in grouped.items()]
        bg_grouped_exact15 = [(list(key), mult) for key, mult in grouped.items()]
    else:
        bg_grouped = [(ch, 1) for ch in raw_channels]
        bg_grouped_exact15 = None

    return {
        "task": task,
        "distance": int(distance),
        "K": int(K),
        "option": option,
        "det_subset": det_subset,
        "m_bits": int(m_bits),
        "num_detectors_full": int(raw.num_detectors),
        "cal_bits": cal_bits,
        "n_data": len(data_qubits),
        "ren_dmasks": ren_dmasks,
        "ren_obits": ren_obits,
        "bg_grouped": bg_grouped,
        "bg_grouped_exact15": bg_grouped_exact15,
        "n_bg_channels_raw": len(raw_channels),
        "n_bg_channels_unique": len(bg_grouped),
        "component_counts": component_counts,
    }


def exact_circuit_coset_weights(
    spec: dict[str, Any],
    p: float,
    v: float,
    p_base: float,
    dtype: Any = np.longdouble,
) -> tuple[np.ndarray, np.ndarray]:
    """Compute exact ``(W0, W1)`` over all ``2^{m_bits}`` Stim detector records."""
    m_bits = spec["m_bits"]
    K = spec["K"]
    T = K + 1
    n_syn = 1 << m_bits
    p_d = dtype(p)
    v_d = dtype(v)
    pb_d = dtype(p_base)

    wp = np.zeros(1 << T, dtype=dtype)
    wp[0] = dtype(1) - dtype(T) * p_d + p_d * v_d
    wp[1 << 0] = p_d * (dtype(1) - v_d)
    wp[1 << K] = p_d * (dtype(1) - v_d)
    for t in range(1, K):
        wp[1 << t] = p_d
    wp[(1 << 0) | (1 << K)] = p_d * v_d
    if float(wp.min()) < -1e-18:
        raise ValueError(f"Invalid dead-time renewal probabilities (min={float(wp.min())})")
    wp = np.maximum(dtype(0), wp)
    phat = fwht_inplace_generic(wp.copy())

    idx = np.arange(n_syn, dtype=np.uint32)
    f_sum = np.ones(n_syn, dtype=dtype)
    f_diff = np.ones(n_syn, dtype=dtype)

    ren_dmasks = spec["ren_dmasks"]
    ren_obits = spec["ren_obits"]
    for j in range(spec["n_data"]):
        u0 = np.zeros(n_syn, dtype=np.int32)
        ob_mask = 0
        for t in range(T):
            dm = int(ren_dmasks[j, t])
            if dm:
                u0 |= _popcount_parity_u32(idx, dm) << t
            if ren_obits[j, t]:
                ob_mask |= 1 << t
        f_sum *= phat[u0]
        f_diff *= phat[u0 ^ ob_mask] if ob_mask else phat[u0]

    if p_base > 0.0:
        # Cache parity masks for repeated detector bitmasks across channels
        mask_cache: dict[int, np.ndarray] = {}
        zero_mask = np.zeros(n_syn, dtype=bool)

        def _hit_mask(dm: int) -> np.ndarray:
            if dm == 0:
                return zero_mask
            arr = mask_cache.get(dm)
            if arr is None:
                arr = _popcount_parity_u32(idx, dm).astype(bool)
                mask_cache[dm] = arr
            return arr

        for outcomes, mult in spec["bg_grouped"]:
            s_hit = np.zeros(n_syn, dtype=dtype)
            d_hit = np.zeros(n_syn, dtype=dtype)
            for coeff, dm, ob in outcomes:
                w = dtype(2) * dtype(coeff) * pb_d
                h0 = _hit_mask(dm)
                if dm:
                    s_hit[h0] += w
                if ob:
                    d_hit += w
                    if dm:
                        d_hit[h0] -= w
                else:
                    if dm:
                        d_hit[h0] += w
            c_s = dtype(1) - s_hit
            c_d = dtype(1) - d_hit
            if mult == 1:
                f_sum *= c_s
                f_diff *= c_d
            else:
                f_sum *= c_s**mult
                f_diff *= c_d**mult

    P = fwht_inplace_generic(f_sum) / dtype(n_syn)
    D = fwht_inplace_generic(f_diff) / dtype(n_syn)
    W0 = np.maximum(dtype(0), dtype(0.5) * (P + D))
    W1 = np.maximum(dtype(0), dtype(0.5) * (P - D))
    return W0, W1


def integer_weights(spec, p: F, v: F, base: F):
    """Two rows of joint record/class numerators and one normalizer."""
    k, m = spec["K"], spec["m_bits"]
    if not (0 < p < F(1, k+1) and 0 < v < 1 and 0 <= base < 1):
        raise ValueError("invalid source or circuit probability")
    if m > 20 or spec["bg_grouped_exact15"] is None:
        raise ValueError("requires small circuit and exact integer channel weights")
    n = 1 << (m+1)
    idx = np.arange(n, dtype=np.uint32)
    coeff = np.ones(n, dtype=object)
    den = 1
    atom = [F(0)] * (1 << (k+1))
    atom[0] = 1 - (k+1)*p + p*v
    atom[1] = atom[1 << k] = p*(1-v)
    atom[1+(1 << k)] = p*v
    for t in range(1, k):
        atom[1 << t] = p
    unit = lcm(*(x.denominator for x in atom))
    hats = fwht_inplace_generic(np.array([int(x*unit) for x in atom], dtype=object))
    for detectors, obs in zip(spec["ren_dmasks"], spec["ren_obits"]):
        words = np.zeros(n, dtype=np.int32)
        for t, (dm, bit) in enumerate(zip(detectors, obs)):
            words |= _popcount_parity_u32(idx, int(dm) | int(bit) << m) << t
        coeff *= hats[words]
        den *= unit
    if base:
        unit = 15 * base.denominator
        for outcomes, count in spec["bg_grouped_exact15"]:
            hits = np.zeros(n, dtype=np.int32)
            for weight, dm, bit in outcomes:
                hits += weight * _popcount_parity_u32(idx, dm | (bit << m))
            # Promote to object before exponentiation to avoid integer overflow.
            factor = unit - 2 * base.numerator * hits.astype(object)
            coeff *= factor**count
            den *= unit**count
    numerators = fwht_inplace_generic(coeff).reshape(2, -1)
    # Keep the inverse-transform factor in the shared denominator.
    den *= n
    assert numerators.min() >= 0 and numerators.sum() == den
    return numerators, den


def exact_circuit_coset_weights_pair(
    spec: dict[str, Any],
    p: float,
    v_a: float,
    v_b: float,
    p_base: float,
    dtype: Any = np.longdouble,
) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Compute paired coset weights with a common background law.

    On platforms where longdouble offers no extra mantissa bits, avoid
    cancellation in the inverse transform for rare events on small circuits.
    The integer transform rounds only the final joint probabilities.
    """
    m_bits = spec["m_bits"]
    K = spec["K"]
    if (dtype is np.longdouble and np.finfo(dtype).nmant <= 52
            and m_bits <= 12 and 0 < p
            and p < 1/(K+1) and 0 < v_a < 1 and 0 < v_b < 1
            and 0 <= p_base < 1 and spec.get("bg_grouped_exact15") is not None):
        def rounded(v):
            nums, den = integer_weights(spec, F(str(p)), F(str(v)), F(str(p_base)))
            return (nums / den).astype(dtype)
        return (*rounded(v_a), *rounded(v_b))
    T = K + 1
    n_syn = 1 << m_bits
    p_d = dtype(p)
    pb_d = dtype(p_base)

    def _phat(v: float) -> np.ndarray:
        v_d = dtype(v)
        wp = np.zeros(1 << T, dtype=dtype)
        wp[0] = dtype(1) - dtype(T) * p_d + p_d * v_d
        wp[1 << 0] = p_d * (dtype(1) - v_d)
        wp[1 << K] = p_d * (dtype(1) - v_d)
        for t in range(1, K):
            wp[1 << t] = p_d
        wp[(1 << 0) | (1 << K)] = p_d * v_d
        if float(wp.min()) < -1e-18:
            raise ValueError(f"Invalid dead-time renewal probabilities (min={float(wp.min())})")
        return fwht_inplace_generic(np.maximum(dtype(0), wp))

    phat_a = _phat(v_a)
    phat_b = _phat(v_b)

    idx = np.arange(n_syn, dtype=np.uint32)
    # 1. Shared background circuit-level Walsh factor (computed ONCE for both laws)
    bg_sum = np.ones(n_syn, dtype=dtype)
    bg_diff = np.ones(n_syn, dtype=dtype)
    if p_base > 0.0:
        mask_cache: dict[int, np.ndarray] = {}
        zero_mask = np.zeros(n_syn, dtype=bool)

        def _hit_mask(dm: int) -> np.ndarray:
            if dm == 0:
                return zero_mask
            arr = mask_cache.get(dm)
            if arr is None:
                arr = _popcount_parity_u32(idx, dm).astype(bool)
                mask_cache[dm] = arr
            return arr

        for outcomes, mult in spec["bg_grouped"]:
            s_hit = np.zeros(n_syn, dtype=dtype)
            d_hit = np.zeros(n_syn, dtype=dtype)
            for coeff, dm, ob in outcomes:
                w = dtype(2) * dtype(coeff) * pb_d
                h0 = _hit_mask(dm)
                if dm:
                    s_hit[h0] += w
                if ob:
                    d_hit += w
                    if dm:
                        d_hit[h0] -= w
                else:
                    if dm:
                        d_hit[h0] += w
            c_s = dtype(1) - s_hit
            c_d = dtype(1) - d_hit
            if mult == 1:
                bg_sum *= c_s
                bg_diff *= c_d
            else:
                bg_sum *= c_s**mult
                bg_diff *= c_d**mult

    # 2. Multiply independent renewal data-qubit factors for Law A and Law B
    fa_s = bg_sum.copy()
    fa_d = bg_diff.copy()
    fb_s = bg_sum
    fb_d = bg_diff
    ren_dmasks = spec["ren_dmasks"]
    ren_obits = spec["ren_obits"]
    for j in range(spec["n_data"]):
        u0 = np.zeros(n_syn, dtype=np.int32)
        ob_mask = 0
        for t in range(T):
            dm = int(ren_dmasks[j, t])
            if dm:
                u0 |= _popcount_parity_u32(idx, dm) << t
            if ren_obits[j, t]:
                ob_mask |= 1 << t
        fa_s *= phat_a[u0]
        fb_s *= phat_b[u0]
        u1 = (u0 ^ ob_mask) if ob_mask else u0
        fa_d *= phat_a[u1]
        fb_d *= phat_b[u1]

    inv_n = dtype(1) / dtype(n_syn)
    pa = fwht_inplace_generic(fa_s) * inv_n
    da = fwht_inplace_generic(fa_d) * inv_n
    pb = fwht_inplace_generic(fb_s) * inv_n
    db = fwht_inplace_generic(fb_d) * inv_n
    w0a = np.maximum(dtype(0), dtype(0.5) * (pa + da))
    w1a = np.maximum(dtype(0), dtype(0.5) * (pa - da))
    w0b = np.maximum(dtype(0), dtype(0.5) * (pb + db))
    w1b = np.maximum(dtype(0), dtype(0.5) * (pb - db))
    return w0a, w1a, w0b, w1b


def exact_circuit_coset_weights_decimal(
    spec: dict[str, Any],
    p_str: str,
    v_str: str,
    p_base_str: str,
    prec: int = 50,
) -> tuple[list[Decimal], list[Decimal]]:
    """Arbitrary-precision ``Decimal`` FWHT for low-``p`` numerical precision audits."""
    getcontext().prec = prec
    m_bits = spec["m_bits"]
    K = spec["K"]
    T = K + 1
    n_syn = 1 << m_bits
    p_d = Decimal(p_str)
    v_d = Decimal(v_str)
    pb_d = Decimal(p_base_str)
    one = Decimal(1)
    two = Decimal(2)
    half = Decimal("0.5")

    def fwht_dec(arr: list[Decimal]) -> list[Decimal]:
        a = list(arr)
        h = 1
        while h < len(a):
            for i in range(0, len(a), h * 2):
                for j in range(i, i + h):
                    x = a[j]
                    y = a[j + h]
                    a[j] = x + y
                    a[j + h] = x - y
            h <<= 1
        return a

    wp = [Decimal(0)] * (1 << T)
    wp[0] = one - Decimal(T) * p_d + p_d * v_d
    wp[1 << 0] = p_d * (one - v_d)
    wp[1 << K] = p_d * (one - v_d)
    for t in range(1, K):
        wp[1 << t] = p_d
    wp[(1 << 0) | (1 << K)] = p_d * v_d
    phat = fwht_dec(wp)

    f_sum = [one] * n_syn
    f_diff = [one] * n_syn
    ren_dmasks = spec["ren_dmasks"]
    ren_obits = spec["ren_obits"]

    for u in range(n_syn):
        ps = one
        pd = one
        for j in range(spec["n_data"]):
            u0 = 0
            ob_mask = 0
            for t in range(T):
                dm = int(ren_dmasks[j, t])
                if dm and ((u & dm).bit_count() & 1):
                    u0 |= 1 << t
                if ren_obits[j, t]:
                    ob_mask |= 1 << t
            ps *= phat[u0]
            pd *= phat[u0 ^ ob_mask] if ob_mask else phat[u0]
        if pb_d > 0:
            bg15 = spec["bg_grouped_exact15"]
            assert bg15 is not None
            d15 = Decimal(15)
            for outcomes15, mult in bg15:
                sh = Decimal(0)
                dh = Decimal(0)
                for w15, dm, ob in outcomes15:
                    w = two * (Decimal(w15) / d15) * pb_d
                    hit = bool(dm and ((u & dm).bit_count() & 1))
                    if hit:
                        sh += w
                    if hit ^ bool(ob):
                        dh += w
                cs = one - sh
                cd = one - dh
                if mult == 1:
                    ps *= cs
                    pd *= cd
                else:
                    ps *= cs**mult
                    pd *= cd**mult
        f_sum[u] = ps
        f_diff[u] = pd

    n_dec = Decimal(n_syn)
    P = [x / n_dec for x in fwht_dec(f_sum)]
    D = [x / n_dec for x in fwht_dec(f_diff)]
    W0 = [max(Decimal(0), half * (P[i] + D[i])) for i in range(n_syn)]
    W1 = [max(Decimal(0), half * (P[i] - D[i])) for i in range(n_syn)]
    return W0, W1


def exact_circuit_coset_weights_direct_conv(
    spec: dict[str, Any],
    p: float,
    v: float,
    p_base: float,
) -> tuple[np.ndarray, np.ndarray]:
    """Direct probability-domain XOR convolution (no FWHT) for exact validation."""
    m_bits = spec["m_bits"]
    K = spec["K"]
    T = K + 1
    n_syn = 1 << m_bits
    dt = np.longdouble
    p_d, v_d, pb_d = dt(p), dt(v), dt(p_base)

    # Joint distribution over (det_mask, obs_bit) represented as shape (2, n_syn)
    dist = np.zeros((2, n_syn), dtype=dt)
    dist[0, 0] = dt(1)

    wp = np.zeros(1 << T, dtype=dt)
    wp[0] = dt(1) - dt(T) * p_d + p_d * v_d
    wp[1 << 0] = p_d * (dt(1) - v_d)
    wp[1 << K] = p_d * (dt(1) - v_d)
    for t in range(1, K):
        wp[1 << t] = p_d
    wp[(1 << 0) | (1 << K)] = p_d * v_d

    idx = np.arange(n_syn, dtype=np.uint32)
    ren_dmasks = spec["ren_dmasks"]
    ren_obits = spec["ren_obits"]

    # Convolve each independent single-qubit renewal word distribution directly
    support_words = [w for w in range(1 << T) if wp[w] > 0]
    for j in range(spec["n_data"]):
        nxt = np.zeros_like(dist)
        for w in support_words:
            pw = wp[w]
            dm = 0
            ob = 0
            for t in range(T):
                if (w >> t) & 1:
                    dm ^= int(ren_dmasks[j, t])
                    ob ^= int(ren_obits[j, t])
            shifted = idx ^ np.uint32(dm)
            if ob == 0:
                nxt[0] += pw * dist[0, shifted]
                nxt[1] += pw * dist[1, shifted]
            else:
                nxt[0] += pw * dist[1, shifted]
                nxt[1] += pw * dist[0, shifted]
        dist = nxt

    # Convolve each independent mutually exclusive categorical background channel directly
    if p_base > 0.0:
        for outcomes, mult in spec["bg_grouped"]:
            p_tot = sum(dt(coeff) * pb_d for coeff, _, _ in outcomes)
            p_id = dt(1) - p_tot
            for _ in range(mult):
                nxt = p_id * dist
                for coeff, dm, ob in outcomes:
                    po = dt(coeff) * pb_d
                    shifted = idx ^ np.uint32(dm)
                    if ob == 0:
                        nxt[0] += po * dist[0, shifted]
                        nxt[1] += po * dist[1, shifted]
                    else:
                        nxt[0] += po * dist[1, shifted]
                        nxt[1] += po * dist[0, shifted]
                dist = nxt

    return dist[0], dist[1]


def verify_k_round_indistinguishability(
    spec: dict[str, Any],
    w0_a: np.ndarray,
    w1_a: np.ndarray,
    w0_b: np.ndarray,
    w1_b: np.ndarray,
) -> float:
    """Return ``max_{y_cal} |P_A(y_cal) - P_B(y_cal)|`` over the K-round calibration window."""
    m_bits = spec["m_bits"]
    cal_set = set(spec["cal_bits"])
    non_cal = [b for b in range(m_bits) if b not in cal_set]
    # Subtract before marginalizing to avoid rounding two near-unit sums.
    delta = ((np.asarray(w0_a, dtype=np.longdouble) - np.asarray(w0_b, dtype=np.longdouble))
             + (np.asarray(w1_a, dtype=np.longdouble) - np.asarray(w1_b, dtype=np.longdouble)))
    if non_cal:
        axes = tuple(m_bits - 1 - b for b in non_cal)
        delta = delta.reshape([2] * m_bits).sum(axis=axes)
    return float(np.max(np.abs(delta)))
