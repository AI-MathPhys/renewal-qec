"""Exact Bayesian logical-coset decoding via MacWilliams Walsh-Hadamard duality.

Computes zero-variance population logical-coset masses ``(W_0(s), W_1(s))``
simultaneously across all ``2^{|D|}`` active-basis syndrome records on small
rotated surface codes (e.g., ``[[9, 1, 3]]`` up to ``T = 5``), and evaluates
exact temporal model-misspecification regret:

    Delta R_trunc = R_P(delta_Q^*) - R_P(delta_P^*).

Requires the optional ``circuit`` extra (``stim``).
"""

from __future__ import annotations

from typing import Any

import numpy as np

from renewal_qec.models import BlockHMM


def fwht_inplace(a: np.ndarray) -> np.ndarray:
    """In-place unnormalized Fast Walsh-Hadamard Transform over ``F_2^m``."""
    n = a.shape[0]
    h = 1
    while h < n:
        x = a.reshape(-1, 2, h)
        u = x[:, 0, :].copy()
        v = x[:, 1, :]
        x[:, 0, :] = u + v
        x[:, 1, :] = u - v
        h <<= 1
    return a


def block_word_probabilities(law: BlockHMM, rounds: int) -> np.ndarray:
    """Exact joint probabilities ``P(z_{0..wT-1})`` for a ``BlockHMM`` of width ``w``."""
    w = law.width
    n_words = 1 << (w * rounds)
    vec = law.initial[None, :].astype(np.float64)
    mats = law.matrices.astype(np.float64)
    for _ in range(rounds):
        nxt = np.einsum("ps,mst->mpt", vec, mats, optimize=True)
        vec = nxt.reshape(-1, law.states)
    probs = vec.sum(axis=1)
    assert probs.shape == (n_words,)
    assert abs(float(probs.sum()) - 1.0) < 1e-12, f"sum={probs.sum()}"
    assert float(probs.min()) > -1e-14, f"min={probs.min()}"
    return np.clip(probs, 0.0, 1.0)


def make_phenom_circuit(distance: int, rounds: int, q_meas: float, basis: str) -> Any:
    """Build a ``RotatedMemoryCircuit`` with pure measurement-flip noise ``q_meas``."""
    import stim

    from renewal_qec.fast_exchange import RotatedMemoryCircuit

    c = RotatedMemoryCircuit(distance=distance, rounds=rounds, p_base=0.0, basis=basis)
    if q_meas > 0.0:
        b = basis.lower()
        c.p_base = float(q_meas)
        c.base = stim.Circuit.generated(
            f"surface_code:rotated_memory_{b}",
            rounds=rounds,
            distance=distance,
            after_clifford_depolarization=0.0,
            before_measure_flip_probability=float(q_meas),
            after_reset_flip_probability=0.0,
            before_round_data_depolarization=0.0,
        )
        c.base_dem = c.base.detector_error_model(decompose_errors=True).flattened()
        c.base_sampler = c.base.compile_detector_sampler()
    return c


def active_sector_info(
    circuit: Any,
) -> tuple[list[int], dict[int, int], list[tuple[float, int, int]]]:
    """Extract active-basis detectors and independent background DEM mechanisms."""
    parsed: list[tuple[float, list[int], int]] = []
    for inst in circuit.base_dem:
        if inst.type != "error":
            continue
        p_e = float(inst.args_copy()[0])
        if p_e <= 0.0:
            continue
        det_parity: dict[int, int] = {}
        obs = 0
        for t in inst.targets_copy():
            if t.is_relative_detector_id():
                d = int(t.val)
                det_parity[d] = det_parity.get(d, 0) ^ 1
            elif t.is_logical_observable_id():
                obs ^= 1
        fired = [d for d, par in det_parity.items() if par]
        if fired or obs:
            parsed.append((p_e, fired, obs))

    seed_set = {d for ds in circuit._det_lists for d in ds}
    adj: dict[int, set[int]] = {}
    for _, fired, obs in parsed:
        if obs:
            seed_set.update(fired)
        for u in fired:
            s = adj.setdefault(u, set())
            for v in fired:
                if v != u:
                    s.add(v)
    comp: set[int] = set(seed_set)
    stack = list(seed_set)
    while stack:
        u = stack.pop()
        for v in adj.get(u, ()):
            if v not in comp:
                comp.add(v)
                stack.append(v)

    active_set = sorted(comp)
    d_to_bit = {d: i for i, d in enumerate(active_set)}
    bg_mechs: list[tuple[float, int, int]] = []
    for p_e, fired, obs in parsed:
        if obs or any(d in d_to_bit for d in fired):
            assert all(d in d_to_bit for d in fired)
            mask = sum(1 << d_to_bit[d] for d in fired)
            bg_mechs.append((p_e, mask, obs))
    return active_set, d_to_bit, bg_mechs


def exact_coset_weights_fwht(
    circuit: Any,
    blocks: tuple[tuple[int, ...], ...],
    laws_by_width: dict[int, BlockHMM],
) -> tuple[np.ndarray, np.ndarray, list[int]]:
    """Compute exact ``(W_0[s], W_1[s])`` for all ``2^{|D|}`` syndromes via MacWilliams FWHT."""
    active_dets, d_to_bit, bg_mechs = active_sector_info(circuit)
    m = len(active_dets)
    n_syn = 1 << m
    rounds = circuit.rounds
    n_data = circuit.n

    phat_by_width: dict[int, np.ndarray] = {}
    for w, law in laws_by_width.items():
        pb = block_word_probabilities(law, rounds)
        phat_by_width[w] = fwht_inplace(pb.copy())

    f_sum = np.ones(n_syn, dtype=np.float64)
    f_diff = np.ones(n_syn, dtype=np.float64)

    for b in blocks:
        w = len(b)
        col_masks = [0] * m
        ell_b = 0
        for t in range(rounds):
            for ki, site in enumerate(b):
                flat_k = t * n_data + site
                bit_pos = t * w + ki
                for d in circuit._det_lists[flat_k]:
                    col_masks[d_to_bit[d]] |= 1 << bit_pos
                if circuit._obs_arr[flat_k]:
                    ell_b |= 1 << bit_pos
        alpha = np.zeros(n_syn, dtype=np.int32)
        for j in range(m):
            step = 1 << j
            alpha[step : 2 * step] = alpha[:step] ^ col_masks[j]
        ph = phat_by_width[w]
        f_sum *= ph[alpha]
        f_diff *= ph[alpha ^ ell_b] if ell_b else ph[alpha]

    if bg_mechs:
        for p_e, mask_e, obs_e in bg_mechs:
            par = np.zeros(n_syn, dtype=np.uint8)
            mm = mask_e
            while mm:
                lsb = mm & -mm
                j = lsb.bit_length() - 1
                step = 1 << j
                par.reshape(-1, 2, step)[:, 1, :] ^= 1
                mm ^= lsb
            fac = 1.0 - 2.0 * p_e
            f_sum[par == 1] *= fac
            if obs_e:
                f_diff[par == 0] *= fac
            else:
                f_diff[par == 1] *= fac

    inv_scale = 1.0 / float(n_syn)
    w_sum = fwht_inplace(f_sum) * inv_scale
    w_diff = fwht_inplace(f_diff) * inv_scale
    assert abs(float(w_sum.sum()) - 1.0) < 1e-11
    w0 = 0.5 * (w_sum + w_diff)
    w1 = 0.5 * (w_sum - w_diff)
    assert float(w0.min()) > -1e-12 and float(w1.min()) > -1e-12
    return np.clip(w0, 0.0, 1.0), np.clip(w1, 0.0, 1.0), active_dets


def exact_bayes_risk(
    w0_true: np.ndarray,
    w1_true: np.ndarray,
    w0_prior: np.ndarray,
    w1_prior: np.ndarray,
    tie_rtol: float = 1e-13,
) -> float:
    """Exact population logical error risk ``R_P(delta_Q^*)`` under true masses ``P``."""
    tot_q = w0_prior + w1_prior
    diff_q = w0_prior - w1_prior
    ties = np.abs(diff_q) <= tie_rtol * np.maximum(tot_q, 1e-300)
    choose_1 = (~ties) & (diff_q < 0.0)
    choose_0 = (~ties) & (diff_q > 0.0)
    err = np.zeros_like(w0_true)
    err[choose_0] = w1_true[choose_0]
    err[choose_1] = w0_true[choose_1]
    err[ties] = 0.5 * (w0_true[ties] + w1_true[ties])
    return float(err.sum())


def exact_truncation_regret(
    w0_true: np.ndarray,
    w1_true: np.ndarray,
    w0_prior: np.ndarray,
    w1_prior: np.ndarray,
) -> dict[str, float]:
    """Compute exact model-misspecification regret ``Delta R_trunc = R_P(delta_Q^*) - R_P(delta_P^*)``."""
    r_opt = exact_bayes_risk(w0_true, w1_true, w0_true, w1_true)
    r_prior = exact_bayes_risk(w0_true, w1_true, w0_prior, w1_prior)
    return {
        "risk_full": r_opt,
        "risk_prior": r_prior,
        "regret": r_prior - r_opt,
        "regret_pp": 100.0 * (r_prior - r_opt),
        "ratio": r_prior / max(r_opt, 1e-300),
    }
