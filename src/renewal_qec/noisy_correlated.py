"""Noisy syndrome extraction and spatially correlated background extensions (SI Sections A.5.1–A.5.3).

Implements exact MacWilliams Walsh-Hadamard (FWHT) logical-coset evaluation and
combinatorial witness-invariant analysis for:

- **Theorem S2** (phenomenological noisy intermediate syndrome extraction with
  ideal terminal syndrome under joint noise scaling ``q^{K * mu_min} / p -> kappa < kappa_c``,
  including proportional scaling ``q = c * p`` and ``q^K = o(p)``).
- **Corollary S3** (joint noise-scaling dichotomy, global disappearance under fixed
  intermediate readout noise ``q in (0, 1/2)`` on even-stabilizer odd-distance
  single-logical CSS codes, and Theorem S3 on terminal data-qubit readout error ``q_data = c_data * p``).
- **Theorem S4** (superimposed independent common spatially correlated background
  fault processes — weak ``p_e = o(p^{|e|})`` and critical ``p_e = c_e * p^{|e|}`` —
  simultaneously with noisy syndrome extraction).
- **Proposition S2** (generalized hyperedge fault distance ``d_eff`` governing
  survival vs. collapse under linear-rate correlated pairs ``p_2 = c_2 * p``).
"""

from __future__ import annotations

import itertools
from typing import Any, Sequence

import numpy as np
from scipy.optimize import minimize_scalar

from renewal_qec.css import CSSCode, gf2_nullspace, gf2_rref
from renewal_qec.exact_bayes import fwht_inplace


def logical_z_basis(code: CSSCode) -> np.ndarray:
    """Return a ``(k, n)`` binary matrix of independent logical-Z representatives."""
    ker_hx = gf2_nullspace(code.hx)
    hz_rref, _ = gf2_rref(code.hz)
    basis = [row.copy() for row in hz_rref if row.any()]
    lzs: list[np.ndarray] = []
    for vec in ker_hx:
        if basis:
            mat_old = np.vstack(basis)
            r_old, _ = gf2_rref(mat_old)
            rk_old = sum(int(row.any()) for row in r_old)
            mat_new = np.vstack(basis + [vec])
        else:
            rk_old = 0
            mat_new = vec[None, :]
        r_new, _ = gf2_rref(mat_new)
        rk_new = sum(int(row.any()) for row in r_new)
        if rk_new > rk_old:
            lzs.append(vec.astype(np.int64))
            basis.append(vec.copy())
    return np.asarray(lzs, dtype=np.int64)


def _bit_parity_u32(arr: np.ndarray, mask: int) -> np.ndarray:
    x = arr & np.uint32(mask)
    x ^= x >> np.uint32(16)
    x ^= x >> np.uint32(8)
    x ^= x >> np.uint32(4)
    x ^= x >> np.uint32(2)
    x ^= x >> np.uint32(1)
    return (x & np.uint32(1)).astype(np.int32)


def exact_css_noisy_correlated_cosets(
    hz: np.ndarray,
    lz: np.ndarray,
    K: int,
    p: float,
    v: float,
    q_meas: float = 0.0,
    bg_hyperedges: Sequence[tuple[Sequence[int], float]] = (),
    q_data_term: float = 0.0,
) -> tuple[np.ndarray, np.ndarray]:
    """Compute exact ``(W_0, W_1)`` over all ``2^{r(K+1)}`` cumulative syndrome records.

    Parameters
    ----------
    hz:
        Binary ``(r, n)`` Z-check matrix of a single-logical CSS code.
    lz:
        Binary length-``n`` logical-Z vector defining the logical X parity.
    K:
        Calibration horizon (``K >= 2``); deployment consists of ``T = K + 1`` rounds.
    p:
        Stationary single-qubit renewal fault rate (``0 < p < 1/(K + 1)``).
    v:
        Lag-``K`` renewal return probability (``r_1 = ... = r_{K-1} = 0, r_K = v``).
    q_meas:
        Independent bit-flip probability on each intermediate check measurement
        in rounds ``t = 1, ..., K`` (terminal round ``K + 1`` is ideal unless
        ``q_data_term > 0``).
    bg_hyperedges:
        Sequence of ``(qubits, p_e)`` pairs specifying independent common spatially
        correlated background Pauli-X hyperedges applied identically per round.
    q_data_term:
        Optional independent terminal data-qubit readout bit-flip probability.

    Returns
    -------
    tuple[np.ndarray, np.ndarray]
        Exact joint probabilities ``(W_0, W_1)`` indexed by the ``r(K+1)``-bit
        cumulative syndrome integer (bits ``t*r + c`` for round ``t = 0..K``,
        check ``c = 0..r-1``).
    """
    hz_i = np.asarray(hz, dtype=np.int64) % 2
    lz_i = np.asarray(lz, dtype=np.int64).reshape(-1) % 2
    r, n = hz_i.shape
    T = K + 1
    m_bits = r * T
    if m_bits > 24:
        raise ValueError(f"Syndrome bit width r*(K+1)={m_bits} exceeds FWHT limit (24)")
    n_syn = 1 << m_bits

    # Exact (K+1)-round single-qubit dead-time renewal word probabilities
    wp = np.zeros(1 << T, dtype=np.float64)
    wp[0] = 1.0 - T * p + p * v
    wp[1 << 0] = p * (1.0 - v)
    wp[1 << K] = p * (1.0 - v)
    for t in range(1, K):
        wp[1 << t] = p
    wp[(1 << 0) | (1 << K)] = p * v
    if wp.min() < -1e-15:
        raise ValueError(f"Invalid renewal word probabilities (min={wp.min()})")
    wp = np.clip(wp, 0.0, 1.0)
    phat = fwht_inplace(wp.copy())

    idx = np.arange(n_syn, dtype=np.uint32)
    f_sum = np.ones(n_syn, dtype=np.float64)
    f_diff = np.ones(n_syn, dtype=np.float64)

    def effect_mask(syn_vec: np.ndarray, start_t: int) -> int:
        mask = 0
        for tau in range(start_t, T):
            for c in range(r):
                if syn_vec[c]:
                    mask |= 1 << (tau * r + c)
        return mask

    # 1. Independent single-qubit renewal processes
    full_t_mask = (1 << T) - 1
    for j in range(n):
        sj = hz_i[:, j]
        u0 = np.zeros(n_syn, dtype=np.int32)
        for t in range(T):
            m_jt = effect_mask(sj, t)
            if m_jt:
                u0 |= _bit_parity_u32(idx, m_jt) << t
        f_sum *= phat[u0]
        if lz_i[j]:
            f_diff *= phat[u0 ^ full_t_mask]
        else:
            f_diff *= phat[u0]

    # 2. Phenomenological intermediate check-readout noise (rounds 0..K-1)
    if q_meas > 0.0:
        fac = 1.0 - 2.0 * float(q_meas)
        for t in range(K):
            for c in range(r):
                hit = (idx & np.uint32(1 << (t * r + c))) != 0
                f_sum[hit] *= fac
                f_diff[hit] *= fac

    # 3. Optional destructive terminal data-qubit readout error
    if q_data_term > 0.0:
        fac = 1.0 - 2.0 * float(q_data_term)
        for j in range(n):
            m_j = effect_mask(hz_i[:, j], K)
            h0 = _bit_parity_u32(idx, m_j) != 0
            f_sum[h0] *= fac
            h1 = ~h0 if lz_i[j] else h0
            f_diff[h1] *= fac

    # 4. Independent common spatially correlated background hyperedges per round
    for e_qubits, p_e in bg_hyperedges:
        if p_e <= 0.0:
            continue
        fac = 1.0 - 2.0 * float(p_e)
        ev = np.zeros(n, dtype=np.int64)
        ev[list(e_qubits)] = 1
        se = (hz_i @ ev) % 2
        le = int((lz_i @ ev) % 2)
        for t in range(T):
            m_et = effect_mask(se, t)
            h0 = _bit_parity_u32(idx, m_et) != 0
            f_sum[h0] *= fac
            h1 = ~h0 if le else h0
            f_diff[h1] *= fac

    P = fwht_inplace(f_sum) / n_syn
    D = fwht_inplace(f_diff) / n_syn
    W0 = np.clip(0.5 * (P + D), 0.0, 1.0)
    W1 = np.clip(0.5 * (P - D), 0.0, 1.0)
    return W0, W1


def exact_minimax_relative_risk(
    w0_a: np.ndarray,
    w1_a: np.ndarray,
    w0_b: np.ndarray,
    w1_b: np.ndarray,
    tie_tol: float = 1e-15,
) -> dict[str, float | int]:
    """Exact randomized minimax absolute and relative excess risk between two laws."""
    ra_star = float(1.0 - np.sum(np.maximum(w0_a, w1_a)))
    rb_star = float(1.0 - np.sum(np.maximum(w0_b, w1_b)))
    diff_a = w1_a - w0_a
    diff_b = w1_b - w0_b
    n_rev = int(np.sum((diff_a * diff_b < 0.0) & (np.abs(diff_a) > tie_tol) & (np.abs(diff_b) > tie_tol)))

    if ra_star <= 0.0 or rb_star <= 0.0 or n_rev == 0:
        return {
            "bayes_risk_a": ra_star,
            "bayes_risk_b": rb_star,
            "minimax_abs_excess": 0.0,
            "minimax_rel_excess": 0.0,
            "n_reversing_records": n_rev,
        }

    # Exact 1D concave dual for randomized minimax relative excess risk
    def neg_dual_rel(lam: float) -> float:
        u0 = (lam / ra_star) * w0_a + ((1.0 - lam) / rb_star) * w0_b
        u1 = (lam / ra_star) * w1_a + ((1.0 - lam) / rb_star) * w1_b
        pick1 = u1 > u0
        ra = float(np.sum(np.where(pick1, w0_a, w1_a)))
        rb = float(np.sum(np.where(pick1, w0_b, w1_b)))
        return -(lam * (ra - ra_star) / ra_star + (1.0 - lam) * (rb - rb_star) / rb_star)

    def neg_dual_abs(lam: float) -> float:
        u0 = lam * w0_a + (1.0 - lam) * w0_b
        u1 = lam * w1_a + (1.0 - lam) * w1_b
        pick1 = u1 > u0
        ra = float(np.sum(np.where(pick1, w0_a, w1_a)))
        rb = float(np.sum(np.where(pick1, w0_b, w1_b)))
        return -(lam * (ra - ra_star) + (1.0 - lam) * (rb - rb_star))

    res_rel = minimize_scalar(neg_dual_rel, bounds=(0.0, 1.0), method="bounded", options={"xatol": 1e-12})
    res_abs = minimize_scalar(neg_dual_abs, bounds=(0.0, 1.0), method="bounded", options={"xatol": 1e-12})
    return {
        "bayes_risk_a": ra_star,
        "bayes_risk_b": rb_star,
        "minimax_abs_excess": max(0.0, -float(res_abs.fun)),
        "minimax_rel_excess": max(0.0, -float(res_rel.fun)),
        "n_reversing_records": n_rev,
    }


def noisy_witness_invariants(
    code: CSSCode,
    max_d_search: int = 5,
    horizons: Sequence[int] = (2, 3, 4),
) -> dict[str, Any]:
    """Compute exact noisy-syndrome witness invariants ``(mu_min, Q_ro(0), kappa_c)``.

    For the canonical witness partition ``(S_1, S_2, R)`` of ``code``, enumerates all
    weight-``m`` terminal error subsets ``U`` with ``H_Z e_U = H_Z e_R`` and computes:

    - ``mu_min``: minimum per-round intermediate syndrome discrepancy
      ``min_{E <= U} |H_Z e_E xor H_Z e_{S_1}| >= 1``.
    - ``Q_ro(0)`` for each horizon ``K``: integer count of weight-``m`` monotone
      error histories attaining ``sum_{t=1}^K |eta_t| = K * mu_min``.
    - ``Q_ro_coeffs`` for each horizon ``K``: polynomial coefficients ``c_b`` such that
      ``Q_ro(v) = sum_{b=0}^m c_b * (1 - v)^b``.
    - ``kappa_c = N_0 / Q_ro(0)``: exact sharp critical scaling threshold for
      ``kappa = lim q^{K * mu_min} / p``.
    """
    hz = code.hz.astype(np.int64) % 2
    n = code.n
    base = code.verify_non_identifiability(max_d_search=max_d_search, run_exact_interior=False)
    d = int(base["d_x"])
    m = (d - 1) // 2
    s1_idx = list(base["s1"])
    s2_idx = list(base["s2"])
    n0 = int(base["N0"])
    nl = int(base["N_lbar"])

    e_s1 = np.zeros(n, dtype=np.int64)
    e_s1[s1_idx] = 1
    e_s12 = np.zeros(n, dtype=np.int64)
    e_s12[s1_idx + s2_idx] = 1
    s1_syn = (hz @ e_s1) % 2
    stot_syn = (hz @ e_s12) % 2

    # Enumerate all weight-m subsets U with H_Z e_U = stot_syn
    u_list: list[tuple[int, ...]] = []
    for comb in itertools.combinations(range(n), m):
        eu = np.zeros(n, dtype=np.int64)
        eu[list(comb)] = 1
        if np.array_equal((hz @ eu) % 2, stot_syn):
            u_list.append(comb)

    mu_min = 10**9
    min_pairs: list[tuple[tuple[int, ...], frozenset[int]]] = []
    for u_set in u_list:
        for rlen in range(m + 1):
            for e_sub in itertools.combinations(u_set, rlen):
                ee = np.zeros(n, dtype=np.int64)
                if e_sub:
                    ee[list(e_sub)] = 1
                w = int(np.sum(((hz @ ee) % 2) ^ s1_syn))
                if w < mu_min:
                    mu_min = w
                    min_pairs = [(u_set, frozenset(e_sub))]
                elif w == mu_min:
                    min_pairs.append((u_set, frozenset(e_sub)))

    assert mu_min >= 1, f"Theorem S2 violation: mu_min={mu_min} < 1 for {code.name}"

    valid_by_u: dict[tuple[int, ...], list[frozenset[int]]] = {}
    for u_set, e_sub in min_pairs:
        valid_by_u.setdefault(u_set, []).append(e_sub)

    by_k: dict[str, dict[str, Any]] = {}
    for K in horizons:
        # Count monotone chains E_1 <= E_2 <= ... <= E_K <= U, tracking boundary fault count:
        # round 1 faults = |E_1|; round K+1 faults = |U \ E_K|; interior faults = |E_K \ E_1|.
        poly = [0] * (m + 1)
        for u_set, elist in valid_by_u.items():
            # DP over chain length t = 1..K indexed by (start_idx, curr_idx)
            ne = len(elist)
            le_mat = [[elist[i] <= elist[j] for j in range(ne)] for i in range(ne)]
            # counts[i][j] = number of monotone chains of current length starting at i, ending at j
            dp = [[1 if i == j else 0 for j in range(ne)] for i in range(ne)]
            for _ in range(K - 1):
                nxt = [[0] * ne for _ in range(ne)]
                for i in range(ne):
                    for j in range(ne):
                        c_ij = dp[i][j]
                        if c_ij:
                            for j2 in range(ne):
                                if le_mat[j][j2]:
                                    nxt[i][j2] += c_ij
                dp = nxt
            for i in range(ne):
                for j in range(ne):
                    c_ij = dp[i][j]
                    if c_ij:
                        n_bd = len(elist[i]) + (m - len(elist[j]))
                        poly[n_bd] += c_ij
        q_ro_0 = int(sum(poly))
        by_k[str(K)] = {
            "K": int(K),
            "total_min_flips": int(K * mu_min),
            "Q_ro_0": q_ro_0,
            "Q_ro_poly_in_1_minus_v": poly,
            "kappa_c": float(n0 / q_ro_0),
        }

    return {
        "name": code.name,
        "n": int(n),
        "k": int(code.k),
        "r_z": int(hz.shape[0]),
        "d_x": d,
        "m": m,
        "N0": n0,
        "N_lbar": nl,
        "v_star": float(base["v_star"]),
        "s1": s1_idx,
        "s2": s2_idx,
        "n_weight_m_rivals": len(u_list),
        "mu_min": int(mu_min),
        "by_horizon": by_k,
    }


def effective_hyperedge_distance(
    code: CSSCode,
    linear_hyperedges: Sequence[Sequence[int]],
    max_cost: int = 5,
) -> int:
    """Compute exact generalized fault distance ``d_eff(C, E_lin)`` (Proposition S2).

    Each elementary cost-1 event is either a single physical qubit ``{j}`` or a
    linear-rate correlated hyperedge ``e in linear_hyperedges``. Returns the minimum
    number of elementary events whose GF(2) sum is a nontrivial X-logical operator
    in ``ker(H_Z) \\ S_X``.
    """
    hz = code.hz.astype(np.int64) % 2
    hx = code.hx.astype(np.int64) % 2
    n = code.n

    # Build rowspace basis of S_X (rows of H_X) for fast membership check
    hx_rref, _ = gf2_rref(hx)
    sx_basis = [row.copy() for row in hx_rref if row.any()]
    sx_rank = len(sx_basis)

    def in_sx(vec: np.ndarray) -> bool:
        if not vec.any():
            return True
        if sx_rank == 0:
            return False
        mat = np.vstack(sx_basis + [vec])
        rref, _ = gf2_rref(mat)
        rk = sum(int(row.any()) for row in rref)
        return rk == sx_rank

    events: list[np.ndarray] = []
    for j in range(n):
        v = np.zeros(n, dtype=np.int64)
        v[j] = 1
        events.append(v)
    for eq in linear_hyperedges:
        v = np.zeros(n, dtype=np.int64)
        for q in eq:
            v[int(q)] ^= 1
        if v.any():
            events.append(v)

    # Deduplicate events
    unique_events = list({tuple(v.tolist()): v for v in events}.values())
    m_ev = len(unique_events)

    for cost in range(1, max_cost + 1):
        for comb in itertools.combinations(range(m_ev), cost):
            vec = np.zeros(n, dtype=np.int64)
            for idx in comb:
                vec ^= unique_events[idx]
            if not np.any((hz @ vec) % 2) and not in_sx(vec):
                return cost
    return max_cost + 1
