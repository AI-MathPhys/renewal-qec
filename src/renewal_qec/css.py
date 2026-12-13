"""Arbitrary-rate CSS stabilizer and quantum LDPC code analysis (Theorem 2 & Corollary S2).

Provides GF(2) linear-algebra primitives, canonical single-logical and
multi-logical CSS/qLDPC code constructors, random admissible CSS code sampling,
and exact verification of the universal arbitrary-rate finite-horizon
non-identifiability theorem (Theorem 2 & Corollary S2):

    lim_{p -> 0^+} v_burst(p; C, L_bar) = N_0 / (N_0 + N_max) = N_0 / (N_0 + N_{ell(L_bar)})

including exact Sum-Over-Subsets (SOS) dynamic programming over all 2^n x 2^k
mask-class states to verify all-interior-round finite-p convergence across all
2^k logical classes.
"""

from __future__ import annotations

from dataclasses import dataclass
from itertools import combinations
from typing import Any

import numpy as np


# =============================================================================
# GF(2) Linear Algebra & Logical-Quotient Machinery
# =============================================================================


def gf2_rref(mat: np.ndarray) -> tuple[np.ndarray, list[int]]:
    """Row-reduce binary matrix ``mat`` over GF(2), returning ``(nonzero_rows, pivot_cols)``."""
    arr = np.asarray(mat, dtype=np.uint8) & 1
    if arr.ndim != 2:
        raise ValueError(f"Expected 2D binary matrix, got shape {arr.shape}")
    if arr.shape[0] == 0:
        return np.zeros((0, arr.shape[1]), dtype=np.uint8), []
    m = arr.copy()
    rows, cols = m.shape
    pivs: list[int] = []
    r = 0
    for c in range(cols):
        if r >= rows:
            break
        piv = None
        for i in range(r, rows):
            if m[i, c]:
                piv = i
                break
        if piv is None:
            continue
        if piv != r:
            m[[r, piv]] = m[[piv, r]]
        for i in range(rows):
            if i != r and m[i, c]:
                m[i] ^= m[r]
        pivs.append(c)
        r += 1
    return m[:r], pivs


def gf2_nullspace(mat: np.ndarray) -> np.ndarray:
    """Return basis rows for ``ker(mat)`` over GF(2)."""
    arr = np.asarray(mat, dtype=np.uint8) & 1
    n = arr.shape[1]
    if arr.shape[0] == 0:
        return np.eye(n, dtype=np.uint8)
    rref, pivs = gf2_rref(arr)
    piv_set = set(pivs)
    free = [c for c in range(n) if c not in piv_set]
    basis = []
    for fc in free:
        vec = np.zeros(n, dtype=np.uint8)
        vec[fc] = 1
        for ri, pc in enumerate(pivs):
            if rref[ri, fc]:
                vec[pc] = 1
        basis.append(vec)
    return np.array(basis, dtype=np.uint8) if basis else np.zeros((0, n), dtype=np.uint8)


def in_rowspace(vec: np.ndarray, rref: np.ndarray, pivs: list[int]) -> bool:
    """Return True iff binary vector ``vec`` lies in the GF(2) span of ``rref``."""
    x = (np.asarray(vec, dtype=np.uint8).copy()) & 1
    for row, p in zip(rref, pivs):
        if x[p]:
            x ^= row
    return not np.any(x)


def gf2_inv(mat: np.ndarray) -> np.ndarray:
    """Invert an invertible k x k binary matrix over GF(2)."""
    k = mat.shape[0]
    aug = np.hstack([(np.asarray(mat, dtype=np.uint8).copy() & 1), np.eye(k, dtype=np.uint8)])
    rref, pivs = gf2_rref(aug)
    if len(pivs) != k or pivs[-1] != k - 1:
        raise ValueError("Matrix is not invertible over GF(2)")
    return rref[:, k:]


def span_bitmasks(basis: np.ndarray) -> np.ndarray:
    """Enumerate all ``2^dim`` integer bitmasks spanned by GF(2) ``basis`` rows."""
    dim = basis.shape[0]
    row_masks = [int(sum(int(b) << i for i, b in enumerate(row))) for row in basis]
    out = np.zeros(1 << dim, dtype=np.int64)
    for i, rm in enumerate(row_masks):
        step = 1 << i
        out[step : 2 * step] = out[:step] ^ rm
    return out


def build_logical_z_dual_basis(
    hx_rref: np.ndarray, hz_rref: np.ndarray
) -> tuple[np.ndarray, np.ndarray]:
    """Build canonical dual logical bases ``(L_X, M_logZ)`` of shape ``(k, n)``.

    Guarantees ``M_logZ @ H_X.T == 0`` and ``M_logZ @ L_X.T == I_k (mod 2)``, so
    that for every ``c in ker(H_Z)``, ``ell(c) = (M_logZ @ c) mod 2 in F_2^k``
    uniquely indexes the logical X coset ``c + S_X`` in ``ker(H_Z) / S_X``.
    """
    n = hz_rref.shape[1]
    ker_z = gf2_nullspace(hz_rref)
    ker_x = gf2_nullspace(hx_rref)
    k = n - hx_rref.shape[0] - hz_rref.shape[0]
    if k < 1:
        raise ValueError(f"Code encodes k={k} < 1 logical qubits")

    lx_rows = []
    cur = hx_rref.copy()
    cur_rref, cur_pivs = gf2_rref(cur)
    for row in ker_z:
        if not in_rowspace(row, cur_rref, cur_pivs):
            lx_rows.append(row.copy())
            cur = np.vstack([cur, row[None, :]]) if cur.shape[0] else row[None, :]
            cur_rref, cur_pivs = gf2_rref(cur)
            if len(lx_rows) == k:
                break
    lx = np.array(lx_rows, dtype=np.uint8)

    lz_rows = []
    cur = hz_rref.copy()
    cur_rref, cur_pivs = gf2_rref(cur)
    for row in ker_x:
        if not in_rowspace(row, cur_rref, cur_pivs):
            lz_rows.append(row.copy())
            cur = np.vstack([cur, row[None, :]]) if cur.shape[0] else row[None, :]
            cur_rref, cur_pivs = gf2_rref(cur)
            if len(lz_rows) == k:
                break
    lz = np.array(lz_rows, dtype=np.uint8)

    gram = (lz @ lx.T) & 1
    m_logz = (gf2_inv(gram) @ lz) & 1
    assert not np.any((m_logz @ hx_rref.T) & 1)
    assert np.array_equal((m_logz @ lx.T) & 1, np.eye(k, dtype=np.uint8))
    return lx, m_logz


def find_min_x_distance_and_stab(
    hx_rref: np.ndarray,
    hx_pivs: list[int],
    hz: np.ndarray,
    max_w: int = 5,
) -> tuple[int | None, int | None, list[int] | None]:
    r"""Exact meet-in-the-middle search up to weight ``max_w`` for:

    - ``d_X``: minimum weight of ``c in ker(H_Z) \ S_X``;
    - ``min_sx``: minimum nonzero weight of ``s in S_X`` (up to ``max_w``; else min row weight);
    - ``l_supp``: support indices of a minimum-weight logical X operator.
    """
    m_z, n = hz.shape
    col_masks = [0] * n
    for j in range(n):
        mask = 0
        for i in range(m_z):
            if hz[i, j]:
                mask |= 1 << i
        col_masks[j] = mask

    syn2: dict[int, list[tuple[int, int]]] = {}
    for i in range(n):
        for j in range(i + 1, n):
            s = col_masks[i] ^ col_masks[j]
            syn2.setdefault(s, []).append((i, j))

    min_s: int | None = None
    min_d: int | None = None
    l_supp: list[int] | None = None

    def register(supp: tuple[int, ...]) -> None:
        nonlocal min_s, min_d, l_supp
        v = np.zeros(n, dtype=np.uint8)
        v[list(supp)] = 1
        w = len(supp)
        if in_rowspace(v, hx_rref, hx_pivs):
            if min_s is None:
                min_s = w
        else:
            if min_d is None:
                min_d = w
                l_supp = list(supp)

    for i in range(n):
        if col_masks[i] == 0:
            register((i,))
    for i, j in syn2.get(0, []):
        register((i, j))
        if min_d is not None and min_s is not None:
            break
    if max_w >= 3 and (min_d is None or min_s is None):
        for i in range(n):
            for j, l in syn2.get(col_masks[i], []):
                if i < j:
                    register((i, j, l))
                    if min_d is not None and min_s is not None:
                        break
            if min_d is not None and min_s is not None:
                break
    if max_w >= 4 and min_d is None:
        for pairs in syn2.values():
            if len(pairs) < 2:
                continue
            for idx1 in range(len(pairs)):
                a, b = pairs[idx1]
                for idx2 in range(idx1 + 1, len(pairs)):
                    c, d = pairs[idx2]
                    if b < c:
                        register((a, b, c, d))
                        if min_d is not None:
                            break
                if min_d is not None:
                    break
            if min_d is not None:
                break
    if max_w >= 5 and min_d is None:
        for a in range(n):
            ma = col_masks[a]
            for b in range(a + 1, n):
                mab = ma ^ col_masks[b]
                for c in range(b + 1, n):
                    s = mab ^ col_masks[c]
                    for d, e in syn2.get(s, []):
                        if c < d:
                            register((a, b, c, d, e))
                            if min_d is not None:
                                break
                    if min_d is not None:
                        break
                if min_d is not None:
                    break
            if min_d is not None:
                break
    if max_w >= 7 and min_d is None:
        # Exact kernel fallback for small n (e.g. Repetition [[7,1,7]] or random d_X=7)
        ker_z = span_bitmasks(gf2_nullspace(hz))
        for mask in ker_z:
            if mask == 0:
                continue
            w = int(mask).bit_count()
            if (min_d is not None and w >= min_d) and (min_s is not None and w >= min_s):
                continue
            supp = tuple(i for i in range(n) if (int(mask) >> i) & 1)
            v = np.zeros(n, dtype=np.uint8)
            v[list(supp)] = 1
            if in_rowspace(v, hx_rref, hx_pivs):
                if min_s is None or w < min_s:
                    min_s = w
            else:
                if min_d is None or w < min_d:
                    min_d = w
                    l_supp = list(supp)

    if min_s is None:
        min_s = int(hx_rref.sum(1).min()) if hx_rref.shape[0] > 0 else n + 1
    return min_d, min_s, l_supp


# =============================================================================
# CSSCode Dataclass & Theorem 2 Verification
# =============================================================================


@dataclass(frozen=True)
class CSSCode:
    """A Calderbank-Shor-Steane (CSS) stabilizer code ``[[n, k, d_X]]``."""

    hx: np.ndarray
    hz: np.ndarray
    name: str = "CSSCode"
    family: str = "CSS"

    def __post_init__(self) -> None:
        hx = (np.asarray(self.hx, dtype=np.uint8) & 1)
        hz = (np.asarray(self.hz, dtype=np.uint8) & 1)
        if hx.ndim != 2 or hz.ndim != 2 or hx.shape[1] != hz.shape[1]:
            raise ValueError(f"Incompatible shapes: H_X={hx.shape}, H_Z={hz.shape}")
        if hx.shape[0] > 0 and np.any((hx @ hz.T) & 1):
            raise ValueError(f"{self.name}: H_X and H_Z do not commute (H_X H_Z^T != 0 mod 2)")
        object.__setattr__(self, "hx", hx)
        object.__setattr__(self, "hz", hz)

    @property
    def n(self) -> int:
        return int(self.hz.shape[1])

    @property
    def k(self) -> int:
        rx = gf2_rref(self.hx)[0].shape[0]
        rz = gf2_rref(self.hz)[0].shape[0]
        return int(self.n - rx - rz)

    @property
    def rate(self) -> float:
        return self.k / float(self.n)

    def verify_non_identifiability(
        self,
        max_d_search: int = 5,
        run_exact_interior: bool = False,
        check_k3: bool = False,
        scan_partitions: bool = False,
    ) -> dict[str, Any] | None:
        """Verify Theorem 2 for this CSS code across all ``2^k`` logical classes."""
        return verify_css_non_identifiability(
            self.hx,
            self.hz,
            name=self.name,
            family=self.family,
            max_d_search=max_d_search,
            run_exact_interior=run_exact_interior,
            check_k3=check_k3,
            scan_partitions=scan_partitions,
        )


def verify_css_non_identifiability(
    hx: np.ndarray,
    hz: np.ndarray,
    name: str = "CSSCode",
    family: str = "CSS",
    max_d_search: int = 5,
    run_exact_interior: bool = False,
    check_k3: bool = False,
    scan_partitions: bool = False,
) -> dict[str, Any] | None:
    """Verify Theorem 2 on any admissible ``[[n, k, d_X]]`` CSS code (``k >= 1``).

    Returns ``None`` if the code fails CSS orthogonality, has ``k < 1``, even or
    ``< 3`` X-distance, or contains a weight-1 X-stabilizer. Otherwise computes
    exact ``(N_0, N_{ell(L_bar)}, v_*)``, asserts the universal collapse
    ``N_ell = 0`` for all ``ell not in {0, ell(L_bar)}``, and optionally runs
    exact exhaustive all-interior-round finite-p summation at ``K = 2, 3``.
    """
    n = hz.shape[1]
    if hx.shape[0] > 0 and np.any((hx @ hz.T) & 1):
        return None
    hx_rref, hx_pivs = gf2_rref(hx)
    hz_rref, _ = gf2_rref(hz)
    rx, rz = hx_rref.shape[0], hz_rref.shape[0]
    k = n - rx - rz
    if k < 1:
        return None

    d_x, min_sx, l_supp = find_min_x_distance_and_stab(hx_rref, hx_pivs, hz_rref, max_w=max_d_search)
    if d_x is None or d_x < 3 or (d_x % 2 == 0) or min_sx is None or min_sx < 2 or l_supp is None:
        return None
    m = (d_x - 1) // 2

    _, m_logz = build_logical_z_dual_basis(hx_rref, hz_rref)
    hz_col = [sum((1 << i) for i in range(rz) if hz_rref[i, j]) for j in range(n)]
    mlog_col = [sum((1 << i) for i in range(k) if m_logz[i, j]) for j in range(n)]

    def syndrome_of(indices: list[int] | tuple[int, ...]) -> int:
        s = 0
        for q in indices:
            s ^= hz_col[q]
        return s

    def log_class_of_mask(mask: int) -> int:
        out = 0
        mm = mask
        while mm:
            lsb = mm & -mm
            q = lsb.bit_length() - 1
            out ^= mlog_col[q]
            mm ^= lsb
        return out

    def evaluate_partition(s1: list[int], s2: list[int]) -> dict[str, Any]:
        syn_s1 = syndrome_of(s1)
        syn_s2 = syndrome_of(s2)
        s1_mask = sum(1 << q for q in s1)
        s2_mask = sum(1 << q for q in s2)
        ell_lbar = log_class_of_mask(sum(1 << q for q in l_supp))
        assert ell_lbar != 0

        cand_a: list[tuple[int, int]] = []
        cand_b: list[tuple[int, int]] = []
        for w in range(1, m + 2):
            for comb in combinations(range(n), w):
                syn = 0
                for q in comb:
                    syn ^= hz_col[q]
                if syn == syn_s1:
                    am = sum(1 << q for q in comb)
                    cand_a.append((am, log_class_of_mask(am ^ s1_mask)))
                if syn == syn_s2:
                    bm = sum(1 << q for q in comb)
                    cand_b.append((bm, log_class_of_mask(bm ^ s2_mask)))

        n0 = 0
        n_by_ell: dict[int, int] = {}
        min_u_seen = 999
        both_nontrivial_min_u = 999
        for am, e1 in cand_a:
            for bm, e2 in cand_b:
                u_w = (am | bm).bit_count()
                if u_w < min_u_seen:
                    min_u_seen = u_w
                if e1 != 0 and e2 != 0 and u_w < both_nontrivial_min_u:
                    both_nontrivial_min_u = u_w
                if u_w <= m:
                    raise AssertionError(f"{name}: violated |A U B| >= m + 1 ({u_w} <= {m})")
                if u_w == m + 1:
                    inter_w = (am & bm).bit_count()
                    etot = e1 ^ e2
                    if etot == 0:
                        assert inter_w == 0, f"{name}: ell=0 pair has |A cap B|={inter_w}"
                        n0 += 1
                    else:
                        assert inter_w == 1, f"{name}: ell!=0 pair has |A cap B|={inter_w}"
                        assert (e1 == 0) ^ (e2 == 0), f"{name}: simultaneous nontrivial shift!"
                        n_by_ell[etot] = n_by_ell.get(etot, 0) + 1

        assert min_u_seen == m + 1 and n0 >= 1 and n_by_ell.get(ell_lbar, 0) >= 1
        assert len(n_by_ell) == 1 and ell_lbar in n_by_ell, (
            f"{name}: unexpected active classes {n_by_ell}"
        )
        n_max = int(n_by_ell[ell_lbar])
        return {
            "s1": s1,
            "s2": s2,
            "ell_lbar": int(ell_lbar),
            "N0": int(n0),
            "N_lbar": int(n_max),
            "n_other_nontrivial_leading": 0,
            "v_star": float(n0 / float(n0 + n_max)),
            "min_both_nontrivial_union": (
                int(both_nontrivial_min_u) if both_nontrivial_min_u < 999 else None
            ),
        }

    best = evaluate_partition(l_supp[:m], [l_supp[m]])

    partition_summary = None
    if scan_partitions and d_x <= 5:
        v_stars_seen = set()
        for s2_idx in range(d_x):
            rem = [q for idx, q in enumerate(l_supp) if idx != s2_idx]
            for s1_tup in combinations(rem, m):
                res_p = evaluate_partition(list(s1_tup), [l_supp[s2_idx]])
                v_stars_seen.add(round(res_p["v_star"], 10))
        partition_summary = {
            "n_distinct_v_star_on_lbar": len(v_stars_seen),
            "v_star_range_on_lbar": [float(min(v_stars_seen)), float(max(v_stars_seen))],
        }

    exact_check = None
    if run_exact_interior and n <= 18 and (n - rz) <= 11:
        ker_z = span_bitmasks(gf2_nullspace(hz_rref))
        n_ker = len(ker_z)
        ell_ker = np.array([log_class_of_mask(int(c)) for c in ker_z], dtype=np.int32)
        s1_m = sum(1 << q for q in best["s1"])
        s2_m = sum(1 << q for q in best["s2"])
        a_all = ker_z ^ s1_m
        b_all = ker_z ^ s2_m
        n_cls = 1 << k
        ell_target = best["ell_lbar"]

        if n_ker <= 64:
            union_m = a_all[:, None] | b_all[None, :]
            inter_m = a_all[:, None] & b_all[None, :]
            union_w = np.vectorize(lambda x: int(x).bit_count(), otypes=[np.int32])(union_m)
            inter_w = np.vectorize(lambda x: int(x).bit_count(), otypes=[np.int32])(inter_m)
            sym_w = union_w - inter_w
            bdry_ell = ell_ker[:, None] ^ ell_ker[None, :]
            nz_ker = [(int(c), int(c).bit_count(), int(el)) for c, el in zip(ker_z, ell_ker) if c != 0]
            min_int_tot_w = 999

            def eval_weights_direct(K_hor: int, p: float, v: float) -> np.ndarray:
                nonlocal min_int_tot_w
                ak = 1.0 - (K_hor + 1) * p + p * v
                bk = p * (1.0 - v)
                ck = p * v
                w_cls = np.zeros(n_cls, dtype=np.float64)
                wt_bdry = (ak ** (n - union_w)) * (bk ** sym_w) * (ck ** inter_w)
                np.add.at(w_cls, bdry_ell.ravel(), wt_bdry.ravel())
                if K_hor == 2:
                    for cm, cw, cel in nz_ker:
                        ok_i = np.flatnonzero((a_all & cm) == 0)
                        ok_j = np.flatnonzero((b_all & cm) == 0)
                        if len(ok_i) == 0 or len(ok_j) == 0:
                            continue
                        uw = union_w[np.ix_(ok_i, ok_j)]
                        iw = inter_w[np.ix_(ok_i, ok_j)]
                        sw = sym_w[np.ix_(ok_i, ok_j)]
                        tot = uw + cw
                        mt = int(tot.min())
                        if mt < min_int_tot_w:
                            min_int_tot_w = mt
                        wts = (ak ** (n - tot)) * (bk ** sw) * (ck ** iw) * (p ** cw)
                        els = bdry_ell[np.ix_(ok_i, ok_j)] ^ cel
                        np.add.at(w_cls, els.ravel(), wts.ravel())
                elif K_hor == 3:
                    for cm, cw, cel in nz_ker:
                        ok_i = np.flatnonzero((a_all & cm) == 0)
                        ok_j = np.flatnonzero((b_all & cm) == 0)
                        if len(ok_i) == 0 or len(ok_j) == 0:
                            continue
                        uw = union_w[np.ix_(ok_i, ok_j)]
                        iw = inter_w[np.ix_(ok_i, ok_j)]
                        sw = sym_w[np.ix_(ok_i, ok_j)]
                        tot = uw + cw
                        wts = 2.0 * (ak ** (n - tot)) * (bk ** sw) * (ck ** iw) * (p ** cw)
                        els = bdry_ell[np.ix_(ok_i, ok_j)] ^ cel
                        np.add.at(w_cls, els.ravel(), wts.ravel())
                    for cm1, cw1, cel1 in nz_ker:
                        for cm2, cw2, cel2 in nz_ker:
                            if cm1 & cm2:
                                continue
                            cm, cw, cel = cm1 | cm2, cw1 + cw2, cel1 ^ cel2
                            ok_i = np.flatnonzero((a_all & cm) == 0)
                            ok_j = np.flatnonzero((b_all & cm) == 0)
                            if len(ok_i) == 0 or len(ok_j) == 0:
                                continue
                            uw = union_w[np.ix_(ok_i, ok_j)]
                            iw = inter_w[np.ix_(ok_i, ok_j)]
                            sw = sym_w[np.ix_(ok_i, ok_j)]
                            tot = uw + cw
                            wts = (ak ** (n - tot)) * (bk ** sw) * (ck ** iw) * (p ** cw)
                            els = bdry_ell[np.ix_(ok_i, ok_j)] ^ cel
                            np.add.at(w_cls, els.ravel(), wts.ravel())
                return w_cls

            eval_weights = eval_weights_direct
            do_k3 = check_k3
        else:
            pop_lut = np.array([int(x).bit_count() for x in range(1 << n)], dtype=np.int32)
            full_mask = (1 << n) - 1
            nz_ker_masks = np.array([int(c) for c in ker_z if c != 0], dtype=np.int32)
            nz_ker_w = pop_lut[nz_ker_masks]
            nz_ker_ell = np.array([int(el) for c, el in zip(ker_z, ell_ker) if c != 0], dtype=np.int32)

            key_counts: dict[int, int] = {}
            shift_iw = k
            shift_u = k + 5
            mask_ell = (1 << k) - 1
            for i0 in range(0, n_ker, 128):
                ac = a_all[i0 : i0 + 128, None]
                ec = ell_ker[i0 : i0 + 128, None]
                um = ac | b_all[None, :]
                im = ac & b_all[None, :]
                iw = pop_lut[im]
                el = ec ^ ell_ker[None, :]
                keys = (um.astype(np.int64) << shift_u) | (iw.astype(np.int64) << shift_iw) | el.astype(np.int64)
                uk, uc = np.unique(keys.ravel(), return_counts=True)
                for kk, cc in zip(uk.tolist(), uc.tolist()):
                    key_counts[kk] = key_counts.get(kk, 0) + cc

            agg_keys = np.fromiter(key_counts.keys(), dtype=np.int64)
            agg_cnts = np.fromiter(key_counts.values(), dtype=np.float64)
            agg_u = (agg_keys >> shift_u).astype(np.int32)
            agg_iw = ((agg_keys >> shift_iw) & 31).astype(np.int32)
            agg_ell = (agg_keys & mask_ell).astype(np.int32)
            agg_uw = pop_lut[agg_u]
            agg_sw = agg_uw - agg_iw

            min_u_subset = np.full(1 << n, 999, dtype=np.int32)
            np.minimum.at(min_u_subset, agg_u, agg_uw)
            for bit in range(n):
                step = 1 << bit
                reshaped = min_u_subset.reshape(-1, 2, step)
                reshaped[:, 1, :] = np.minimum(reshaped[:, 1, :], reshaped[:, 0, :])
            min_int_tot_w = int((min_u_subset[full_mask ^ nz_ker_masks] + nz_ker_w).min())

            k3_pairs_mask = k3_pairs_w = k3_pairs_ell = k3_pairs_cnt = None
            do_k3 = check_k3 and n_ker <= 2048
            if do_k3:
                pair_counts: dict[int, int] = {}
                for idx1 in range(len(nz_ker_masks)):
                    cm1 = int(nz_ker_masks[idx1])
                    el1 = int(nz_ker_ell[idx1])
                    disj = np.flatnonzero((nz_ker_masks & cm1) == 0)
                    if len(disj) == 0:
                        continue
                    um2 = nz_ker_masks[disj] | cm1
                    el2 = nz_ker_ell[disj] ^ el1
                    pkeys = (um2.astype(np.int64) << k) | el2.astype(np.int64)
                    uk, uc = np.unique(pkeys, return_counts=True)
                    for kk, cc in zip(uk.tolist(), uc.tolist()):
                        pair_counts[kk] = pair_counts.get(kk, 0) + cc
                pk = np.fromiter(pair_counts.keys(), dtype=np.int64)
                k3_pairs_cnt = np.fromiter(pair_counts.values(), dtype=np.float64)
                k3_pairs_mask = (pk >> k).astype(np.int32)
                k3_pairs_ell = (pk & mask_ell).astype(np.int32)
                k3_pairs_w = pop_lut[k3_pairs_mask]

            def eval_weights_sos(K_hor: int, p: float, v: float) -> np.ndarray:
                ak = 1.0 - (K_hor + 1) * p + p * v
                bk = p * (1.0 - v)
                ck = p * v
                wts = agg_cnts * (ak ** (n - agg_uw)) * (bk ** agg_sw) * (ck ** agg_iw)
                s_tab = np.zeros((1 << n, n_cls), dtype=np.float64)
                np.add.at(s_tab, (agg_u, agg_ell), wts)
                for bit in range(n):
                    step = 1 << bit
                    view = s_tab.reshape(-1, 2, step, n_cls)
                    view[:, 1, :, :] += view[:, 0, :, :]
                w_cls = s_tab[full_mask].copy()
                ratio = p / ak
                comp1 = full_mask ^ nz_ker_masks
                fac1 = float(K_hor - 1) * (ratio ** nz_ker_w)
                for cel in np.unique(nz_ker_ell):
                    sel = nz_ker_ell == cel
                    contrib = (fac1[sel, None] * s_tab[comp1[sel]]).sum(axis=0)
                    w_cls[np.arange(n_cls) ^ int(cel)] += contrib
                if K_hor == 3 and k3_pairs_mask is not None and k3_pairs_cnt is not None and k3_pairs_w is not None and k3_pairs_ell is not None:
                    comp2 = full_mask ^ k3_pairs_mask
                    fac2 = k3_pairs_cnt * (ratio ** k3_pairs_w)
                    for cel in np.unique(k3_pairs_ell):
                        sel = k3_pairs_ell == cel
                        contrib = (fac2[sel, None] * s_tab[comp2[sel]]).sum(axis=0)
                        w_cls[np.arange(n_cls) ^ int(cel)] += contrib
                return w_cls

            eval_weights = eval_weights_sos

        def bisect_v(K_hor: int, p: float) -> tuple[float, float]:
            lo, hi = 1e-6, 1.0 - 1e-6
            f_lo = float(eval_weights(K_hor, p, lo)[1:].max() - eval_weights(K_hor, p, lo)[0])
            f_hi = float(eval_weights(K_hor, p, hi)[1:].max() - eval_weights(K_hor, p, hi)[0])
            assert f_lo < 0.0 and f_hi > 0.0, f"{name} K={K_hor} p={p}: no sign flip"
            for _ in range(52):
                mid = 0.5 * (lo + hi)
                wm = eval_weights(K_hor, p, mid)
                if float(wm[1:].max() - wm[0]) > 0.0:
                    hi = mid
                else:
                    lo = mid
            v_root = 0.5 * (lo + hi)
            w_above = eval_weights(K_hor, p, min(0.95, v_root + 0.05))
            assert int(np.argmax(w_above)) == ell_target
            w_mid = eval_weights(K_hor, p, best["v_star"])
            other_mask = np.ones(n_cls, dtype=bool)
            other_mask[0] = False
            other_mask[ell_target] = False
            max_other = float(w_mid[other_mask].max() / w_mid[0]) if np.any(other_mask) else 0.0
            return v_root, max_other

        v_k2_1e4, max_other_k2_1e4 = bisect_v(2, 1e-4)
        v_k2_1e3, _ = bisect_v(2, 1e-3)
        err_k3_1e4 = float(bisect_v(3, 1e-4)[0] - best["v_star"]) if do_k3 else None
        assert min_int_tot_w >= m + 2, f"{name}: min interior weight {min_int_tot_w} < {m + 2}"
        exact_check = {
            "n_ker_z": int(n_ker),
            "min_interior_total_weight": int(min_int_tot_w),
            "diff_exact_K2_p1e4": float(v_k2_1e4 - best["v_star"]),
            "diff_exact_K2_p1e3": float(v_k2_1e3 - best["v_star"]),
            "diff_exact_K3_p1e4": err_k3_1e4,
            "max_other_class_ratio_K2_p1e4": max_other_k2_1e4,
        }

    return {
        "name": name,
        "family": family,
        "n": int(n),
        "k": int(k),
        "rate": float(k / n),
        "d_x": int(d_x),
        "min_x_stab_weight": int(min_sx),
        "max_hx_weight": int(hx.sum(1).max()) if hx.shape[0] > 0 else 0,
        "max_hz_weight": int(hz.sum(1).max()) if hz.shape[0] > 0 else 0,
        **best,
        "partition_scan": partition_summary,
        "exact_all_interior": exact_check,
    }


# =============================================================================
# Canonical Single-Logical, Multi-Logical & Quantum LDPC Code Constructors
# =============================================================================


def repetition_check(d: int) -> np.ndarray:
    """Classical ``(d - 1) x d`` repetition-code parity-check matrix."""
    h = np.zeros((d - 1, d), dtype=np.uint8)
    for i in range(d - 1):
        h[i, i] = h[i, i + 1] = 1
    return h


def repetition_code(d: int) -> CSSCode:
    """Classical/CSS repetition code ``[[d, 1, d]]`` (X-fault sector)."""
    return CSSCode(
        hx=np.zeros((0, d), dtype=np.uint8),
        hz=repetition_check(d),
        name=f"Repetition [[{d},1,{d}]]",
        family="Repetition",
    )


def steane_code() -> CSSCode:
    """Self-dual Steane ``[[7, 1, 3]]`` CSS code."""
    h = quantum_hamming_code(3).hz
    return CSSCode(hx=h.copy(), hz=h.copy(), name="Steane [[7,1,3]]", family="Quantum Hamming CSS")


def shor_code(sector: str = "x") -> CSSCode:
    """Shor ``[[9, 1, 3]]`` CSS code in its X-fault or degenerate Z-fault sector."""
    hz = np.zeros((6, 9), dtype=np.uint8)
    for b in range(3):
        hz[2 * b, 3 * b] = hz[2 * b, 3 * b + 1] = 1
        hz[2 * b + 1, 3 * b + 1] = hz[2 * b + 1, 3 * b + 2] = 1
    hx = np.array(
        [[1, 1, 1, 1, 1, 1, 0, 0, 0], [0, 0, 0, 1, 1, 1, 1, 1, 1]], dtype=np.uint8
    )
    if sector.lower() == "x":
        return CSSCode(hx=hx, hz=hz, name="Shor [[9,1,3]] (X-fault sector)", family="Shor CSS")
    if sector.lower() == "z":
        return CSSCode(hx=hz, hz=hx, name="Shor [[9,1,3]] (Z-fault sector, deg.)", family="Shor CSS")
    raise ValueError(f"Unknown sector {sector!r}; expected 'x' or 'z'")


def rotated_surface_d3_code() -> CSSCode:
    """Distance-3 rotated surface code ``[[9, 1, 3]]`` (X-fault sector)."""
    hz = np.array(
        [
            [1, 1, 0, 0, 0, 0, 0, 0, 0],
            [0, 1, 1, 0, 1, 1, 0, 0, 0],
            [0, 0, 0, 1, 1, 0, 1, 1, 0],
            [0, 0, 0, 0, 0, 0, 0, 1, 1],
        ],
        dtype=np.uint8,
    )
    hx = np.array(
        [
            [1, 1, 0, 1, 1, 0, 0, 0, 0],
            [0, 0, 1, 0, 0, 1, 0, 0, 0],
            [0, 0, 0, 1, 0, 0, 1, 0, 0],
            [0, 0, 0, 0, 1, 1, 0, 1, 1],
        ],
        dtype=np.uint8,
    )
    return CSSCode(hx=hx, hz=hz, name="Rotated surface [[9,1,3]]", family="Rotated surface")


def toric_code(L: int) -> CSSCode:
    """``L x L`` toric code ``[[2 L^2, 2, L]]`` with weight-4 X and Z checks."""
    n = 2 * L * L

    def h_edge(x: int, y: int) -> int:
        return (x % L) * L + (y % L)

    def v_edge(x: int, y: int) -> int:
        return L * L + (x % L) * L + (y % L)

    hx = np.zeros((L * L, n), dtype=np.uint8)
    hz = np.zeros((L * L, n), dtype=np.uint8)
    for x in range(L):
        for y in range(L):
            idx = x * L + y
            hx[idx, [h_edge(x, y), h_edge(x - 1, y), v_edge(x, y), v_edge(x, y - 1)]] = 1
            hz[idx, [h_edge(x, y), h_edge(x, y + 1), v_edge(x, y), v_edge(x + 1, y)]] = 1
    return CSSCode(hx=hx, hz=hz, name=f"Toric [[{n},2,{L}]]", family="Toric qLDPC")


def quantum_hamming_code(r: int) -> CSSCode:
    """Self-dual CSS Quantum Hamming code ``[[2^r - 1, 2^r - 1 - 2r, 3]]`` (``r >= 3``)."""
    n = (1 << r) - 1
    h = np.zeros((r, n), dtype=np.uint8)
    for j in range(1, n + 1):
        for b in range(r):
            h[b, j - 1] = (j >> b) & 1
    return CSSCode(
        hx=h, hz=h.copy(), name=f"Quantum Hamming [[{n},{n - 2 * r},3]]", family="Quantum Hamming CSS"
    )


def quantum_bch_31_11_5() -> CSSCode:
    """Self-dual CSS Quantum BCH code ``[[31, 11, 5]]``."""
    def gf32_mul(a: int, b: int) -> int:
        res = 0
        for _ in range(5):
            if b & 1:
                res ^= a
            a <<= 1
            if a & 32:
                a ^= 37
            b >>= 1
        return res

    def gf32_pow(a: int, e: int) -> int:
        r = 1
        for _ in range(e):
            r = gf32_mul(r, a)
        return r

    h = np.zeros((10, 31), dtype=np.uint8)
    for j in range(31):
        a1 = gf32_pow(2, j)
        a3 = gf32_pow(2, (3 * j) % 31)
        for b in range(5):
            h[b, j] = (a1 >> b) & 1
            h[5 + b, j] = (a3 >> b) & 1
    return CSSCode(hx=h, hz=h.copy(), name="Quantum BCH [[31,11,5]]", family="Quantum BCH CSS")


def hypergraph_product_code(h1: np.ndarray, h2: np.ndarray, name: str = "HGP") -> CSSCode:
    """Tillich-Zemor hypergraph-product quantum LDPC code from classical checks ``h1, h2``."""
    r1, n1 = h1.shape
    r2, n2 = h2.shape
    hx = np.hstack([np.kron(h1, np.eye(n2, dtype=np.uint8)), np.kron(np.eye(r1, dtype=np.uint8), h2.T)])
    hz = np.hstack([np.kron(np.eye(n1, dtype=np.uint8), h2), np.kron(h1.T, np.eye(r2, dtype=np.uint8))])
    return CSSCode(hx=(hx & 1).astype(np.uint8), hz=(hz & 1).astype(np.uint8), name=name, family="Hypergraph-Product qLDPC")


def shor_hamming_code() -> CSSCode:
    """Degenerate multi-logical Shor-Hamming ``[[21, 4, 3]]`` CSS code (14 wt-2 X-stabilizers)."""
    h_ham7 = quantum_hamming_code(3).hz
    hx = np.kron(np.eye(7, dtype=np.uint8), repetition_check(3))
    hz = np.kron(h_ham7, np.ones((1, 3), dtype=np.uint8))
    return CSSCode(hx=hx, hz=hz, name="Shor-Hamming [[21,4,3]] (deg.)", family="Degenerate CSS")


def generalized_bicycle_code(
    L: int, shifts_a: list[int], shifts_b: list[int], name: str | None = None
) -> CSSCode:
    """Generalized Bicycle quasi-cyclic qLDPC code ``H_X = [A, B], H_Z = [B^T, A^T]``."""
    def circ(shifts: list[int]) -> np.ndarray:
        m = np.zeros((L, L), dtype=np.uint8)
        for s in shifts:
            for i in range(L):
                m[i, (i + s) % L] ^= 1
        return m

    a, b = circ(shifts_a), circ(shifts_b)
    hx = np.hstack([a, b])
    hz = np.hstack([b.T, a.T])
    return CSSCode(
        hx=hx,
        hz=hz,
        name=name or f"GB (L={L})",
        family="Generalized Bicycle qLDPC",
    )


def sample_random_css_codes(
    quotas: list[tuple[int, int, int]],
    seed: int = 20261209,
    run_exact_interior: bool = True,
    check_k3: bool = True,
) -> list[dict[str, Any]]:
    """Sample admissible random ``[[n, k, d_X]]`` CSS codes matching ``(k, d_X, count)`` quotas."""
    rng = np.random.default_rng(seed)
    results: list[dict[str, Any]] = []
    seen: set[bytes] = set()
    for target_k, target_d, quota in quotas:
        got = 0
        attempts = 0
        while got < quota and attempts < 80000:
            attempts += 1
            if target_d == 3:
                n = int(rng.integers(max(7, target_k + 4), min(13, target_k + 9)))
                rx = int(rng.integers(1, min(4, n - target_k - 2)))
                rz = n - rx - target_k
                if rz < 3 or (n - rz) > 7:
                    continue
            else:
                n = int(rng.integers(11, 15))
                rx = int(rng.integers(1, 3))
                rz = n - rx - target_k
                if rz < 7:
                    continue
            hx_rref, _ = gf2_rref(rng.integers(0, 2, size=(rx, n), dtype=np.uint8))
            if hx_rref.shape[0] != rx:
                continue
            if any(int(s).bit_count() == 1 for s in span_bitmasks(hx_rref) if s != 0):
                continue
            ker_x = gf2_nullspace(hx_rref)
            if ker_x.shape[0] < rz:
                continue
            hz_raw = (rng.integers(0, 2, size=(rz, ker_x.shape[0]), dtype=np.uint8) @ ker_x) & 1
            hz_rref, _ = gf2_rref(hz_raw)
            if hz_rref.shape[0] != rz:
                continue
            key = hx_rref.tobytes() + b"|" + hz_rref.tobytes()
            if key in seen:
                continue
            rec = verify_css_non_identifiability(
                hx_rref,
                hz_rref,
                name=f"Rand-k{target_k}-d{target_d}-{got + 1:02d} [[{n},{target_k},{target_d}]]",
                family="Random CSS",
                max_d_search=target_d,
                run_exact_interior=run_exact_interior,
                check_k3=check_k3,
            )
            if rec is None or rec["k"] != target_k or rec["d_x"] != target_d:
                continue
            seen.add(key)
            results.append(rec)
            got += 1
        if got < quota:
            raise RuntimeError(f"Only found {got}/{quota} random CSS codes for k={target_k}, d={target_d}")
    return results
