"""Two-state bursts with identical adjacent windows and different durations."""
from fractions import Fraction as F
from math import lcm
from typing import NamedTuple


def words(T, p, a, s):
    """Word probabilities by a two-state forward recursion in stationarity."""
    e = a / s                           # emission probability when active
    u = p * (1 - s) / (e - p)           # transition from quiet to active
    assert 0 < p < a < s < 1 and 0 < u < s
    assert (p/e)*s + (1-p/e)*u == p/e
    distribution = [(1-p/e, p/e)]
    for _ in range(T):
        nxt = []
        for quiet, active in distribution:
            q = quiet*(1-u) + active*(1-s)
            h = quiet*u + active*s
            nxt.extend(((q, h*(1-e)), (F(0), h*e)))
        distribution = nxt
    probs = [q+h for q, h in distribution]
    assert sum(probs) == 1 and min(probs) > 0
    # Every adjacent two-bit window has the same law under both models.
    for offset in range(T-1):
        window = [sum(w for z, w in enumerate(probs) if (z >> offset) & 3 == b)
                  for b in range(4)]
        assert window == [1-2*p+p*a, p*(1-a), p*(1-a), p*a]
    for k in range(1, T):
        r = sum(w for z, w in enumerate(probs) if (z & 1) and (z >> k) & 1)/p
        assert r == p + (e-p)*(s-u)**k
    return probs


def leading_words(T, a, s):
    """Coefficient of p for a nonzero word, constant term for the zero word.

    Only a single uninterrupted active interval [i,j] contributes at order p.
    It must span all the ones. Entry at i=0 has mass p/e. Later entry
    contributes p(1-s)/e to leading order. An exit before T costs 1-s.
    Additional active intervals cost at least one additional power of p.
    """
    e = a / s
    out = [F(1)]
    for w in range(1, 1 << T):
        first, last = (w & -w).bit_length()-1, w.bit_length()-1
        k = w.bit_count()
        value = sum((1-s)**(int(i > 0)+int(j < T-1))*s**(j-i)
                    * e**(k-1)*(1-e)**(j-i+1-k)
                    for i in range(first+1) for j in range(last, T))
        assert value > 0
        out.append(value)
    return out


def masses(T, probs, limit):
    """Joint integer masses in the two terminal classes for every syndrome.

    For observed XOR words (y,z), the three site words are (x,x^y,x^y^z).
    Terminal parity of site 1 labels the logical class relative to a fixed
    representative. This naming choice cannot affect Bayes or minimax loss.

    In the low-rate limit each nonzero site word costs one power of p. A
    history with <2 such words uniquely fixes the winning class at that
    order for both laws. Its losing class can still contribute at order p^2.
    Records with exactly two required nonzero words retain both p^2 masses.
    All-three-site histories are O(p^3) and drop out at this order.
    """
    den = lcm(*(x.denominator for x in probs))
    w = [int(x*den) for x in probs]
    N = 1 << T
    par = [x.bit_count() & 1 for x in range(N)]
    out = []
    for y in range(N):
        for z in range(N):
            common = None
            c = [0, 0]
            for x in range(N):
                j, k = x ^ y, x ^ y ^ z
                if limit:
                    order = (x != 0) + (j != 0) + (k != 0)
                    if order < 2:
                        assert common is None
                        common = par[x]
                    if order != 2:
                        continue
                c[par[x]] += w[x]*w[j]*w[k]
            out.append((c, common))
    if not limit:
        assert sum(sum(c) for c, _ in out) == den**3
    return out, den**3


def oracle(data):
    m, scale = data
    risk = sum(min(c) if winner is None else c[1-winner] for c, winner in m)
    assert risk > 0
    return risk, F(risk, scale)


def minimax(pairs):
    """Solve the two-law game exactly and certify optimality by a dual bound.

    Each disagreement costs (x,0) or (0,y) in relative excess. Start at
    (0,sum y) and exchange choices in increasing x/y, mixing at the crossing.
    The weight y/(x+y) of the crossing record gives a matching lower bound
    by minimizing this weighted loss separately at every record.
    """
    if not pairs:
        return F(0)
    A, B = F(0), sum(y for _, y in pairs)
    for x, y in sorted(pairs, key=lambda pair: pair[0]/pair[1]):
        if A+x >= B-y:
            t = (B-A)/(x+y)
            val = A+t*x
            assert 0 <= t <= 1 and val == B-t*y
            lam = y/(x+y)
            assert val == sum(min(lam*u, (1-lam)*v) for u, v in pairs)
            return val
        A, B = A+x, B-y
    raise AssertionError("minimax crossing missing")


class BurstRisks(NamedTuple):
    """Oracle errors (leading coefficients when p is None) and relative excess."""

    oracle_a: F
    oracle_b: F
    minimax_relative: F


def burst_risks(T: int, p: F | float | None, a: F | float) -> BurstRisks:
    """Solve the two-state burst game of Section A.8 in rational arithmetic.

    T is the number of ideal rounds. The active states persist with
    probabilities 1/2 and 9/10. Both laws have rate p and immediate
    return a. For p=None the first two fields are coefficients of p**2
    and the third is the limiting relative excess. This enumerates 8**T
    histories, so it is intended for short records. Floats use decimal
    strings. Pass Fraction objects for exact non-decimal inputs.
    """
    if type(T) is not int or T < 2:
        raise ValueError("Expected integer T >= 2")
    a = F(str(a))
    p = None if p is None else F(str(p))
    if not 0 < a < F(1, 2) or (p is not None and not 0 < p < a):
        raise ValueError("Expected 0 < p < a < 1/2, or p=None for the limit")
    laws = [masses(T, leading_words(T, a, s) if p is None else words(T, p, a, s),
                   limit=p is None) for s in (F(1, 2), F(9, 10))]
    (na, ra), (nb, rb) = map(oracle, laws)
    pairs = []
    for (ca, first), (cb, second) in zip(laws[0][0], laws[1][0]):
        assert first == second
        if first is not None:
            continue
        da, db = ca[0]-ca[1], cb[0]-cb[1]
        if da*db < 0:
            pairs.append((F(abs(da), na), F(abs(db), nb)))
    return BurstRisks(ra, rb, minimax(pairs))
