"""Exact fixed-p risks for the ideal K+1-round repetition experiment.

Run python check_truncation.py to verify against exhaustive small records and
write the illustrative table as CSV on stdout. No sampling. Python 3.10+.
"""

from fractions import Fraction as F
from itertools import product
from math import comb, lcm
from operator import itemgetter


def atoms(k, p, v):
    """Integer masses in the order 0, first, last, both, one interior."""
    a, b, c = 1 - (k + 1)*p + p*v, p*(1 - v), p*v
    den = lcm(a.denominator, b.denominator, c.denominator, p.denominator)
    vals = [int(x * den) for x in (a, b, b, c, p)]
    assert sum(vals[:4]) + (k - 1)*vals[4] == den
    return vals, den


def model(k, p):
    assert k >= 2 and 0 < p < F(1, k+2)
    return [atoms(k, p, v) for v in (p, F(3, 4), p/(1-(k-1)*p))]


def minimax(ra, rb, gaps):
    """Equalize normalized regrets on the optimal fractional tradeoff curve."""
    left, right = 0, sum(y for x, y in gaps)
    if not right:
        return F()
    for _, x, y in sorted(((F(y, x), x, y) for x, y in gaps),
                          key=itemgetter(0), reverse=True):
        if (left+x)*rb >= (right-y)*ra:
            return F(left*y+right*x, ra*y+rb*x)
        left += x
        right -= y
    raise AssertionError("missing intersection")


def score(k, d, p, records, extra):
    (_, da), (_, db), _ = model(k, p)
    ra, rb = extra
    trunc = rb
    gaps = []
    for mult, ((a0, a1), (b0, b1), (q0, q1)) in records:
        ra += mult*min(a0, a1)
        rb += mult*min(b0, b1)
        # Fixed deterministic tie convention. Ties with zero mass are harmless.
        assert q0 != q1 or b0 == b1
        trunc += mult*(b1 if q0 >= q1 else b0)
        if (a0-a1)*(b0-b1) < 0:
            gaps.append((mult*abs(a0-a1), mult*abs(b0-b1)))
    return F(ra, da**d), F(rb, db**d), F(trunc, db**d), minimax(ra, rb, gaps)


def exact(k, d, p):
    """Count boundary records modulo the four simultaneous endpoint shifts."""
    assert d >= 3 and d % 2
    laws = model(k, p)
    m = d//2
    powers = [[[x**j for j in range(d+1)] for x in law] for law, _ in laws]
    # Two-word orbits containing a nonconstant interior: {0,e_t} or {f,e_t}.
    extra = [(k-1)*sum(comb(d, j)*(a[j]*s[d-j]+c[d-j]*s[j])
                       for j in range(1, m+1)) for a, _, _, c, s in powers[:2]]

    def records():
        for i in range((d+3)//4, d+1):
            for j in range(min(i, d-i)+1):
                for l in range(min(i, d-i-j)+1):
                    u = d-i-j-l
                    # Lexicographically largest count tuple in each orbit.
                    # Odd d forbids any nonidentity stabilizer of the tuple.
                    if (i,j,l,u) < max((j,i,u,l), (l,u,i,j), (u,l,j,i)):
                        continue
                    mult = comb(d,i)*comb(d-i,j)*comb(d-i-j,l)
                    values = []
                    for a,b,_,c,s in powers:
                        even = (a[i]*c[u] + a[u]*c[i])*b[j+l]
                        odd = (a[j]*c[l] + a[l]*c[j])*b[i+u]
                        if i == d:  # all-zero syndrome also allows interior constants
                            odd += (k-1)*s[d]
                        values.append((even, odd))
                    yield mult, values
    return score(k, d, p, records(), extra)


def exhaustive(k, d, p):
    """Enumerate labelled words and solve the dual minimax problem separately."""
    laws = model(k, p)
    words = [0, 1, 1 << k, 1 + (1 << k)] + [1 << j for j in range(1, k)]
    lookup = [dict(zip(words, w[:4]+[w[4]]*(k-1))) for w, _ in laws]
    acc = {}
    for z in product(words, repeat=d):
        y = tuple(x ^ y for x, y in zip(z, z[1:]))
        bit = z[0].bit_count() % 2
        masses = acc.setdefault(y, [[0, 0] for _ in laws])
        for h, weights in enumerate(lookup):
            mass = 1
            for word in z:
                mass *= weights[word]
            masses[h][bit] += mass
    ra, rb = [sum(min(rec[h]) for rec in acc.values()) for h in [0, 1]]
    trunc = sum(b[int(q[0] >= q[1])] for _, b, q in acc.values())
    # If the adversary gives A prior weight t, the normalized excess
    # paid on a disagreement is min(t*x,(1-t)*y). Maximize over kinks.
    margins = [(F(abs(a[0]-a[1]), ra), F(abs(b[0]-b[1]), rb))
               for a, b, _ in acc.values() if (a[0]-a[1])*(b[0]-b[1]) < 0]
    dual = max((sum(min(t*x, (1-t)*y) for x, y in margins)
                for t in {y/(x+y) for x, y in margins}), default=F())
    return F(ra, laws[0][1]**d), F(rb, laws[1][1]**d), F(trunc, laws[1][1]**d), dual


def low_rate(k, d):
    """Extract leading p^r coefficients by integer rounding with certified slack.

    At fixed true v=3/4, any fixed decision rule has total coefficient l1
    norm <= (1+2*(K+1))**d, by tensorization of affine word masses.
    The Markov rule is fixed at all sufficiently small p here (endpoint votes,
    interior comparison, zero syndrome even). For the oracle, each nonzero
    class-margin polynomial has leading magnitude >= 4**(-d), hence its
    sign is stable when p times that l1 bound is below 4**(-d).
    """
    r = (d+1)//2
    scale = 4**d
    p = F(1, 8*scale*(2*k+3)**d)
    _, b, q, _ = exact(k, d, p)
    j = r if d == 3 else 2*r
    assert round(scale*b/p**r) == scale*comb(d,r)*(k-1 + (2+j)*F(1,4)**r)
    assert round(scale*q/p**r) == scale*comb(d,r)*(k-1 + 2*(1-F(3,4)**r))


if __name__ == "__main__":
    for k in (2, 3, 4):
        for d in range(3, 16, 2):
            low_rate(k, d)
    for k, ds in [(2, (3, 5, 7)), (3, (3, 5)), (4, (3, 5))]:
        for d in ds:
            for p in [F(3,100), F(1,20)]:
                assert exact(k, d, p) == exhaustive(k, d, p)
    print("K,p,d,oracle_A,oracle_B,markov_on_B,minimax_relative,markov_over_oracle_B")
    for p in [F(3,100), F(1,20)]:
        for d in [3,5,7,9,11,13,15,21,31,51,101]:
            a, b, q, mm = exact(2, d, p)
            print(2, float(p), d, *(f"{float(v):.10g}" for v in [a,b,q,mm,q/b]), sep=",")
