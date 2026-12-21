"""Exact leading-order check for odd repetition codes. Python 3, standard library.

Enumerate histograms of all allowed site words. Compute class-leading monomials
from every compatible history, without using the proof's record classification.
No random sampling or floating point arithmetic.
"""

from fractions import Fraction as Q
from math import comb, factorial, prod


def histograms(total, size):
    if size == 1:
        yield (total,)
        return
    for n in range(total + 1):
        for tail in histograms(total - n, size - 1):
            yield (n,) + tail


def coefficients(k, d):
    r = (d + 1) // 2
    f = 1 | (1 << k)
    words = [0, f] + [1 << j for j in range(k + 1)]
    support = set(words)
    fact = [factorial(j) for j in range(d + 1)]
    risks = [Q(0), Q(0)]
    margins = [Q(0), Q(0)]
    for counts in histograms(d, len(words)):
        occupied = {w: n for w, n in zip(words, counts) if n}
        # Same syndrome increments iff each site word is XOR-shifted by
        # the same g. Odd g changes the final logical class.
        shifts = [g for g in (z ^ next(iter(occupied)) for z in words)
                  if all((z ^ g) in support for z in occupied)]
        if not any(g.bit_count() & 1 for g in shifts):
            continue
        # Each labelled record is visited once per compatible history.
        mult = Q(fact[d], prod(fact[n] for n in counts) * len(shifts))
        terms = [[[], []], [[], []]]
        for g in shifts:
            parity = g.bit_count() & 1
            active = d - occupied.get(g, 0)
            doubles = occupied.get(g ^ f, 0)
            single = occupied.get(g ^ 1, 0) + occupied.get(g ^ (1 << k), 0)
            terms[0][parity].append((active + doubles, Q(1)))
            terms[1][parity].append((active, Q(3**doubles, 4**(single + doubles))))
        gaps, dominant = [], []
        for h, classes in enumerate(terms):
            # Class with strictly lower order than r dominates. The other
            # contributes to Bayes risk only if its leading order equals r.
            orders = [min(j for j, _ in group) for group in classes]
            assert max(orders) >= r
            masses = [sum((c for j, c in group if j == r), Q(0)) for group in classes]
            if min(orders) < r:
                winner = orders.index(min(orders))
                risks[h] += mult * masses[1 - winner]
                gaps.append(None)
                dominant.append(winner)
            else:
                risks[h] += mult * min(masses)
                gaps.append(masses[0] - masses[1])
        if None in gaps:
            # A third possibility is a dominant class under B while A
            # has only a single class at order r, or neither at that order.
            assert len(set(dominant)) == 1
            assert all(g is None or g * (-1)**dominant[0] >= 0 for g in gaps)
        elif gaps[0] * gaps[1] < 0:
            for h in range(2):
                margins[h] += mult * abs(gaps[h])
    value = 1 / sum(risk / gap for risk, gap in zip(risks, margins))
    return (*risks, *margins, value)


def predicted(k, d):
    r = (d + 1) // 2
    n = comb(d, r)
    if d == 3:
        return 3*k + 3, Q(12*k - 9, 4), 6, Q(15, 8), Q(10, 21*k - 7)
    return (n*(k+1), n*(k-1 + Q(2+2*r, 4**r)), 2*r*n,
            Q(4*r*n, 4**r), Q(4*r, (k-1)*4**r + 2*r + 2*k + 4))


if __name__ == "__main__":
    print("K  d   Bayes A   Bayes B   gap A   gap B   minimax limit")
    for k in (2, 3, 4):
        for d in range(3, 16, 2):
            calculated = coefficients(k, d)
            target = predicted(k, d)
            assert calculated == target, (k, d, calculated, target)
            print(k, d, *calculated, sep="   ")
