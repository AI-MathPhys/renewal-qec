"""Exploratory control for temporal calibration in a three-qubit repetition code.

Run with Python 3.10+ (after installing renewal-qec):
    python burst_control.py
    python burst_control.py --exact > burst_results.csv
    python burst_control.py --comparison > burst_comparison.csv
    python burst_control.py --witness

The two gap processes have no dead time. Each site independently alternates
between a quiet and an active state, emitting faults only when active. The
stationary fault rate p and immediate conditional return a are identical
in the two laws. Compare the best common randomized decoder and the
matched first-order Markov decoder with the two law-aware oracles,
all observing one complete T-round ideal syndrome. The
calibration input is the exact two-round marginal only. There are no extra
trajectories, circuit errors or fitted device parameters in this calculation.
The parameter grid is illustrative and was chosen after exploratory checks.
All risks and minimax values are rational until displayed. The p -> 0 calculation
uses analytic leading word weights, not extrapolation. No external files.
"""
from fractions import Fraction as F
import argparse
import csv
import sys

from renewal_qec.bursts import burst_risks as evaluate, masses, words


GRID = (F(9,200), F(9,100), F(9,50), F(27,100), F(9,25), F(9,20))


def markov_words(T, p, a):
    """Stationary Markov-1 approximation matching every adjacent two-bit law."""
    assert T >= 2 and 0 < p < a < 1
    transition = (p*(1-a)/(1-p), a)  # P(1 | 0) by stationarity, P(1 | 1) by design
    probs = [1-p, p]
    for _ in range(1, T):
        nxt = []
        for z, w in enumerate(probs):
            q = transition[z & 1]
            nxt.extend((w*(1-q), w*q))
        probs = nxt
    return probs


def cross_risk(true, assumed):
    """Risk under the true finite-rate law using the assumed class MAP rule."""
    joint, scale = true
    twice_risk = 0
    for ((x, y), fixed), ((u, v), other) in zip(joint, assumed[0], strict=True):
        assert fixed is None and other is None
        # Break ties uniformly and accumulate both halves as integers.
        twice_risk += 2*y if u > v else 2*x if v > u else x+y
    return F(twice_risk, 2*scale)


def comparison(T, p, a):
    """Compare the two common rules, normalizing by each law's own oracle."""
    ra, rb, best = evaluate(T, p, a)
    laws = (masses(T, words(T, p, a, s), limit=False) for s in (F(1,2), F(9,10)))
    assumed = masses(T, markov_words(T, p, a), limit=False)
    ma, mb = (cross_risk(law, assumed) for law in laws)
    worst = max(ma/ra-1, mb/rb-1)
    assert ma >= ra and mb >= rb and worst >= best
    return ra, rb, ma, mb, best, worst


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--exact', action='store_true', help='write exact rational values')
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument('--witness', action='store_true',
                      help='show the posterior example for a single three-round record')
    mode.add_argument('--comparison', action='store_true',
                      help='compare the minimax and Markov-1 penalties in Fig. 2b')
    args = ap.parse_args()
    fmt = str if args.exact else lambda x: f'{float(x):.10g}'
    writer = csv.writer(sys.stdout, lineterminator='\n')
    if args.comparison:
        writer.writerow(['T', 'a', 'p', 'oracle_A', 'oracle_B', 'markov1_A', 'markov1_B',
                         'minimax_relative_excess_percent', 'markov1_worst_relative_excess_percent'])
        p = F(1,1000)
        for T in (3, 6):
            for a in GRID:
                ra, rb, ma, mb, best, worst = comparison(T, p, a)
                writer.writerow([T, *map(fmt, (a, p, ra, rb, ma, mb, 100*best, 100*worst))])
        return
    if args.witness:
        writer.writerow(['law','check12','check23','prob_even_parity_on_site_1',
                         'record_probability'])
        for label, s in [('A', F(1, 2)), ('B', F(9, 10))]:
            data, den = masses(3, words(3, F(1, 1000), F(9, 20), s), False)
            c, _ = data[0b010 * 8 + 0b101]
            writer.writerow([label,'010','101',fmt(F(c[0], sum(c))),fmt(F(sum(c),den))])
        return
    writer.writerow(['T', 'a', 'p', 'oracle_A_over_p2', 'oracle_B_over_p2',
                     'minimax_relative_excess_percent'])
    for T in (3, 6):
        for a in GRID:
            for p in (F(1,100), F(1,1000), F(1,10000), None):
                ra, rb, d = evaluate(T, p, a)
                scale = 1 if p is None else p**2
                writer.writerow([T, fmt(a), 'limit' if p is None else fmt(p),
                                 fmt(ra/scale), fmt(rb/scale), fmt(100*d)])


if __name__ == '__main__':
    main()
