"""Exploratory control for temporal calibration in a three-qubit repetition code.

Run with Python 3.10+ (after installing renewal-qec):
    python burst_control.py
    python burst_control.py --exact > burst_results.csv
    python burst_control.py --witness

The two gap processes have no dead time. Each site independently alternates
between a quiet and an active state, emitting faults only when active. The
stationary fault rate p and immediate conditional return a are identical
in the two laws. Compare the best common randomized decoder with the two
law-aware oracles, all observing one complete T-round ideal syndrome. The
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


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--exact', action='store_true', help='write exact rational values')
    ap.add_argument('--witness', action='store_true',
                    help='show the posterior example for a single three-round record')
    args = ap.parse_args()
    fmt = str if args.exact else lambda x: f'{float(x):.10g}'
    writer = csv.writer(sys.stdout, lineterminator='\n')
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
        for a in (F(9,200), F(9,100), F(9,50), F(27,100), F(9,25), F(9,20)):
            for p in (F(1,100), F(1,1000), F(1,10000), None):
                ra, rb, d = evaluate(T, p, a)
                scale = 1 if p is None else p**2
                writer.writerow([T, fmt(a), 'limit' if p is None else fmt(p),
                                 fmt(ra/scale), fmt(rb/scale), fmt(100*d)])


if __name__ == '__main__':
    main()
