"""Independent path sums and LP checks for the two-state recurrence control."""
import csv
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import subprocess
import sys

import numpy as np
import unittest
from scipy.optimize import linprog

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "experiments"))
try:
    import burst_control as bc
finally:
    sys.path.pop(0)


def class_masses(T, p, a, s):
    """Sum over hidden state paths, then use the two checks against site 1."""
    e = a / s
    u = p * (1-s) / (e-p)
    paths = np.array(list(product([0, 1], repeat=T)))
    trans = np.array([[1-u, u], [1-s, s]])
    ph = np.array([1-p/e, p/e])[paths[:, 0]] * trans[paths[:, :-1], paths[:, 1:]].prod(axis=1)
    prob = np.where(paths[None, :, :], paths[:, None, :]*e, 1-paths[:, None, :]*e)
    pw = ph @ prob.prod(axis=2)
    assert abs(pw.sum()-1) < 1e-13
    ids = np.arange(1 << T)
    m = pw[ids[:, None] ^ ids[None, :]]
    two = np.array([((m*(pw*((paths.sum(axis=1) % 2) == c))) @ m.T).ravel()
                    for c in (0, 1)])
    return np.min(two, axis=0).sum(), two[0]-two[1]


def solve_lp(T, p, a):
    ra, ma = class_masses(T, p, a, .5)
    rb, mb = class_masses(T, p, a, .9)
    q = ma*mb < 0
    # Scale tiny normalized margins above the solver's small-coefficient cutoff.
    x, y = 1e6*abs(ma[q]/ra), 1e6*abs(mb[q]/rb)
    opt = linprog(np.r_[np.zeros(len(x)), 1],
                  A_ub=np.stack([np.r_[x, -1], np.r_[-y, -1]]), b_ub=[0, -sum(y)],
                  bounds=[(0, 1)]*len(x) + [(0, None)], method="highs",
                  options={"primal_feasibility_tolerance": 1e-10,
                           "dual_feasibility_tolerance": 1e-10})
    assert opt.success
    return np.array([ra/p**2, rb/p**2, opt.fun/1e6])


def check_minimax(T, a):
    for p in ("0.01", "0.001", "0.0001"):
        ra, rb, d = bc.evaluate(T, F(p), F(a))
        via_lp = solve_lp(T, float(p), float(a))
        exact = [float(ra/F(p)**2), float(rb/F(p)**2), float(d)]
        np.testing.assert_allclose(via_lp, exact, rtol=0, atol=1e-9)
    p = F(1, 10**9)
    ra, rb, d = bc.evaluate(T, p, F(a))
    ra0, rb0, d0 = bc.evaluate(T, None, F(a))
    assert max(abs(ra/p**2-ra0), abs(rb/p**2-rb0), abs(d-d0)) < 1e-5


def check_output_and_witness():
    cmd = [sys.executable, str(ROOT / "experiments" / "burst_control.py")]
    assert subprocess.check_output(cmd, text=True) == (ROOT / "results" / "burst_results.csv").read_text()
    lines = subprocess.check_output([*cmd, "--witness"], text=True).splitlines()
    a, b = list(csv.DictReader(lines))
    assert a["check12"] == b["check12"] == "010"
    assert a["check23"] == b["check23"] == "101"
    assert round(float(a["prob_even_parity_on_site_1"]), 3) == .842
    assert round(float(b["prob_even_parity_on_site_1"]), 3) == .375


def check_comparison(T, a):
    p = F(1,1000)
    probs = bc.markov_words(T, p, a)
    for k in range(T-1):
        pair = [sum(w for i,w in enumerate(probs) if (i >> k) & 3 == j)
                for j in range(4)]
        assert pair == [1-2*p+p*a, p*(1-a), p*(1-a), p*a]
    ra, rb, ma, mb, minimax, worst = bc.comparison(T, p, a)
    assert (ra, rb, minimax) == bc.evaluate(T, p, a)

    # Independent hidden-path summation. Setting s=a gives unit emission,
    # so the hidden state is itself the observed first-order fault chain.
    _, mm = class_masses(T, float(p), float(a), float(a))
    for s, oracle, matched in [(.5,ra,ma), (.9,rb,mb)]:
        risk, margin = class_masses(T, float(p), float(a), s)
        excess = abs(margin)[mm*margin < 0].sum() + abs(margin)[mm == 0].sum()/2
        np.testing.assert_allclose([float(oracle), float(matched)], [risk, risk+excess],
                                   rtol=1e-11, atol=0)
    assert worst == max(ma/ra-1, mb/rb-1) >= minimax


class TestBurstControl(unittest.TestCase):
    def test_minimax_and_limits(self):
        for T in (3, 6):
            for a in ("0.045", "0.09", "0.18", "0.27", "0.36", "0.45"):
                with self.subTest(T=T, a=a):
                    check_minimax(T, a)

    def test_archived_output_and_witness(self):
        check_output_and_witness()

    def test_markov_comparison(self):
        for T in (3, 6):
            for a in bc.GRID:
                with self.subTest(T=T, a=a):
                    check_comparison(T, a)
        cmd = [sys.executable, str(ROOT / 'experiments' / 'burst_control.py'), '--comparison']
        output = subprocess.check_output(cmd, text=True)
        self.assertEqual(output, (ROOT / 'results' / 'burst_comparison.csv').read_text())
        rows = list(csv.DictReader(output.splitlines()))
        self.assertEqual(len(rows), 12)
        for row, expected in zip((rows[5], rows[11]), ((4.14,8.46), (1.84,27.52))):
            self.assertEqual(float(row['a']), .45)
            self.assertEqual(round(float(row['minimax_relative_excess_percent']), 2), expected[0])
            self.assertEqual(round(float(row['markov1_worst_relative_excess_percent']), 2), expected[1])


if __name__ == "__main__":
    unittest.main()
