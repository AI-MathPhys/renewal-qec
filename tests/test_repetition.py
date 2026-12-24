"""Paper examples, exact rational cross-checks and model domains."""
from fractions import Fraction as F
from itertools import product
from math import log
from pathlib import Path
import csv
import json

import pytest

import renewal_qec as rq
from renewal_qec.cli import main

ROOT = Path(__file__).resolve().parents[1]


@pytest.mark.parametrize("k,p", [(2, .03), (3, .05), (10, .001), (100, 1e-20)])
def test_cutoff_and_growth(k, p):
    vc = rq.recurrence_cutoff(k, p)
    vm = p / (1 - (k - 1)*p)
    assert vm < vc < .5
    crossing = rq.repetition_exponents(k, p, vc)
    assert crossing.endpoint == pytest.approx(crossing.interior, rel=1e-14, abs=0)
    assert rq.repetition_exponents(k, p, vm).log_ratio == 0
    assert rq.repetition_exponents(k, p, .75).log_ratio > 0
    if p > 1e-15:
        for v in (vm/2, vc/2, vc, .75, .999):
            roots = rq.repetition_exponents(k, p, v)
            assert roots.log_ratio == pytest.approx(log(roots.markov/roots.oracle), abs=1e-14)
        assert rq.repetition_exponents(k, p, vm+1e-10).log_ratio > 0
    else:
        assert vc == pytest.approx(4*p, rel=1e-14, abs=0)


def test_three_site_exhaustive():
    # Directly group labelled site words by their two XOR syndromes.
    for k in (2, 3):
        p = F(3, 100)
        for x, y in ((p, F(3, 4)), (F(1, 10), F(9, 10)), (F(1, 2), F(1, 2))):
            table = {}
            for r, v in enumerate((x, y, p/(1-(k-1)*p))):
                weights = {0: 1-(k+1)*p+p*v, 1: p*(1-v), 1 << k: p*(1-v), (1 << k)+1: p*v}
                weights.update({1 << i: p for i in range(1, k)})
                for a, b, c in product(weights, repeat=3):
                    rec = table.setdefault((a ^ b, b ^ c), [[F(), F()] for _ in range(3)])
                    rec[r][a.bit_count() % 2] += weights[a]*weights[b]*weights[c]
            ra, rb = (sum(min(m[i]) for m in table.values()) for i in (0, 1))
            rm = sum(b[int(q[0] >= q[1])] for _, b, q in table.values())
            gaps = [(abs(a-u)/ra, abs(b-w)/rb) for (a, u), (b, w), _ in table.values()
                    if (a-u)*(b-w) < 0]
            dual = max((sum(min(t*i, (1-t)*j) for i, j in gaps)
                        for t in {j/(i+j) for i, j in gaps}), default=F())
            assert rq.repetition_risks(k, 3, p, v_a=x, v_b=y) == (ra, rb, rm, dual)


def test_exact_pairs_in_figure():
    with (ROOT / "results/theorem3/pairs.csv").open(encoding="utf-8") as f:
        for row in csv.DictReader(f):
            if row["fraction"]:
                r = rq.repetition_risks(2, int(row["d"]), .03, v_b=F(row["w"]))
                assert r.minimax_relative == F(row["fraction"])
                assert float(r.markov_on_b/r.oracle_b) == pytest.approx(float(row["markov_ratio"]))


def test_examples(capsys):
    assert main(["repetition"]) == 0
    data = json.loads(capsys.readouterr().out)
    assert data["cutoff"] == pytest.approx(.11034792156322704)
    assert data["finite_risks"]["minimax_relative"] == pytest.approx(.02222362067)
    assert data["roots_and_log_ratio_on_b"]["log_ratio"] == pytest.approx(.004005361873)
    assert round(100*float(rq.burst_risks(3, .001, .45).minimax_relative), 3) == 4.141
    assert round(100*float(rq.burst_risks(3, None, .45).minimax_relative), 3) == 4.149


@pytest.mark.parametrize("function,args", [
    (rq.recurrence_cutoff, (1, .03)), (rq.recurrence_cutoff, (2, .06)),
    (rq.repetition_risks, (2, 4, .03)), (rq.repetition_risks, (2, 3, .25)),
    (rq.repetition_exponents, (2, .03, 1)), (rq.burst_risks, (3, .1, .09)),
    (rq.burst_risks, (3, None, .5)),
])
def test_out_of_domain(function, args):
    with pytest.raises(ValueError):
        function(*args)
