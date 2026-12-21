"""Live audits for the growing-distance extension."""
import csv
from fractions import Fraction as F
from io import StringIO
import json
from pathlib import Path
import runpy
import subprocess
import sys

import numpy as np
import pytest

from renewal_qec.circuit_exact import (
    exact_circuit_coset_weights, exact_circuit_coset_weights_direct_conv,
    extract_stim_circuit_spec,
)
from renewal_qec.distance_readout import compare, integer_weights, readout_bounds, transfer

ROOT = Path(__file__).resolve().parents[1]


def test_all_distance_verifiers():
    runpy.run_path(str(ROOT / "experiments/check_leading_terms.py"), run_name="__main__")
    output = subprocess.check_output([sys.executable, "experiments/check_truncation.py"],
                                     cwd=ROOT, text=True)
    assert output.splitlines() == (ROOT / "results/truncation_risks.csv").read_text().splitlines()
    rows = list(csv.DictReader(StringIO(output)))
    assert float(rows[6]["minimax_relative"]) == pytest.approx(.02222362)
    assert float(rows[6]["markov_over_oracle_B"]) == pytest.approx(2.85911808)


def test_readout_certificates():
    audit = readout_bounds()
    assert audit["cross_upper"] < .33401 < .33518 < audit["denominator"]
    assert audit["moment_max"] < 1 and audit["log10_q_odds_limit"] > -23000
    assert audit["tilt_base"] > .33527 > .33452 > audit["oracle_base"]
    for k in (2, 3, 4):
        h, matrix = transfer(k, .03, 0, .75, .75)
        np.testing.assert_allclose(matrix, np.diag(h))
        assert h.max() == pytest.approx(2*np.sqrt(.03*(1-(k+.25)*.03)))


@pytest.mark.circuit
@pytest.mark.parametrize("base", [F(0), F(1, 500)])
def test_integer_transforms_against_independent_convolution(base):
    spec = extract_stim_circuit_spec("repetition_code:memory", 3, 2)
    for v in [F(3, 100), F(3, 4), F(3, 97)]:
        nums, den = integer_weights(spec, F(3, 100), v, base)
        assert all(isinstance(x, int) for x in nums.flat)
        params = dict(spec=spec, p=.03, v=float(v), p_base=float(base))
        for other in (exact_circuit_coset_weights_direct_conv, exact_circuit_coset_weights):
            np.testing.assert_allclose((nums/den).astype(float), other(**params),
                                       atol=2e-15, rtol=1e-12)


@pytest.mark.circuit
def test_ideal_repetition_and_all_archived_policies():
    check = runpy.run_path(str(ROOT / "experiments/check_truncation.py"))
    archive = json.loads((ROOT / "results/distance_readout.json").read_text())
    rows = archive["results"]
    assert len(rows) == 16
    for row in rows:
        for key in ("A", "B"):
            law = row[key]
            for policy in ("markov", "select", "mixture"):
                assert law[policy] >= law["oracle"] > 0
                assert law[policy+"_excess"] == pytest.approx(law[policy]/law["oracle"]-1)
        def total(policy):
            return row["A"][policy]+row["B"][policy]
        assert total("mixture") <= min(total("select"), total("markov")) + 1e-16
        if row["noise"] == "ideal" and row["task"].startswith("repetition"):
            ra, rb, q, _ = check["exact"](2, row["d"], F(3, 100))
            assert (float(ra), float(rb), float(q)) == (
                row["A"]["oracle"], row["B"]["oracle"], row["B"]["markov"])
        if row["d"] == 3 and row["task"].startswith("repetition"):
            scale = int(row["noise"] == "circuit")
            spec = extract_stim_circuit_spec(row["task"], 3, 2, gate_scale=scale,
                                            reset_scale=scale, term_data_scale=scale)
            result = compare(spec, F(3, 100), F(str(row["rate"])))
            assert result == {h: row[h] for h in "AB"}
