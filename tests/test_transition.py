"""Deterministic checks for the calibration transition in Supplements B–D."""
from pathlib import Path
import subprocess
import sys

SOURCE = Path(__file__).resolve().parents[1] / "experiments" / "transition"


def verify(filename):
    result = subprocess.run(
        [sys.executable, "-B", str(SOURCE / filename)], cwd=SOURCE,
        check=True, capture_output=True, text=True,
    )
    return result.stdout


def test_recurrence_transition():
    result = verify("certify.py")
    assert "Endpoint/interior crossover" in result
    assert "One full calibration block" in result
    assert "Uniform ratio upper bound" in result


def test_localized_transfer():
    result = verify("check.py")
    assert "connector parities through width 13 passed" in result
    assert "growth lower" in result
    assert result.count("decay upper") == 2
