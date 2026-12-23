"""Shared output and two-law minimax utilities. Relative excess is a fraction."""
from pathlib import Path
import csv
import numpy as np

OUT = Path(__file__).resolve().parents[2] / "results" / "theorem3"


def save(name, rows):
    OUT.mkdir(parents=True, exist_ok=True)
    with (OUT / (name + ".csv")).open("w", newline="", encoding="utf8") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def dual(a, b):
    """Maximize sum min(t*a, (1-t)*b) on positive conflict margins."""
    ok = (a > 0) & (b > 0)
    a, b = a[ok], b[ok]
    if not len(a):
        return 0., .5
    # Sort by the log ratio even when a/(a+b) would round to 1.
    ix = np.argsort(np.log(b) - np.log(a))
    a, b = a[ix], b[ix]
    left = np.cumsum(b)
    right = np.cumsum(a[::-1])[::-1]
    j = np.argmax(left >= np.r_[right[1:], 0.])
    t = b[j] / (a[j] + b[j])
    return (a[j] * left[j] + b[j] * (right[j] - a[j])) / (a[j] + b[j]), t


def site(v, p=.03):
    """Cumulative three-bit data error, low bit first."""
    ans = np.zeros(8)
    ans[[0, 7, 6, 4, 3]] = [1-3*p+p*v, p*(1-v), p, p*(1-v), p*v]
    return ans
