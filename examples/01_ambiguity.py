"""The same all-zero syndrome calls for different logical decisions."""
from fractions import Fraction
import renewal_qec as rq

a, b = (rq.witness_all_zero_posteriors(law) for law in (rq.LAW_A, rq.LAW_B))
assert a["p_X123"] == Fraction(29, 45)
assert b["p_I"] == Fraction(1024, 1755)
for name, posterior in (("A", a), ("B", b)):
    print(name, posterior, "choose", max(posterior, key=posterior.get))
