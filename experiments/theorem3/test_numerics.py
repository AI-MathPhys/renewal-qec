"""Fast checks of the algorithms and the committed results. No archive access."""
from fractions import Fraction as F
from itertools import product
import unittest

import numpy as np
import pandas as pd
from scipy.stats import binom

from common import dual, site, OUT
from interval import finite
import budgets
import ibm
import readout
import surface


def data(name):
    # pandas 3.1 uses round-trip precision by default.
    options = {"float_precision": "round_trip"} if tuple(map(int, pd.__version__.split(".")[:2])) < (3, 1) else {}
    return pd.read_csv(OUT / (name + ".csv"), **options)


class Checks(unittest.TestCase):
    def test_envelope(self):
        rng = np.random.default_rng(846)
        for n in [1,5,100]:
            a,b = rng.exponential(size=(2,n))
            expected = max(np.minimum(t*a,(1-t)*b).sum() for t in b/(a+b))
            val,t = dual(a,b)
            self.assertAlmostEqual(val,expected)
            self.assertAlmostEqual(val,np.minimum(t*a,(1-t)*b).sum())

    def test_noiseless(self):
        for d in [3,5]:
            tables = [finite.direct(d,v) for v in (30,500)]
            risks = [sum(min(x) for x in z.values()) for z in tables]
            got = readout.line(d,0.,0.)
            np.testing.assert_allclose([got["oracle_v"],got["oracle_w"]],
                                       np.array(risks,dtype=float)/float(100000**d))
            self.assertAlmostEqual(got["relative"],float(finite.risk(d,[30,500],[(0,1)],0)[1][0]))

    def test_ibm_transfer(self):
        # Two sites. Explicitly draw four background flips and a renewal word
        # on each, then enumerate all three noisy check bits.
        x = np.array([.04,.01,.03,.06])
        q = np.array([.01,.02,.05])
        prior = np.zeros(16)
        for bits in product([0,1],repeat=4):
            p = np.prod(np.where(bits,x,1-x))
            bg = np.bitwise_xor.accumulate(bits)
            for i,u in enumerate(site(.75)):
                code = sum(int(bg[j]^((i>>min(j,2))&1))<<j for j in range(4))
                prior[code] += p*u
        ref = np.zeros((16,2))
        for a,b,h in product(range(16),range(16),range(8)):
            noise = np.prod(np.where((h>>np.arange(3))&1,q,1-q))
            ref[a^b^h,a>>3] += prior[a]*prior[b]*noise
        y = ((np.arange(16)[:,None,None]>>np.arange(4)[None,:,None])&1).astype(np.uint8)
        np.testing.assert_allclose(ibm.likelihood(y,x,q,.75),ref,atol=1e-15,rtol=1e-12)

    def test_balanced_pairs(self):
        rows = data("ibm_targets").query("chains>=4 and k<=3")
        fields = ["shots","target_only","markov","known","law_B"]
        self.assertTrue((rows.groupby(["device","d","job","target"])[fields].nunique()==1).all().all())
        self.assertTrue((rows.target_only-rows.spatial==rows.saved-rows.harmed).all())
        self.assertTrue((rows.query("k==0").saved+rows.query("k==0").harmed==0).all())
        totals = rows.groupby(["k","arm"]).sum(numeric_only=True)
        for r in data("ibm_paired").itertuples():
            s,t = (totals.loc[r.k,arm] for arm in ["shared","independent"])
            self.assertEqual(s.shots,r.target_shots)
            diff = dict(shared_gain=s.target_only-s.spatial, independent_gain=t.target_only-t.spatial,
                        gain_difference=t.spatial-s.spatial,
                        law_accuracy_difference=s.law_correct-t.law_correct)
            self.assertAlmostEqual(r.estimate,diff[r.metric]/s.shots)

    def test_calibration(self):
        ref = pd.read_csv(OUT.parents[1]/"experiments/transition/calibration.csv")
        for row in ref.query("distance>=7").itertuples():
            d = row.distance
            m,r = budgets.deployment(d,.03,.1,12)
            val = budgets.calibrated(d,.03,.1,m,.0002,40.)
            self.assertAlmostEqual(val[0],row.no_extra)
            np.testing.assert_allclose(val[1:],[row.one_extra,row.two_extra],atol=5e-6,rtol=0)
            risks = finite.risk(d,[30,100],[(0,1)],0)[0]
            np.testing.assert_allclose(np.exp(r),np.array(risks,dtype=float)/float(100000**d))

    def test_lift_constants(self):
        # Rational checks of the uniform calibration transfer in README.md.
        a,b,c,p = map(F,[".913",".0291",".003",".03"])
        lo,h,k = map(F,[".9109",".027",".0009"])
        self.assertLess(4*lo*(1-lo),F(".57")**2)
        self.assertLess(a*(a/lo)**3+2*b*(b/h)**3+c*(c/k)**3+p,F("1.14"))
        self.assertLess(4*a*p,F(".345")**2)
        gap = F(".345")**2/(4*b)-a-c
        self.assertGreater(gap,0)
        self.assertGreater(gap**2,4*a*c)
        self.assertGreater(h/a,F(".17")**2)
        self.assertGreater(4*lo*h,F(".313")**2)
        self.assertLess(F(".57")**4*F("1.14")*F(".345")**3,(F(".85")*F(".313"))**4)
        self.assertLess(2**4*4**3,(34*F(".17"))**4)
        self.assertLess(34*256*F(".85")**255,F(1,10**14))

    def test_sensitivity(self):
        s = data("budgets")
        self.assertTrue(((s.no_extra>=s.one_extra)&(s.one_extra>=s.two_extra)).all())
        for col in ["no_extra","one_extra","two_extra"]:
            self.assertLess(s.groupby(["d","family"])[col].apply(np.ptp).max(),1e-5)
        checks = data("budget_check")
        self.assertEqual(len(checks),10)
        self.assertLess(checks[["delta_one","delta_two"]].abs().max().max(),1e-5)

    def test_lists_and_intervals(self):
        pairs = data("pairs")
        self.assertEqual(len(pairs),27)
        np.testing.assert_allclose(pairs.numerical,pairs.exact_relative,atol=1e-14,rtol=1e-9)
        z = data("interval")
        self.assertLess(z.gap.abs().max(),2e-6)
        for d,g in data("lists").groupby("d"):
            self.assertTrue(np.all(np.diff(g.relative)>-1e-8))
            self.assertLessEqual(g.relative.max(),z[(z.d==d)&(z.lo==.03)].scanned_upper.min()+1e-7)

    def test_surface_marginal(self):
        # Project away all intermediate observations.
        for v in [.03,.75]:
            t = surface.square(3,3,v,.008)
            i = np.arange(len(t))
            terminal = sum(((i>>(3*j+2))&1)<<j for j in range(4))
            marginal = np.zeros((16,2))
            np.add.at(marginal,terminal,t)
            np.testing.assert_allclose(marginal,surface.square(3,3,v,0.,rounds=1),atol=1e-15)

    def test_strip(self):
        for w in [1,5,11]:
            t = surface.strip(11,w,.75)
            n,m = t["center_checks"],t["flank_checks"]
            def prob(s):
                a = binom.pmf(np.arange(n+1),n,t["center_"+s])
                b = binom.pmf(np.arange(m+1),m,t["flank_"+s])
                return np.outer(a,b)
            self.assertAlmostEqual(t["law_error"],.5*np.minimum(prob("v"),prob("w")).sum())


if __name__ == "__main__":
    unittest.main()
