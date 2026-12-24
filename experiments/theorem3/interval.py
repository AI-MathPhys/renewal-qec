"""Orbit-compressed minimax programs and continuous-parameter separation."""
import sys
from pathlib import Path
from renewal_qec.repetition import recurrence_cutoff
import numpy as np
from scipy.special import gammaln
from scipy.optimize import linprog, minimize_scalar

from common import dual, save
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "transition"))
import finite

VC = recurrence_cutoff(2, .03)


class Orbits:
    def __init__(self, d):
        assert d % 2
        self.d = d
        self.e, self.i, self.j = np.array([(e,i,j) for e in range(d//2+1,d+1)
            for i in range(e//2+1) for j in range((d-e)//2+1)]).T
        self.o = d-self.e
        self.lf = gammaln(np.arange(d+1)+1)
        e,i,j,o,f = self.e,self.i,self.j,self.o,self.lf
        self.lm = f[d]-f[i]-f[e-i]-f[j]-f[o-j]+np.log(2.)*(1.-(2*i==e)-(2*j==o))
        self.zero = (e==d)&(i==0)

    def margins(self, v):
        e,i,j,o,f,d = self.e,self.i,self.j,self.o,self.lf,self.d
        a,b,c,p = np.log([.91+.03*v,.03*(1-v),.03*v,.03])
        l = np.logaddexp(i*a+(e-i)*c,(e-i)*a+i*c)+o*b
        r = np.logaddexp(j*a+(o-j)*c,(o-j)*a+j*c)+e*b
        r[self.zero] = np.logaddexp(r[self.zero],d*p)
        k = np.arange(1,d//2+1)
        inside = np.exp(f[d]-f[k]-f[d-k]+np.logaddexp(k*a+(d-k)*p,k*p+(d-k)*c)).sum()
        bayes = inside+np.exp(self.lm+np.minimum(l,r)).sum()
        return np.exp(self.lm+np.maximum(l,r))*(-np.expm1(-abs(l-r)))*np.sign(l-r)/bayes


def worst(grid, values, func):
    # Include endpoints and polish all local maxima on the independent scan.
    ids = np.where((values[1:-1] >= values[2:]) & (values[1:-1] > values[:-2]))[0]+1
    best = (values.max(), grid[values.argmax()])
    for i in ids:
        res = minimize_scalar(lambda x:-func(x), bounds=(grid[i-1],grid[i+1]),
                              method="bounded", options={"xatol":1e-11})
        best = max(best, (-res.fun, res.x))
    return best


def solve(d, lo, hi, points=801):
    model = Orbits(d)
    scan = np.linspace(lo,hi,points)
    # Only a small fraction of orbits ever disagree. Keep every orbit that
    # changes sign, including those below the optimization scaling threshold.
    base = model.margins(lo) > 0
    live = np.zeros_like(base)
    for v in scan:
        live |= (model.margins(v)>0) != base
    def row(v):
        m = model.margins(v)
        return m[live], abs(m[(~live)&((m>0)!=base)]).sum()
    mat = np.array([model.margins(v)[live] for v in scan])
    design = (model.margins(VC)[live]>0).astype(float)
    candidates = list(np.linspace(lo,hi,21))
    # Variable x is probability of choosing the left class. Optimize deviations
    # from an anchor decision to avoid subtracting two large class masses.
    anchor = base[live].astype(float)
    orient = 1-2*anchor
    mat *= orient
    def loss(x):
        val = np.maximum(mat,0).sum(axis=1)-mat@x
        def obj(v):
            m, extra = row(v)
            m = m*orient
            return np.maximum(m,0).sum()-m@x+extra
        return worst(scan, val, obj)
    fixed, fixed_v = loss((design-anchor)*orient)
    for iteration in range(80):
        m = np.array([row(v)[0] for v in candidates])*orient
        # Non-varying orbits are free in the restricted problem.
        active = (m.max(0)>0)&(m.min(0)<0)
        scale = np.max(abs(m),axis=0)
        active &= scale > 1e-13
        a = m[:,active]/scale[active]
        lp = linprog(np.r_[np.zeros(a.shape[1]),1.],
                     A_ub=np.column_stack((-a,-np.ones(len(m)))),
                     b_ub=-np.maximum(m[:,active],0).sum(axis=1),
                     bounds=[(0.,z) for z in scale[active]]+[(0.,None)],method="highs",
                     options={"dual_feasibility_tolerance":1e-9,"primal_feasibility_tolerance":1e-9})
        if not lp.success:
            raise RuntimeError(lp.message)
        weights = np.maximum(0,-lp.ineqlin.marginals)
        weights /= weights.sum()
        # Evaluate the finite prior dual directly to avoid trusting LP tolerances.
        lower = np.minimum(weights@np.maximum(m,0), weights@np.maximum(-m,0)).sum()
        x = (m.max(0)>0).astype(float)
        x[active] = np.clip(lp.x[:-1]/scale[active],0,1)
        upper, arg = loss(x)
        if upper-lower < 2e-6:
            break
        candidates.append(arg)
    else:
        raise RuntimeError((d,lo,lower,upper))
    assert upper+1e-7 >= lower
    return dict(d=d, lo=lo, hi=hi, scan=points, iterations=iteration+1, lower=lower,
                scanned_upper=upper, gap=upper-lower, worst_v=arg, critical=fixed,
                critical_worst_v=fixed_v)


def run():
    pairs, results, grids = [], [], []
    for d in [5,7,9,11,13,15,31,63,127]:
        laws = [30,100,360,750]
        _, exact, _ = finite.risk(d,laws,[(0,j) for j in range(1,4)],0)
        orb = Orbits(d)
        ma = orb.margins(.03)
        markov = orb.margins(.03/.97)
        for w, ref in zip(laws[1:],exact):
            mb = orb.margins(w/1000)
            mask = ma*mb < 0
            approx,_ = dual(abs(ma[mask]),abs(mb[mask]))
            np.testing.assert_allclose(approx,float(ref),rtol=1e-9,atol=1e-14)
            pairs.append(dict(d=d, v=.03, w=w/1000, exact_relative=float(ref),
                              numerical=approx, markov_ratio=1+abs(mb[mb*markov<0]).sum(),
                              fraction=str(ref) if d<=15 else ""))
        if d >= 15:
            for lo in [.03, VC]:
                for points in [801,1601]:
                    entry = solve(d,lo,.75,points)
                    print(entry,flush=True)
                    results.append(entry)
            for n in (2,3,5,9,17,33,65):
                vals = np.linspace(.03,.75,n)
                margins = np.array([orb.margins(x) for x in vals])
                flip = (margins.min(0)<0)&(margins.max(0)>0)
                m = margins[:,flip]
                scale = np.max(abs(m),axis=0)
                m = m[:,scale>1e-13]
                scale = np.max(abs(m),axis=0) if m.shape[1] else np.array([])
                lp = linprog(np.r_[np.zeros(len(scale)),1.],
                             A_ub=np.column_stack((-m/scale,-np.ones(n))),
                             b_ub=-np.maximum(m,0).sum(axis=1),
                             bounds=[(0.,z) for z in scale]+[(0.,None)],method="highs",
                             options={"dual_feasibility_tolerance":1e-9,
                                      "primal_feasibility_tolerance":1e-9})
                if not lp.success:
                    raise RuntimeError(lp.message)
                val = float(pairs[-1]["exact_relative"]) if n==2 else lp.fun
                grids.append(dict(d=d,n=n,lo=.03,hi=.75,relative=val))
            save("lists",grids)
        save("pairs",pairs)
        if results:
            save("interval",results)


if __name__ == "__main__":
    run()
