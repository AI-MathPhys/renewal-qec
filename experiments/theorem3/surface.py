"""Spatial extent at positive background. Finite logical and law-selection experiments."""
import numpy as np
from scipy.stats import binom
from common import save, site, dual

PB = .005
R = .008


def checks(d):
    return [[(y,x) for y in [i,i+1] for x in [j,j+1] if 0<=x<d]
            for i in range(d-1) for j in range(-1,d) if (i+j)%2==0]


def square(d, width, v, q, r=R, pb=PB, rounds=3):
    """Push independent word laws through a binary check map by XOR convolution."""
    groups = checks(d)
    size = 1 << (rounds*len(groups)+1)
    assert size <= 2**14
    index = np.arange(size)
    table = np.zeros(size)
    table[0] = 1.
    for y in range(d):
        for x in range(d):
            p = .03 if x==d//2 else pb
            w = v if abs(x-d//2)<=width//2 else .03
            a = site(w,p)
            a = (1-r)*a+r*a[np.arange(8)^4]
            new = np.zeros(size)
            for z in np.flatnonzero(a):
                word = int(z) >> (3-rounds)
                mask = sum(word<<(1+rounds*j) for j,g in enumerate(groups) if (y,x) in g)
                if y==0:
                    mask |= int(z)>>2
                new += a[z]*table[index^mask]
            table = new
    for j in range(len(groups)):
        for h in range(rounds-1):
            table = (1-q)*table+q*table[index^(1 << (1+rounds*j+h))]
    np.testing.assert_allclose(table.sum(),1,rtol=0,atol=1e-12)
    return table.reshape(-1,2)


def logical(d,width,w,q,rounds):
    a,b = [square(d,width,v,q,rounds=rounds) for v in [.03,w]]
    ra,rb = a.min(1).sum(),b.min(1).sum()
    x,y = (a[:,0]-a[:,1])/ra,(b[:,0]-b[:,1])/rb
    flip = x*y<0
    risk, prior = dual(abs(x[flip]),abs(y[flip]))
    return dict(d=d,width=width,v=.03,w=w,pb=PB,q=q,r=R,rounds=rounds,oracle_v=ra,
                oracle_w=rb,excess=risk,prior_v=prior,
                law_error=.5*np.minimum(a.sum(1),b.sum(1)).sum())


def strip(d, width, w, pb=PB, r=R):
    # Use only even interfaces. Their full checks are disjoint, including
    # the unique check containing the center. Its other column may be known.
    mid = d//2
    n = (d-1)//2
    pairs = [(x,x+1) for x in range(0,d-1,2)]
    bulk = [g for g in pairs if mid not in g and max(abs(x-mid) for x in g)<=width//2]
    m = len(bulk)*n
    def parity(p,v):
        return (1-2*r)*(1-2*p*(3-2*v))
    def theta(v):
        center = (1-(parity(.03,v)*parity(pb,v if width>1 else .03))**2)/2
        flank = (1-parity(pb,v)**4)/2
        return center, flank
    (a,b),(c,e) = theta(.03),theta(w)
    def tails(i,p1,p2):
        # Sum over center counts, analytically marginalizing the flank
        # count on each side of the log likelihood threshold.
        u = binom.pmf(i,n,p1)
        ll = i*np.log(a/c)+(n-i)*np.log((1-a)/(1-c))
        k = np.floor((-ll-m*np.log((1-b)/(1-e)))/np.log(b*(1-e)/(e*(1-b))))
        tail = binom.cdf(k,m,p2) if p1==a else binom.sf(k,m,p2)
        return u@tail
    i = np.arange(n+1)
    ea,eb = tails(i,a,b),tails(i,c,e)
    return dict(d=d,width=width,v=.03,w=w,pb=pb,r=r,center_checks=n,flank_checks=m,
                center_v=a,center_w=c,flank_v=b,flank_w=e,error_v=ea,error_w=eb,
                law_error=(ea+eb)/2)


def run():
    rows = []
    for w in [.30,.50,.75]:
        for width in [1,3]:
            for q in [.001,.002,.008]:
                rows.append(logical(3,width,w,q,3))
        for d in [3,5]:
            for width in range(1,d+1,2):
                rows.append(logical(d,width,w,0.,1))
    save("surface_logical",rows)
    rows = []
    for w in [.30,.50,.75]:
        for d in [5,7,9,11,15,31,63,127,255,511,1023]:
            for width in sorted({1, min(5,d), 2*int(np.sqrt(d)/2)+1, d}):
                rows.append(strip(d,width,w))
    save("surface_strip",rows)


if __name__ == "__main__":
    run()
