"""Sections D.3–D.6 geometry and rational sufficient bounds. No sampling."""
from fractions import Fraction as F
from itertools import product
from math import sqrt

def groups(width, phase):
    return [tuple(j for j in (i,i+1) if 0<=j<width) for i in range(-phase,width,2)]
def half(x,phase):
    return tuple(sum(x[j] for j in g)%2 for g in groups(len(x),phase))

for m in range(1,14,2):
    for phase in [0,1]:
        a=set()
        for x in product(range(2),repeat=m):
            r=half(x,phase); s=half(x,phase^1)
            assert sum(r)%2==sum(s)%2
            a.add((r,s))
        assert len(a)==2**m
        for n in range(1,10):
            interfaces=[groups(m,phase^(k%2)) for k in range(2*n+1)]
            assert interfaces[n:]==interfaces[n::-1]
            for w in [m,m+2,m+4]:
                off=(w-m)//2
                for k,parts in enumerate(interfaces):
                    clipped=[tuple(j-off for j in g if off<=j<m+off)
                             for g in groups(w,phase^((k+off)%2))]
                    assert [g for g in clipped if g]==parts
print("Both phases, reflected interfaces, embedding, and all connector parities through width 13 passed")

# One-row block of width 3. Both half vectors determine the whole row.
# Verify common support and orientation after stacking with a reflection.
def xor(x,y):return tuple(i^j for i,j in zip(x,y))
def h3(x,p):
    return tuple(x[g[0]]^(x[g[1]] if len(g)>1 else 0) for g in groups(len(x),p))
def label(x):return sum(t>>2 for t in x)%2
for p in (0,1):
    words=(0,2,3,4,6,7)
    rows=list(product(words,repeat=3))
    A={(h3(x,p),h3(x,1-p)):x for x in rows}
    assert len(A)==len(rows)
    for dx in ((4,0,0),(0,4,0),(0,0,4),(4,4,4),(5,0,0),(7,0,0)):
        shift=h3(dx,p),h3(dx,1-p)
        keep=[]
        for (u,v),x in A.items():
            y=A.get((xor(u,shift[0]),xor(v,shift[1])))
            if y is None:continue
            assert label(x)!=label(y) and xor(x,y)==dx
            keep.append((x,y))
        if dx[0]==5: assert 0<len(keep)<len(rows)
        for x,y in keep:
            for u,v in keep:
                assert xor(h3(x,1-p),h3(u,1-p))==xor(h3(y,1-p),h3(v,1-p))
print("Noiseless half observations, common support, logical parity and reflection gluing passed")
for b in (F(1,1000),F(5,1000),F(10,1000)):
    r=F(8,1000)
    a=1-((1-r)*(1-F(297,100)*b)+r*F(97,100)*b)
    rho2=36*a*(1-a)
    assert (rho2<1)==(b<=F(5,1000))
    if b==F(5,1000):assert rho2<F(894,1000)**2
    print("bulk",float(b),"a",float(a),"rho",sqrt(rho2))
# Rational sufficient bounds for the square-patch transfer.
pb=F(1,10**16)
r=F(1,10**20)
u=F(1,10**8)
v=F(1,10**10)
assert u*u==pb and v*v==r and r<=pb
h=F(15,100)
assert 4*F(91,100)*F(75,10000)>h*h
for q in [F(1,1000),F(8,1000)]:
    c=4*q*(1-q)
    x=12*u/h
    assert x<1
    k=15*u/c+(2*v/h+256*x*x/(1-x))/(c*c)
    print('q',float(q),'kappa',float(k))
    if q==F(1,1000):
        B=F(99917,100000)/(1-k)
        print('decay upper',float(B))
        assert k<F(14,100000) and B<F(99931,100000)
    else:
        A=F(100028,100000)*(1-k)
        B=F(988,1000)/(1-k)
        print('growth lower',float(A),'decay upper',float(B))
        assert k<F(7,10**6) and A>F(100027,100000) and B<F(98801,100000)
