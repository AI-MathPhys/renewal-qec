"""Exact two-law calibration check for independent full-width syndrome records.
Run with assertions enabled. Requires finite.py in the same directory.
"""
from math import factorial, prod
from fractions import Fraction as F
from pathlib import Path
from collections import defaultdict
import csv
import finite

def counts(n,k):
    if k==1:
        yield (n,)
    else:
        for i in range(n+1):
            for c in counts(n-i,k-1):
                yield (i,)+c

def calibration(d):
    symbols=(0,1,4,5,2)
    def law(v):
        a,b,c,p=finite.masses(v)
        return dict(zip(symbols,(a,b,b,c,p)))
    laws=[law(v) for v in (30,100)]
    # Add ordered histories rather than projected records. The orbit size
    # depends on support. Use a common denominator 60 for sizes 1..5.
    tab=defaultdict(int)
    for c in counts(d,5):
        shifts=[u for u in range(8) if all(z^u in laws[0] for z,n in zip(symbols,c) if n)]
        sums=tuple(sum(prod(P.get(z^u,0)**n for z,n in zip(symbols,c))
            for u in shifts) for P in laws)
        tab[sums]+=(factorial(d)//prod(factorial(n) for n in c))*(60//len(shifts))
    assert all(t%60==0 for t in tab.values())
    pairs=[(a*(t//60),b*(t//60)) for (a,b),t in tab.items()]
    assert sum(a for a,b in pairs)==sum(b for a,b in pairs)==100000**d
    if d<=7:
        U,V=[finite.direct(d,n) for n in (30,100)]
        check=defaultdict(int)
        for y in U:check[sum(U[y]),sum(V[y])]+=60
        assert check==tab
    return pairs

def conflicts(d):
    saved=[]
    def get(ra,rb,C):
        saved.extend(C)
        return finite.solve(ra,rb,C)
    # Collect endpoint margins via the public callback parameter in finite.risk.
    (ra,rb),[baseline],_=finite.risk(d,[30,100],[(0,1)],0,solver=get)
    return ra,rb,saved,baseline

def exact(ra,rb,C,weights,n):
    if not C:return F(0)
    if n==0:return finite.solve(ra,rb,C.copy())
    if n==1:return finite.solve(ra*sum(x for x,y in weights),rb*sum(y for x,y in weights),
                                [(a*x,b*y) for a,b in C for x,y in weights])
    assert n==2
    # Maximize sum min(X*a,b)/(rb+X*ra) with each margin multiplied by
    # two calibration probabilities. At X=b/a its derivative changes sign.
    # In each row of the product, merge the first record with the margin.
    # The second record is shared. Use its sorted likelihood prefix sums.
    weights=sorted(weights,key=lambda pair:F(pair[1],pair[0]))
    ratios=[F(y,x) for x,y in weights]
    U,V=[0],[0]
    for x,y in weights:
        U.append(U[-1]+x)
        V.append(V[-1]+y)
    assert U[-1]==V[-1]
    def evaluate(t):
        un=vn=0
        next_a,next_b=0,1
        num,den=t.numerator,t.denominator
        for a,b in C:
            for x,y in weights:
                m,h=a*x,b*y
                lo,hi=0,len(weights)
                while lo<hi:
                    j=(lo+hi)//2
                    if ratios[j].numerator*h*den<=ratios[j].denominator*m*num:
                        lo=j+1
                    else:hi=j
                un+=m*(U[-1]-U[lo])
                vn+=h*V[lo]
                if lo<len(weights):
                    u,v=weights[lo]
                    if h*v*next_a<m*u*next_b:next_a,next_b=m*u,h*v
        nxt=F(next_b,next_a) if next_a else None
        return un*rb-vn*ra,nxt,(t*un+vn)/((rb+t*ra)*U[-1]**2)
    # Search until consecutive breakpoints bracket the sign change.
    lo,hi=F(0),max(F(b,a) for a,b in C)*ratios[-1]**2
    for iteration in range(256):
        mid=(lo+hi)/2
        slope,nxt,val=evaluate(mid)
        if slope==0:return val
        if slope<0:hi=mid
        else:
            lo=mid
            if nxt>=hi:
                assert nxt==hi
                return evaluate(hi)[2]
            if iteration%4==0:
                s,_,v=evaluate(nxt)
                if s<=0:return v
                lo=nxt
    raise ArithmeticError('Breakpoints did not converge')

def run():
    with Path(__file__).with_name('calibration.csv').open('w',newline='') as f:
        w=csv.writer(f)
        w.writerow(['distance','no_extra','one_extra','two_extra','two_over_zero'])
        for d in (3,5,7,9,11,13,15):
            ra,rb,C,baseline=conflicts(d)
            W=calibration(d)
            res=[exact(ra,rb,C,W,m) for m in (0,1,2)]
            if d<=9:
                test=finite.solve(ra*100000**(2*d),rb*100000**(2*d),
                    [(a*x*u,b*y*v) for a,b in C for x,y in W for u,v in W])
                assert test==res[2]
            assert baseline==res[0]>=res[1]>=res[2]>=0
            row=[d,*map(float,res),float(res[2]/baseline) if baseline else '']
            w.writerow(row)
            print(*row,flush=True)
if __name__=='__main__':run()
