"""Independent exact boundary-orbit benchmark for six pairs and a fixed decoder.
No external dependencies. Complexities are polynomial in d with integer arithmetic.
"""
from math import comb
from fractions import Fraction as F
from pathlib import Path
from functools import cmp_to_key
from itertools import product
from collections import defaultdict
import csv

def masses(n):
    # K=2, p=3/100, v=n/1000
    return 91000+3*n,3000-3*n,3*n,3000

def solve(ra,rb,C):
    # Dual lower-envelope breakpoints, all comparisons integral.
    C.sort(key=cmp_to_key(lambda x,y:y[0]*x[1]-x[0]*y[1]))
    a=sum(x for x,y in C)
    b=0
    for x,y in C:
        if (a-x)*rb <= (b+y)*ra:
            return F(a*y+b*x,x*rb+y*ra)
        a,b=a-x,b+y
    return F(0)

def risk(d,laws,edges,reference,solver=solve):
    assert d%2 and d>=3
    # Each boundary record has four histories up to the exceptional all-zero record.
    # Counts i,j split the even and odd parity groups under a representative shift.
    powers=[[[x**n for n in range(d+1)] for x in masses(v)] for v in laws]
    r=[0]*len(laws)
    f=[0]*len(laws)
    c=[[] for _ in edges]
    for e in range(d//2+1,d+1):
        o=d-e
        for i in range(e//2+1):
            me=comb(d,e)*comb(e,i)*(2 if 2*i!=e else 1)
            for j in range(o//2+1):
                mult=me*comb(o,j)*(2 if 2*j!=o else 1)//2
                b=[]
                for k,(A,B,C,P) in enumerate(powers):
                    lhs=(A[i]*C[e-i]+A[e-i]*C[i])*B[o]
                    rhs=(A[j]*C[o-j]+A[o-j]*C[j])*B[e]
                    if e==d and i==0:rhs+=P[d]
                    r[k]+=min(lhs,rhs)*mult
                    b.append(lhs-rhs)
                for k,x in enumerate(b):
                    if (x>0)!=(b[reference]>0):f[k]+=abs(x)*mult
                for out,(u,v) in zip(c,edges):
                    if (b[u]>0>b[v]) or (b[v]>0>b[u]):
                        out.append((mult*abs(b[u]),mult*abs(b[v])))
    for k,(A,B,C,P) in enumerate(powers):
        r[k]+=sum(comb(d,j)*(A[j]*P[d-j]+P[j]*C[d-j]) for j in range(1,d//2+1))
    return r,[solver(r[i],r[j],cc) for cc,(i,j) in zip(c,edges)],[F(y,x) for y,x in zip(f,r)]

def direct(d,n):
    a,b,c,p=masses(n)
    mass={0:a,1:b,4:b,5:c,2:p}
    tab=defaultdict(lambda:[0,0])
    for z in product(mass,repeat=d):
        w=1
        for x in z:w*=mass[x]
        tab[tuple(x^z[0] for x in z[1:])][z[0].bit_count()%2]+=w
    return tab

def run():
    laws=[30,100,110,114,115,120,750,111,130,160,300,500,950]
    edges=[(0,k) for k in range(1,7)]
    ref=7
    file=Path(__file__).with_name('distances.csv')
    with file.open('w',newline='') as out:
        w=csv.writer(out)
        w.writerow(['d']+['minimax_030_'+str(laws[j]) for i,j in edges]+['fixed_111_on_'+str(laws[k]) for k in range(ref,len(laws))])
        for d in (3,5,7,11,21,31,51,75,101,151,201):
            r,x,f=risk(d,laws,edges,ref)
            if d<=5:
                tables=[direct(d,n) for n in laws]
                for i,T in enumerate(tables):
                    assert sum(min(a,b) for a,b in T.values())==r[i]
                    assert sum(T[y][int(a>b)] for y,(a,b) in tables[ref].items())==r[i]*(1+f[i])
                for idx,(u,v) in enumerate(edges):
                    costs=[]
                    for y in tables[u]:
                        a,b=(tables[k][y][0]-tables[k][y][1] for k in (u,v))
                        if a*b<0:costs.append((abs(a),abs(b)))
                    # Evaluate the dual at every breakpoint, independent of the sorting rule.
                    breakpoints={F(b*r[u],a*r[v]+b*r[u]) for a,b in costs}
                    assert x[idx]==max((sum(min(t*a/r[u],(1-t)*b/r[v]) for a,b in costs)
                        for t in breakpoints),default=F(0))
            w.writerow([d,*map(float,x),*map(float,f[ref:])])
            print(d,*(f'{float(t):.6g}' for t in x),flush=True)
if __name__=='__main__':run()
