"""Bounds for the noisy comparison in the supplement. Keep assertions enabled."""
import argparse
from itertools import product

import numpy as np
from bounds import cheap, costly, node_count

def site(v,r):
    # Direct enumeration of cumulative masks and final readout.
    table=np.zeros((2,4))
    p=.03
    for word,mass in zip((0,1,2,4,5),(1-3*p+p*v,p*(1-v),p,p*(1-v),p*v)):
        u=(word&1)+2*((word^(word>>1))&1)
        bit=word.bit_count()%2
        table[bit,u]+=mass*(1-r)
        table[1-bit,u]+=mass*r
    return table

def grid_check(v,w,Q,R,n,m,hi):
    # Compare four site extensions starting from the all-ones vectors with
    # the literal forward recursion over all observed symbol strings.
    blocks=list(node_count(v,w,Q,R,n,m,hi))
    a=np.vstack([x[2] for x in blocks]);b=np.vstack([x[3] for x in blocks])
    # Reconstruct grid coordinates by replaying the deterministic map.
    import ctypes as ct
    from bounds import lib
    M=1 if v==w and m==128 else 2
    width=(n+1)**4
    tab=np.full(width*9*M,-1,np.int32)
    ids=np.empty(len(tab),np.int32)
    for k in range(M):
        ids[k]=(9*k+1)*width-1
        tab[ids[k]]=k
    sz=ct.c_int(M)
    i=np.zeros_like(a);p=np.zeros_like(b)
    assert lib.chunk(v,w,Q,R,n,m,hi,0,len(i),len(ids),tab.ctypes.data,ids.ctypes.data,ct.byref(sz),i.ctypes.data,p.ctypes.data)==len(i)
    assert np.array_equal(a,i) and np.allclose(p,b)
    frac=m/256
    code=ids[:len(a)]
    g=(np.array(np.unravel_index(code%width,(n+1,)*4))/n)**4
    t=np.where(code<9*width,frac,1-frac)
    vec=(1+g[0]+g[1])**t*(1+g[2]+g[3])**(1-t)
    for _ in range(4):vec=(vec[a]*b).sum(1)
    q=1/Q
    prior=[site(u/1000,1/R) for u in [v,w]]
    P=np.array([(1-q)**2,q*(1-q),q*(1-q),q*q])
    mask=np.arange(4)
    for s in range(M):
        A=B=np.array([[1.,0.,1.,1.]])
        for _ in range(4):
            def ext(C,o):
                return np.vstack([(C@P[mask[:,None]^mask[None,:]^y])*prior[o^s][r^o] for r,y in product(range(2),range(4))])
            A,B=ext(A,0),ext(B,1)
        f=1-frac if s else frac
        x=(A.sum(1)**f*B.sum(1)**(1-f)).sum()
        assert (x<=vec[s]+1e-13 if hi else x>=vec[s]-1e-13)
        print('upper' if hi else 'lower',v,w,Q,R,m,s,vec[s],x,flush=True)



def check_grid():
    for w,Q,R in ((300,1000,1000),(500,125,125),(750,125,125)):
        for m,hi in [(128,False),(128,True),(130,False)]:
            grid_check(30,w,Q,R,4,m,hi)
    grid_check(30,30,125,125,4,128,True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--grid-only", action="store_true",
                        help="Compare four grid extensions with direct observation sums and stop.")
    args = parser.parse_args()
    check_grid()
    if not args.grid_only:
        cheap(30,500,1000,125,14,.99851)
        cheap(30,500,500,125,19,.99993)
        costly(30,500,125,125,17,132,goal=1.00017)
