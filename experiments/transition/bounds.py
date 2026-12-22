"""Noisy terminal readout. Run after compiling limits.c, with assertions enabled."""
from pathlib import Path
import ctypes as c
import sys,os
os.environ['OPENBLAS_NUM_THREADS']='1'
import numpy as np
from scipy.sparse import csr_matrix
from time import perf_counter
from functools import lru_cache

lib=c.CDLL(str(Path(__file__).with_name('limits.dll' if sys.platform=='win32' else 'limits.so')))
ptr=c.c_void_p
lib.chunk.argtypes=[c.c_int]*10+[ptr]*5
lib.chunk.restype=c.c_int
lib.apply.argtypes=[c.c_int]+[ptr]*4
lib.apply.restype=None

def node_count(v,w,Q,R,n,m,high):
    assert 0<v<1000 and 0<w<1000 and 2<n<=48 and 2<Q<=2000 and 2<R<=2000
    assert 3*100000*R*Q**2*n**4<2**64
    assert 0<m<256 and (not high or m==128)
    width=(n+1)**4
    orient=1 if v==w and m==128 else 2
    total=width*9*orient
    assert total<=2**31-1
    cap=min(total,4000000)
    tab=np.full(total,-1,np.int32)
    ids=np.empty(cap,np.int32)
    sz=c.c_int(orient)
    for k in range(orient):
        code=(9*k+1)*width-1
        ids[k]=code
        tab[code]=k
    step=16384
    start=0
    while start<sz.value:
        end=min(start+step,cap)
        i=np.empty((end-start,128),np.int32)
        x=np.empty(i.shape,np.float64)
        ret=lib.chunk(v,w,Q,R,n,m,high,start,end,cap,tab.ctypes.data,ids.ctypes.data,c.byref(sz),i.ctypes.data,x.ctypes.data)
        if ret<0:raise ArithmeticError((ret,start,n))
        count=min(ret,end)-start
        yield (start,count,i[:count],x[:count])
        start=end

@lru_cache(maxsize=48)
def bounds(v,w,Q,R,n,m=128,high=False):
    t=perf_counter()
    parts=list(node_count(v,w,Q,R,n,m,high))
    size=sum(k for _,k,_,_ in parts)
    # Optional sparse solver proposes a positive test vector
    mats=[(j,k,csr_matrix((x.ravel(),i.ravel(),np.arange(0,128*(k+1),128,dtype=np.int32)),shape=(k,size))) for j,k,i,x in parts]
    a=np.ones(size)
    b=np.empty_like(a)
    for iteration in range(220):
        for j,k,mat in mats:
            b[j:j+k]=mat@a
        if iteration%4==3 and np.ptp(b/a)<2e-9:break
        b/=b.max()
        a,b=b,a
    assert a.min()>1e-12 and a.max()<=1.01
    for j,k,i,x in parts:
        lib.apply(k,i.ctypes.data,x.ctypes.data,a.ctypes.data,b[j:].ctypes.data)
    lo,hi=float((b/a).min())*(1-1e-9),float((b/a).max())*(1+1e-9)
    print('radius',v,w,Q,R,n,m,'upper' if high else 'lower',size,lo,hi,iteration,round(perf_counter()-t,3),flush=True)
    return lo,hi

def costly(v,w,Q,R,n,k,delta=1,goal=0):
    A=bounds(v,v,Q,R,n,128,True)[1]
    B=bounds(w,w,Q,R,n,128,True)[1]
    samples=[]
    for t in [k-delta,k,k+delta]:
        s=bounds(v,w,Q,R,n,t,False)
        h=B
        for j in range(8):h=np.sqrt(h*(A if (t>>j)&1 else B))
        samples.append((float(s[0]/h)-1e-10,float(s[1]/h)+1e-10))
        print('ratio',t,samples[-1],flush=True)
    a,b,c1=samples
    if not(a[0]>b[1] and c1[0]>b[1]):
        print('TILT',samples,flush=True)
        assert goal==0
        return
    base=2*b[0]-max(a[1],c1[1])-1e-10
    print('GROWTH',v,w,Q,R,n,k,delta,base,flush=True)
    assert base>goal
    return base

def cheap(v,w,Q,R,n,goal=2):
    A=bounds(v,v,Q,R,n,128,False)[0]
    B=bounds(w,w,Q,R,n,128,False)[0]
    C=bounds(v,w,Q,R,n,128,True)[1]
    rate=C/float(np.sqrt(A*B))+1e-10
    print('DECAY',v,w,Q,R,n,rate,flush=True)
    assert rate<goal
    return rate
