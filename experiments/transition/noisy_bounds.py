"""Noisy observed-syndrome bounds for the K=2 dead-time model.
Use Python >=3.10 with numpy, scipy. Do not disable assertions.
Floating point model: binary64, round to nearest, no fast math.
No dependence on the accuracy of a sparse eigensolver or transcendental powers.
"""
import os
os.environ["OPENBLAS_NUM_THREADS"]="1"
from itertools import product
import numpy as np
from scipy.sparse import csr_matrix

def root(x):
    y=np.sqrt(x)
    assert np.all((y*(1-1e-14))**2 < x) and np.all((y*(1+1e-14))**2 > x)
    return y

def powers(x,z,k):
    assert 0<k<256
    u=z
    for _ in range(8):
        u=root(u*(x if k&1 else z))
        k//=2
    return u

def lattice(n):
    g=np.indices((n+1,)*3).reshape(3,-1).T
    e=np.c_[np.full(len(g),n),g[:,0]]**4
    o=np.c_[np.full(len(g),n),g[:,1:]]**4
    return tuple(np.concatenate([np.roll(a,k,axis=1) for k,j in product(range(2),range(3))])
                 if a is e else np.concatenate([np.roll(a,j,axis=1) for k,j in product(range(2),range(3))])
                 for a in (e,o))

def make(v,w,Q,n,m,upper):
    # Recurrences in thousandths, q=1/Q, p=3/100. Directed output coefficients.
    assert 2<=n<=32 and 1<=v<=999 and 1<=w<=999 and 3<=Q<=1000
    assert upper in (True,False) and (not upper or m==128)
    assert 3*100000*Q**2*n**4 < 2**62
    e,o=lattice(n)
    N=len(e)
    M=1 if v==w and m==128 else 2
    mask=(np.array([0,3]),np.array([0,2,3]))
    den=100000*Q**2*n**4
    stride=(n+1)**3
    g=np.arange(n+1,dtype=np.int64)**4
    rows=N*M
    idx=np.zeros((rows,64),np.int32)
    val=np.zeros((rows,64))
    d=np.arange(N)
    for s in range(M):
        inputs=[e,o] if s==0 else [o,e]
        cols=slice(N*s,N*(s+1))
        for u,(r,y) in enumerate(product((0,1),range(4))):
            def mat(i,law):
                k=(mask[i^s][:,None]^mask[i^r][None,:]^y)
                b=k%2+k//2
                a=[91000+3*law,3*law] if i==r else [3000-3*law,3000,3000-3*law]
                return (Q-1)**(2-b)*np.array(a,dtype=np.int64)[None,:]
            A=inputs[r]@mat(r,[v,w][r])
            B=inputs[1-r]@mat(1-r,[v,w][1-r])
            i,j=np.argmax(A,1),np.argmax(B,1)
            x,z=A[d,i],B[d,j]
            top=np.array([A[d,1-i],B[d,(j+1)%3],B[d,(j+2)%3]]).T
            bot=np.array([x,z,z]).T
            assert 0<top.min() and np.all(top<=bot)
            # Exact cell and interpolation with int64, using Python integers
            # only if the product of the two numerators might exceed int64.
            if int(bot.max())*n**4 >= 2**63:
                top,bot=top.astype(object),bot.astype(object)
            scaled=top*n**4
            h=np.minimum(n-1,(root(root(top.astype(float)/bot.astype(float)))*n).astype(int))
            h-=scaled<bot*g[h]
            h+=scaled>bot*g[h+1]
            assert h.min()>=0 and h.max()<n
            l=scaled-bot*g[h]
            f=bot*g[h+1]-scaled
            assert np.all(l>=0) and np.all(f>=0)
            if upper:
                # Interpolate in sqrt(ratio), not ratio. Rationalize the
                # subtractions at the grid points to avoid cancellation.
                a=root(top.astype(float)/bot.astype(float))*n**2
                l=l.astype(float)/(a+h*h)
                f=f.astype(float)/(a+(h+1)**2)
            else:
                l,f=l.astype(float),f.astype(float)
            a=l+f
            assert np.all(a>0)
            prob=[f/a,l/a]
            base=powers(x.astype(float)/den,z.astype(float)/den,m if r==0 else 256-m)
            ix=(3*i+j)*stride+(r%M)*N+h[:,0]*(n+1)**2+h[:,1]*(n+1)+h[:,2]
            for b,(i,j,k) in enumerate(product(range(2),repeat=3)):
                idx[cols,8*u+b]=ix+i*(n+1)**2+j*(n+1)+k
                val[cols,8*u+b]=base*prob[i][:,0]*prob[j][:,1]*prob[k][:,2]
    assert np.isfinite(val).all() and val.min()>=0 and val.max()<=1.01
    assert np.all((val==0)|(val>1e-150))
    R=csr_matrix((val.ravel(),idx.ravel(),np.arange(0,64*(rows+1),64)),shape=(rows,rows))
    a=np.ones(rows)
    for _ in range(200):
        b=R@a
        if np.ptp(b/a)<1e-10:break
        a=b/b.max()
    # Recheck every row with positive arithmetic, using the computed vector
    # as a freely chosen test vector, not an exact eigenvector.
    assert a.min()>1e-12 and a.max()<=1.001
    b=np.zeros(rows)
    for j in range(64):
        b+=val[:,j]*a[idx[:,j]]
    return (float((b/a).min())*(1-1e-9),float((b/a).max())*(1+1e-9))

def chord(samples):
    # Lower bound for the global minimum by convexity of the LOWER GRID
    # spectral radius (log convex actually). No secants of mixed grids.
    k=sorted(samples)
    a,b,c=k
    la,ua=samples[a];lb,ub=samples[b];lc,uc=samples[c]
    assert lb>0 and la>ub and lc>ub
    # On [a,b] extend secant b--c backwards. On [b,c] extend a--b.
    return min(lb-(uc-lb)*(b-a)/(c-b),lb-(ua-lb)*(c-b)/(b-a))-1e-10

def costly(v,w,Q,n,k,delta=1,goal=1):
    A=make(v,v,Q,n,128,True)[1]
    B=make(w,w,Q,n,128,True)[1]
    print("oracle upper bounds",v,w,Q,n,A,B,flush=True)
    samples={}
    for t in [k-delta,k,k+delta]:
        s=make(v,w,Q,n,t,False)
        norm=powers(A,B,t)
        samples[t]=(s[0]/norm-1e-10,s[1]/norm+1e-10)
        print("lower-grid ratio at",t,"/256",samples[t],flush=True)
    base=chord(samples)
    print("growth base >=",base,flush=True)
    assert base>goal

def cheap(v,w,Q,n,goal=1):
    A=make(v,v,Q,n,128,False)[0]
    B=make(w,w,Q,n,128,False)[0]
    C=make(v,w,Q,n,128,True)[1]
    base=C/root(A*B)+1e-10
    print("decay",v,w,Q,n,"self lower",A,B,"cross upper",C,"ratio <=",base,flush=True)
    assert base<goal
if __name__=='__main__':
    cheap(30,300,1000,18,.99917)
    cheap(30,300,500,26,.999990)
    cheap(30,750,125,10,.988)
    cheap(30,750,50,9,.999)
    costly(30,300,125,24,130,goal=1.00028)
