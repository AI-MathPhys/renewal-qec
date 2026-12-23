"""Propose sparse adaptive half-tilt witnesses for G.4 and G.5.

Run in lean/ with NumPy and SciPy. This overwrites the nine generated
data modules. Only Lean's exact checks are used in the mathematical
proofs. Different proposals may require updating rational endpoints.
"""
from line_witness import D, Z, solve, packed, digit_place
from itertools import product
from math import ceil, floor
import numpy as np
from scipy.sparse import csr_matrix
from scipy.spatial import Delaunay
n=60000
def init(R=0):
    return [(b,tuple(n*j for j in v)) for b in range(2) for v in product((1,0),repeat=3) if max(v) and (b or R or not v[1])]

# Delaunay simplices on each face in the ordinary or square-root coordinates.
def fit(V,Q,N,upper,R=0):
    mask=np.array([0,2,3])
    base=100000*Q**2*max(1,R)
    rows=np.array([[91000+3*V,0,3*V],[3000-3*V,3000,3000-3*V]],float)
    if R:rows=(R-1)*rows+rows[::-1]
    X=(np.array([v for b,v in N],float)/n)**4
    U=[]
    for b,y in product(range(2),range(4)):
        d=y^mask[:,None]^mask[None,:]
        U.append((X@((Q-1)**(2-d%2-d//2)))*rows[b]/base)
    U=np.stack(U,1)
    B=np.max(U,2)
    pt=(U/B[:,:,None])**.25
    W=np.zeros((len(N),8,4))
    J=np.zeros_like(W,int)
    for b in range(2):
        for axis in range(3):
            if not b and not R and axis==1:continue
            axes=[j for j in range(3) if j!=axis and (j!=1 or b or R)]
            indices=np.array([i for i,(bb,v) in enumerate(N) if b==bb and v[axis]==n])
            points=X[indices][:,axes]**.25
            i,s=np.where((np.argmax(pt,axis=2)==axis)&(np.arange(8)//4==b))
            if not len(i): continue
            p=pt[i,s][:,axes]
            e=2 if upper else 4
            if len(axes)==1:
                sort=np.argsort(points[:,0]);a=points[sort,0];j=np.clip(np.searchsorted(a,p[:,0]),1,len(a)-1)
                J[i,s,:2]=indices[sort[np.stack((j-1,j),axis=1)]]
                theta=(p[:,0]**e-a[j-1]**e)/(a[j]**e-a[j-1]**e)
                W[i,s,0]=1-theta;W[i,s,1]=theta
            else:
                tri=Delaunay(points**e)
                j=tri.find_simplex(p**e,tol=1e-14 if R else 1e-9)
                assert j.min()>=0
                J[i,s,:3]=indices[tri.simplices[j]]
                T=tri.transform[j]
                W[i,s,:2]=np.einsum('ijk,ik->ij',T[:,:2],p**e-T[:,2])
                W[i,s,2]=1-W[i,s,0]-W[i,s,1]
    W=np.maximum(0,W)
    delta=np.sqrt(np.maximum(0,np.sum(W[:,:,:,None]*(pt[:,:,None,:]**2-np.sqrt(X[J]))**2,axis=2)))
    return J,W*np.sqrt(B)[:,:,None],pt,delta

# Rank updates by interpolation spread weighted by the left and right iterates.
def probe(A,B,X,Y):
    i,k=np.where(np.array([v[0] for v in A])[:,None]!=np.array([v[0] for v in B])[None,:])
    ix=np.zeros((len(A),len(B)),int)
    ix[i,k]=np.arange(len(i))
    jx,wx=X[:2];jy,wy=Y[:2];s=np.arange(8)^4
    J=ix[jx[i,:,:3,None],jy[k][:,s,None,:3]]
    W=wx[i,:,:3,None]*wy[k][:,s,None,:3]
    M=csr_matrix((W.ravel(),J.ravel(),np.arange(0,J.size+1,72)),shape=(len(i),len(i)))
    M.eliminate_zeros()
    z=np.ones(len(i))
    l=z.copy()
    for _ in range(150):
        t=M@z
        g=M.T@l
        l=g/g.sum()
        if np.ptp(t/z)<1e-10: break
        z=t/t.max()
    val=np.mean(t/z)
    flux=l[:,None]*np.sum(W*z[J],axis=(2,3))
    def rank(N,T,i,F):
        v=np.zeros((len(N),8))
        np.add.at(v,i,F)
        err=(T[3]**2/(T[2]**2+.035)).sum(2)
        return v*err
    return val,rank(A,X,i,flux),rank(B,Y,k,flux[:,s])
def expand(N,X,wei,count):
    p=X[2].reshape(-1,3)
    q=wei.ravel()
    o=np.argsort(-q)
    S=set(N)
    for j in o:
        if q[j]<=0:break
        v=(int((j%8)//4),tuple(int(round(n*x)) for x in p[j]))
        if v in S:continue
        if any(a==v[0] and sum((x-y)**2 for x,y in zip(v[1],b))<(.008*n)**2 for a,b in S): continue
        N.append(v);S.add(v)
        count-=1
        if count==0:break
    return N
def explore(V,W,Q,R=0,it=12,batch=6):
    A=init(R);B=A if W==V else init(R)
    for i in range(it):
        X=fit(V,Q,A,V!=W,R)
        Y=X if W==V else fit(W,Q,B,V!=W,R)
        a,c,d=probe(A,B,X,Y)

        if W==V:expand(A,X,c+d,batch)
        else:expand(A,X,c,batch);expand(B,Y,d,batch)
    return A,B


# Keep only weights passing an exact integer test in the desired direction.
def rounded(V,Q,R,N,upper):
    N=sorted(N,key=lambda p:p[0])
    J,W,_,_=fit(V,Q,N,upper,R)
    masks=[0,2,3]
    base=100000*Q**2*max(1,R)
    rows=[[91000+3*V,0,3*V],[3000-3*V,3000,3000-3*V]]
    T=[]
    for i,(bit,X) in enumerate(N):
        T.append([])
        for s,(b,y) in enumerate(product(range(2),range(4))):
            U=[sum(X[k]**4*(Q-1)**(2-(y^masks[k]^masks[j]).bit_count()) for k in range(3))*
               ((R-1)*rows[b][j]+rows[1-b][j] if R else rows[b][j]) for j in range(3)]
            for guard in [1,10,100,1000,10000]:
                dest=[]
                for j,v in zip(J[i,s,:3],W[i,s,:3]):
                    if v>0:
                        w=ceil(v*D)+guard if upper else max(0,floor(v*D)-guard)
                        if w:dest.append((int(j),w))
                assert all(N[k][0]==b for k,w in dest)
                if upper:
                    if all(U[j]*D**2<=base*sum(w*N[k][1][j]**2 for k,w in dest)**2 for j in range(3)):break
                else:
                    if all(U[j]*D**2>=base*sum(w for k,w in dest)*sum(w*N[k][1][j]**4 for k,w in dest) for j in range(3)):break
            else:raise ValueError((i,s,V,X,dest))
            T[-1].append(dest)
    return N,T
def check(V,W,Q,R,it,batch=6):
    A,B=explore(V,W,Q,R,it,batch)
    X=rounded(V,Q,R,A,V!=W)
    Y=X if V==W else rounded(W,Q,R,B,True)
    a,z=solve(X,Y,V!=W)
    print(V,W,Q,R,len(z),a,flush=True)
    return X,Y,a,z

def lean_table(name,T,n,V,Q,R,upper):
    b=str(upper).lower()
    N,rows=T
    e=sum(i==0 for i,x in N)
    assert N[0][1]==(n,n if R else 0,n) and N[e][1]==(n,n,n)
    x=[a for i,c in N for a in c]
    h=[];w=[]
    for row in rows:
        for s,dest in enumerate(row):
            assert len(dest)<=4
            for a,b1 in dest+[(0 if s<4 else e,0)]*(4-len(dest)):
                h.append(a);w.append(b1)
    return f"""
def {name} : Data where
  n := {n}
  D := {D}
  even := {e}
  odd := {len(N)-e}
  x i j :={digit_place(x,16,'Nat.add (Nat.mul 3 i) j')}
  dst i s j :={digit_place(h,16,'Nat.add (Nat.mul 32 i) (Nat.add (Nat.mul 4 s) j)')}
  wt i s j :={digit_place(w,40,'Nat.add (Nat.mul 32 i) (Nat.add (Nat.mul 4 s) j)')}

theorem {name}_ready : Ready {name} {R} := by
  constructor <;> decide +kernel

theorem {name}_mom : allMom {name} {V} {Q} {R} {b} = true := by
  decide +kernel
"""
def lean_z(name,x,y,X,Y,n,a,z,u):
    e=sum(i==0 for i,_ in X[0]);f=sum(i==0 for i,_ in Y[0]);o=len(Y[0])-f
    st=e*o
    index=f'(cond (Nat.ble {e} i) (Nat.add {st} (Nat.add (Nat.mul (Nat.sub i {e}) {f}) k)) (Nat.add (Nat.mul i {o}) (Nat.sub k {f})))'
    return f"""
def {name} (i k : ℕ) :={digit_place(list(z.values()),48,index)}

theorem {name}_check : verify {x} {y} {name} {Z} {a} {D} {str(u).lower()} = true := by
  decide +kernel
"""
def header():
    return """import RenewalQEC.GCertRate

/-! # G.5. Adaptive integer witness generated by scripts/adaptive_witness.py -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert
noncomputable section
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
"""
def footer():
    return """
end
end RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert
"""

def write(name,x,y,V,W,Q,R,it,batch=6):
    from pathlib import Path
    u=V!=W
    X,Y,a,z=check(V,W,Q,R,it,batch)
    text=header()+lean_table(x,X,n,V,Q,R,u)
    if u:
        text+=lean_table(y,Y,n,W,Q,R,u)
    text+=lean_z(name,x,y,X,Y,n,a,z,u)
    text+=footer()
    Path("RenewalQEC/G"+name+".lean").write_text(text,encoding="utf8",newline="\n")
if __name__=='__main__':
    write("OneLeft","left01","left01",30,30,1000,0,10)
    write("OneRight","right01","right01",300,300,1000,0,13)
    write("OneCross","cross01L","cross01R",30,300,1000,0,6)
    write("ReadOneL","readOneL","readOneL",30,30,1000,125,7,8)
    write("ReadOneR","readOneR","readOneR",500,500,1000,125,7,8)
    write("ReadOneC","readOneCL","readOneCR",30,500,1000,125,5,8)
    write("ReadTwoL","readTwoL","readTwoL",30,30,500,125,12,8)
    write("ReadTwoR","readTwoR","readTwoR",500,500,500,125,12,8)
    write("ReadTwoC","readTwoCL","readTwoCR",30,500,500,125,10,8)
