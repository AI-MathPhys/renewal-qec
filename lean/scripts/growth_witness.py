"""Generate candidate G.4 and G.5 growth proofs from lean/.

The kernel checks the integer tables independently. The eigenvector
iteration is just a proposal. Require Python 3.11+, NumPy and SciPy.
"""
from pathlib import Path
from math import isqrt
from adaptive_witness import (
    D, Z, n, init, fit, probe, expand, rounded, solve, digit_place,
    lean_table, lean_z, header, footer
)
import numpy as np
from scipy.sparse import csr_matrix

S=10**10
def model(V,W,Q,R,it,batch=6,upper=False):
    # use the same update proposal for the cross at all tilts
    A=init(R);B=A if W==V else init(R)
    for i in range(it):
        X=fit(V,Q,A,upper,R)
        Y=X if W==V else fit(W,Q,B,upper,R)
        a,c,d=probe(A,B,X,Y)
        if W==V:expand(A,X,c+d,batch)
        else:expand(A,X,c,batch);expand(B,Y,d,batch)
    X=rounded(V,Q,R,A,upper)
    Y=X if V==W else rounded(W,Q,R,B,upper)
    return X,Y

def top(name,dep="GTiltCheck"):
    return header().replace("GCertRate",dep).replace("G.5. Adaptive","G.4–G.5. Tilted").replace(
        "adaptive_witness", "growth_witness").replace("Factor.Cert","Factor.Tilt").replace(
        "noncomputable section","noncomputable section\nopen Cert")
def emit(name,text):
    Path("RenewalQEC/G"+name+".lean").write_text(text+footer().replace(
        "Factor.Cert","Factor.Tilt"),encoding="utf8",newline="\n")

def tilted(X,m):
    factors=[];rows=[]
    for row in X[1]:
        rows.append([])
        for dst in row:
            x=sum(w for k,w in dst)
            p=(S*D)**256*x**(2*m)*D**(2*(256-m))
            a=p
            for _ in range(8):a=isqrt(a)
            a//=x*D**2
            assert S<=10*a and (a*x*D**2)**256<=p<=((a+1)*x*D**2)**256
            factors.append(a)
            rows[-1].append([(k,w*a) for k,w in dst])
    return (X[0],rows),factors

def enc(X,Y):
    A,B=X[0],Y[0]
    rows=[(i,j) for i,x in enumerate(A) for j,y in enumerate(B) if x[0]!=y[0]]
    index={p:i for i,p in enumerate(rows)}
    col=[];data=[];ends=[0]
    for i,j in rows:
        for s in range(8):
            for h,d in X[1][i][s]:
                for k,f in Y[1][j][s^4]:
                    col.append(index[h,k]);data.append(d*f)
        ends.append(len(data))
    M=csr_matrix((np.array(data,float)/float((D*S)**2),col,ends),shape=(len(rows),len(rows)))
    z=np.ones(len(rows))
    for _ in range(400):
        t=M@z
        if np.ptp(t/z)<1e-12:break
        z=t/t.max()
    z=[int(round(b*Z)) for b in z]
    t=[sum(data[k]*z[col[k]] for k in range(i,j)) for i,j in zip(ends,ends[1:])]
    u=max((x+y*D*(S-10)**2-1)//(y*D*(S-10)**2) for x,y in zip(t,z))
    l=min(x//(y*D*S**2) for x,y in zip(t,z))
    assert min(z)>=4 and max(z)<=Z
    return l,u,dict(zip(rows,z))

def fac(prefix,side,t,m,f):
    key=prefix+side
    return f"""
def {key} (i s : ℕ) :={digit_place(f,40,'Nat.add (Nat.mul 8 i) s')}

theorem {key}_steps : steps {t} {m} {S} {key} = true := by
  decide +kernel
"""
def produce(W,R,it1,it2,prefix):
    V=30;Q=125
    vals=[]
    for v,s in [(V,'L'),(W,'R')]:
        X,_=model(v,v,Q,R,it1,8,True)
        a,z=solve(X,X,True)
        vals.append(a)
        name=prefix+"Self"+s
        t=prefix+"Oracle"+s
        emit(name,top(name)+lean_table(t,X,n,v,Q,R,True)+lean_z(name,t,t,X,X,n,a,z,True))
        print(name,v,a,len(z))
    X,Y=model(V,W,Q,R,it2,8)
    x=prefix+"Left";y=prefix+"Right"
    name=prefix+"Source"
    out=top(name)+lean_table(x,X,n,V,Q,R,False)+lean_table(y,Y,n,W,Q,R,False)
    for t in [x,y]:
        out+=f"""
theorem {t}_live : Live {t} = true := by
  decide +kernel
"""
    emit(name,out)
    k=132 if R else 130
    for m in [k-1,k,k+1]:
        A,F=tilted(X,m)
        B,G=tilted(Y,256-m)
        l,u,z=enc(A,B)
        name=prefix+str(m)
        out=top(name,"G"+prefix+"Source")+fac(name,"F",x,m,F)+fac(name,"G",y,256-m,G)
        out+=lean_z(name,x,y,X,Y,n,l,z,False).split("theorem")[0]
        out+=f"""theorem {name}_check : check {x} {y} {name}F {name}G {name} {S} {l} {u} {D} = true := by
  decide +kernel
"""
        emit(name,out)
        r=vals[0]**(m/256)*vals[1]**(1-m/256)
        a=int(l/r*10**8)-1;b=int(u/r*10**8)+2
        assert a**256*vals[0]**m*vals[1]**(256-m)<=(10**8*l)**256
        assert b**256*vals[0]**m*vals[1]**(256-m)>=(10**8*u)**256
        print(name,len(z),l,u,a,b,flush=True)

if __name__=='__main__':
    produce(300,0,11,15,"Ideal")
    produce(500,125,11,14,"Late")
