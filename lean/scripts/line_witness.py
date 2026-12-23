"""Generate the three G.5 order-10 half-tilt witnesses.

Run from lean/ with NumPy and SciPy. The sparse iteration is used only
to propose integers. Lean checks both the single-vector moments and
every paired row independently. Last-place changes in the proposal
can change the exact rational bounds in GTenResult.lean.
"""
from itertools import product
from math import isqrt, prod, sqrt, floor, ceil
import numpy as np
from scipy.sparse import csr_matrix
from bisect import bisect_right
D = 10**12
Z = 10**14
def make(V,Q,knots,upper,R=0):
    n=knots[-1]
    nodes=[(0,(n,n if R else 0,n)),(1,(n,n,n))]
    mapping={x:i for i,x in enumerate(nodes)}
    masks=[0,2,3]
    base=100000*Q**2*max(1,R)
    rows=[[91000+3*V,0,3*V],[3000-3*V,3000,3000-3*V]]
    T=[]
    for bit,X in nodes:
        T.append([])
        for b,y in product(range(2),range(4)):
            U=[sum(X[i]**4*(Q-1)**(2-(y^masks[i]^masks[j]).bit_count()) for i in range(3))*
               ((R-1)*rows[b][j]+rows[1-b][j] if R else rows[b][j]) for j in range(3)]
            B=max(U)
            axes=[]
            for u in U:
                j=bisect_right(knots,isqrt(isqrt(u*n**4//B)))-1
                l=knots[j]
                if l**4*B==u*n**4:
                    axes.append([(l,1.)])
                else:
                    h=knots[j+1]
                    p=((sqrt(u*n**4/B)-l*l)/(h*h-l*l) if upper else
                       (u*n**4-l**4*B)/((h**4-l**4)*B))
                    axes.append([(l,1-p),(h,p)])
            dest=[]
            for cube in product(*axes):
                xi=tuple(c[0] for c in cube)
                weight=prod(c[1] for c in cube)*sqrt(B/(base*n**4))*D
                w=ceil(weight+1e-3) if upper else max(0,floor(weight-1e-3))
                if w:
                    if (b,xi) not in mapping:
                        mapping[b,xi]=len(nodes)
                        nodes.append((b,xi))
                    dest.append((mapping[b,xi],w))
            for j in range(3):
                a=U[j]*D**2
                if upper:
                    assert a<=base*sum(w*nodes[k][1][j]**2 for k,w in dest)**2
                else:
                    assert a>=base*sum(w for k,w in dest)*sum(w*nodes[k][1][j]**4 for k,w in dest)
            T[-1].append(dest)
    order=sorted(range(len(nodes)),key=lambda i:nodes[i][0])
    remap={i:j for j,i in enumerate(order)}
    return [nodes[i] for i in order],[[[(remap[k],w) for k,w in dest] for dest in T[i]] for i in order]
def solve(X,Y,upper):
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
    M=csr_matrix((np.array(data,float)/float(D**2),col,ends),shape=(len(rows),len(rows)))
    z=np.ones(len(rows))
    for _ in range(400):
        t=M@z
        if np.ptp(t/z)<1e-12:break
        z=t/t.max()
    z=[int(round(b*Z)) for b in z]
    t=[sum(data[k]*z[col[k]] for k in range(i,j)) for i,j in zip(ends,ends[1:])]
    if upper:
        a=max((u*D+v*D**2-1)//(v*D**2) for u,v in zip(t,z))
    else:
        a=min(u*D//(v*D**2) for u,v in zip(t,z))
    assert min(z)>=4 and max(z)<=Z
    return a,dict(zip(rows,z))

def packed(x,w):
    assert all(0<=v<1<<w for v in x)
    return hex(int.from_bytes(b''.join(v.to_bytes(w//8,'little') for v in x),'little'))
def digit_place(x,w,idx):
    size=256
    def tree(i,k):
        if k==i+1:
            return packed(x[i*size:k*size],w)
        j=(i+k)//2
        return f'(cond (Nat.ble {j*size} pos)\n      {tree(j,k)}\n      {tree(i,j)})'
    return f'\n    let pos := {idx}\n    digit {w} {tree(0,(len(x)+size-1)//size)} (Nat.mod pos {size})'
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
  x i j :={digit_place(x,8,'Nat.add (Nat.mul 3 i) j')}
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

/-! # G.5. Order-10 integer witness generated by scripts/line_witness.py -/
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

def write(name,x,y,V,W,n=10,Q=125,R=0):
    from pathlib import Path
    u=V!=W
    X=make(V,Q,list(range(n+1)),u,R)
    Y=X if not u else make(W,Q,list(range(n+1)),u,R)
    a,z=solve(X,Y,u)
    print(name,len(z),a)
    text=header()+lean_table(x,X,n,V,Q,R,u)
    if u:
        text+=lean_table(y,Y,n,W,Q,R,u)
    text+=lean_z(name,x,y,X,Y,n,a,z,u)
    text+=footer()
    Path("RenewalQEC/G"+name+".lean").write_text(text,encoding="utf8",newline="\n")
if __name__=='__main__':
    write("TenLeft","left10","left10",30,30)
    write("TenRight","right10","right10",750,750)
    write("TenCross","cross10L","cross10R",30,750)
