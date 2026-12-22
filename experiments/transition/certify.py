"""Directed interval checks. Python 3.10+. Only the standard library is used.
Decimal logarithm, square root and exponential are correctly rounded to nearest.
Adjacent decimal neighbors are taken on either side of those results.
"""
from decimal import Decimal as D, localcontext, getcontext, ROUND_FLOOR, ROUND_CEILING
from dataclasses import dataclass
getcontext().prec = 52
def down(f):
    with localcontext() as ctx:
        ctx.rounding=ROUND_FLOOR
        return f()
def up(f):
    with localcontext() as ctx:
        ctx.rounding=ROUND_CEILING
        return f()
@dataclass(frozen=True)
class I:
    lo:D
    hi:D
    def __init__(self,a,b=None):
        assert not isinstance(a,float) and not isinstance(b,float)
        object.__setattr__(self,'lo',D(a))
        object.__setattr__(self,'hi',D(a if b is None else b))
        assert self.lo<=self.hi
    def __add__(self,o):
        o=iv(o)
        return I(down(lambda:self.lo+o.lo),up(lambda:self.hi+o.hi))
    __radd__=__add__
    def __neg__(self):
        return I(self.hi.copy_negate(),self.lo.copy_negate())
    def __sub__(self,o):return self+-iv(o)
    def __rsub__(self,o):return iv(o)+-self
    def __mul__(self,o):
        o=iv(o)
        pairs=[(x,y) for x in (self.lo,self.hi) for y in (o.lo,o.hi)]
        return I(down(lambda:min(x*y for x,y in pairs)),up(lambda:max(x*y for x,y in pairs)))
    __rmul__=__mul__
    def inv(self):
        assert self.lo*self.hi>0
        return I(down(lambda:1/self.hi),up(lambda:1/self.lo))
    def __truediv__(self,o):return self*iv(o).inv()
    def __rtruediv__(self,o):return iv(o)*self.inv()
    def sqrt(self):
        assert self.lo>0
        return I(self.lo.sqrt().next_minus(),self.hi.sqrt().next_plus())
    def log(self):
        assert self.lo>0
        return I(self.lo.ln().next_minus(),self.hi.ln().next_plus())
    def exp(self):
        return I(self.lo.exp().next_minus(),self.hi.exp().next_plus())
    def __repr__(self):
        with localcontext() as ctx:
            ctx.prec=18
            ctx.rounding=ROUND_FLOOR
            a=+self.lo
            ctx.rounding=ROUND_CEILING
            b=+self.hi
            return f'[{a}, {b}]'
def iv(x):return x if isinstance(x,I) else I(x)
def sq(x):return x*x
def maximum(x,y):return I(max(x.lo,y.lo),max(x.hi,y.hi))
def law(v):
    p=I('.03')
    a,b,c=1-3*p+p*v,p*(1-v),p*v
    E=2*b.sqrt()*(a.sqrt()+c.sqrt())
    J=2*(p*a).sqrt()
    return [a,b,b,c],E,J
def logs(v):
    P,E,J=law(v)
    return [(x/maximum(E,J)).log() for x in P]
def pair(v,w,t):
    A,C=logs(v),logs(w)
    ell=[x-C[k^1] for k,x in enumerate(A)]
    m=[(t*l+C[k^1]).exp() for k,l in enumerate(ell)]
    return sum(m),sum(r*l for r,l in zip(m,ell))
def minimum(v,w):
    lo,hi=D(0),D(1)
    for _ in range(80):
        t=(lo+hi)/2
        val,slope=pair(v,w,I(t))
        if slope.hi<0:lo=t
        elif slope.lo>0:hi=t
        else:break
    # A supporting tangent on [0,1] lower-bounds the minimum even if
    # the last bisection step cannot certify the derivative sign.
    lb=(val+slope*I(-t,1-t)).lo
    return I(lb,val.hi)
def intervals():
    x=4/(I(94)/3+((I(94)/3)*(I(94)/3+8)).sqrt())
    cut=1-1/sq(1+x)
    print('Endpoint/interior crossover',cut)
    assert cut.lo>D('.11034792156') and cut.hi<D('.11034792157')
    v=I('.03')
    for s,sign in (('.10',1),('.11',1),('.114',1),('.115',-1),('.11461390630',1),('.11461390631',-1),('.12',-1),('.75',-1)):
        b=minimum(v,I(s))
        print('w =',s,'B - 1',b-1)
        assert (sign*(b-1)).lo>0
        if s=='.10': assert D('1.00047009')<b.lo<=b.hi<D('1.00047010')
        if s=='.75': assert D('0.81062')<b.lo<=b.hi<D('0.81064')
    return cut


def local_box(v,w,k):
    """Upper bound second derivative along t=1/2+k(w-v), holding v fixed."""
    P,E,J=law(v)
    Q,F,L=law(w)
    assert E.lo>J.hi and F.lo>L.hi
    t=I('.5')+k*(w-v)
    assert 0<t.lo and t.hi<1
    p=I('.03')
    Y=[q.log() for q in Q]
    yp=[e*p/q for e,q in zip((1,-1,-1,1),Q)]
    ypp=[-sq(r) for r in yp]
    # log F = log 2 + log b/2 + log(sqrt a + sqrt c)
    ep=yp[1]/2+p/(2*(Q[0]*Q[3]).sqrt())
    epp=ypp[1]/2-p*(yp[0]+yp[3])/(4*(Q[0]*Q[3]).sqrt())
    total=I(0)
    for j in range(4):
        i=j^1
        A=(P[j]/E).log()
        C=Y[i]-F.log()
        Cp=yp[i]-ep
        Cpp=ypp[i]-epp
        h=t*A+(1-t)*C
        hp=k*(A-C)+(1-t)*Cp
        hpp=-2*k*Cp+(1-t)*Cpp
        total+=h.exp()*(sq(hp)+hpp)
    return total

def crossing_and_boxes():
    v=I('.03')
    w=I('.11461390630','.11461390631')
    P,E,J=law(v)
    Q,F,L=law(w)
    assert F.hi<L.lo and E.lo>J.hi
    A=logs(v)
    C=logs(w)
    assert pair(v,w,I('.5030'))[1].hi<0<pair(v,w,I('.5031'))[1].lo
    t=I('.5030','.5031')
    p=I('.03')
    m=[(t*x+(1-t)*C[j^1]).exp() for j,x in enumerate(A)]
    scores=[e*p/q-p/(2*Q[0]) for e,q in zip((1,-1,-1,1),Q)]
    deriv=(1-t)*sum(x*scores[j^1] for j,x in enumerate(m))
    assert deriv.hi<0
    print('Root interval derivative',deriv)
    # Log-likelihood gaps to opposite shifts at the critical tilt.
    for name,mu,pv in (('v',m,P),('w',[m[i^1] for i in range(4)],Q)):
        for mask in (1,2):
            gap=sum(mu[i]*(pv[i]/pv[i^mask]).log() for i in range(4))
            assert gap.lo>0
            print('weighted winning gap',name,mask,gap)
    # Interval extension encloses all v,w chosen independently from this box.
    v=I('0.0004999','0.0005001')
    result=local_box(v,v,I('-1.2'))
    print('Second derivative on',v,result)
    assert result.hi<D('-9.29')

def full_records():
    # One calibration block, with its complete fault history supplied.
    v,w,t=I('.03'),I('.10'),I('.5023158856')
    z,zp=pair(v,w,t)
    P,E,J=law(v)
    Q,F,L=law(w)
    p=I('.03')
    assert E.lo>J.hi and F.lo>L.lo
    ell=[(x/y).log() for x,y in zip(P,Q)]
    terms=[y*(t*r).exp() for y,r in zip(Q,ell)]
    a=sum(terms)+p
    ap=sum(x*r for x,r in zip(terms,ell))
    val,sl=z*a,zp*a+z*ap
    low=(val+sl*I(-t.lo,1-t.lo)).lo
    print('One full calibration block, pair base',I(low,val.hi))
    assert low>D('1.00012344') and val.hi<D('1.00012347')
    # Uniform two-block upper bound over all v,w in [.03,.10].
    A=1/I('.91').sqrt()
    B=1/I('.027').sqrt()
    r=I(1)/3
    assert (B-2*A*r).lo>0
    upper=sq(A+B*r)/(4*(1+2*sq(r)))
    print('Uniform ratio upper bound',upper)
    assert upper.hi<D('1.94')
    # Off-origin ambiguity terms vs the unshifted single-site affinity.
    assert (2*I('.09').sqrt()).hi<D('.61')
    assert (p/8).lo>D('.0037')
def noisy():
    def words(v):
        P,E,J=law(v)
        return [P[0],P[1],I('.03'),I(0),P[2],P[3],I(0),I(0)]
    def norm(v,w,odd,q,vec):
        P,Q=words(v),words(w)
        shifts=[1,2,4,7] if odd else [0,3,5,6]
        def cm(g):
            return (g&1)+2*((g^(g>>1))&1)
        H=[sum((x*Q[i^g]).sqrt() for i,x in enumerate(P)
               if x.lo>0 and Q[i^g].lo>0) for g in shifts]
        alpha=2*(q*(1-q)).sqrt()
        edge=[I(1),alpha,sq(alpha)]
        vec=list(map(I,vec))
        result=[sum(edge[(cm(g)^cm(h)).bit_count()]*u*y
                for h,u,y in zip(shifts,H,vec))/x for g,x in zip(shifts,vec)]
        return I(max(t.lo for t in result),max(t.hi for t in result))
    v,w,q=I('.03'),I('.10'),I('4e-8')
    Hv,Hw=law(v)[1],law(w)[1]
    a=norm(v,v,True,q,[1,'.052',1,'.00084'])/Hv
    b=norm(w,w,True,q,[1,'.254',1,'.00086'])/Hw
    c=norm(v,w,True,q,[1,'.082',1,'.00085'])
    e=norm(v,w,False,q,[1,'.00043','.00000022','.00043'])
    print('Noisy self bounds relative to ideal at q=4e-8',a,b)
    print('Noisy cross bounds odd and even',c,e)
    result=c*sq(e)/(Hv*Hw).sqrt()
    print('Noisy two-record ratio base upper bound',result)
    assert a.hi<D('1.000105') and b.hi<D('1.000105')
    assert result.hi<D('0.99985')
if __name__=='__main__':
    intervals()
    crossing_and_boxes()
    full_records()
    noisy()
