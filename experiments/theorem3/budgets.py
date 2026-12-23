"""Large-distance minimax with zero, one and two held-out calibration records."""
import numpy as np
from scipy.special import gammaln, expit
from scipy.optimize import minimize_scalar
from scipy.fft import rfft, irfft, next_fast_len
from common import save, dual


def words(v):
    return np.array([.91+.03*v,.06*(1-v),.03*v,.03])


def deployment(d, v, w, width):
    """Log-domain orbit sums with a window on counts. Return log normalized margins."""
    f = gammaln(np.arange(d+1)+1)
    x = np.log(np.array([words(v), words(w)]))
    a,b,c,p = x.T
    b = b-np.log(2)
    k = np.arange(1,d//2+1)
    scale = d*np.log(2*np.sqrt(np.exp(b))*(np.exp(a/2)+np.exp(c/2)))
    inside = (f[d]-f[k]-f[d-k])[:,None]+np.logaddexp(
        k[:,None]*a+(d-k[:,None])*p,k[:,None]*p+(d-k[:,None])*c)
    risk = np.exp(inside-scale).sum(0)
    conflicts = []
    # Under the symmetric half-tilt each parity group has mean d/2,
    # and each minority symbol has probability sqrt(c)/(2*(sqrt(a)+sqrt(c))).
    mu = d*expit((c-a)/2)/2
    imin = max(0,int(mu.min()-width*np.sqrt(mu.min())))
    imax = int(np.ceil(mu.max()+width*np.sqrt(mu.max())+10))
    for e in range(d//2+1,min(d,int(d/2+width*np.sqrt(d)/2+3))+1):
        o = d-e
        i = np.arange(imin,min(imax,e//2)+1)[:,None]
        j = np.arange(imin,min(imax,o//2)+1)[None,:]
        lm = f[d]-f[i]-f[e-i]-f[j]-f[o-j]+np.log(2.)*(1.-(2*i==e)-(2*j==o))
        logs = []
        for h in range(2):
            t = np.logaddexp(i*a[h]+(e-i)*c[h],(e-i)*a[h]+i*c[h])+o*b[h]
            r = np.logaddexp(j*a[h]+(o-j)*c[h],(o-j)*a[h]+j*c[h])+e*b[h]
            # At e=d the extra singleton is present at i=0 only.
            if o==0 and imin==0:
                r = np.broadcast_to(r, lm.shape).copy()
                r[0,0] = np.logaddexp(r[0,0],d*p[h])
            risk[h] += np.exp(lm+np.minimum(t,r)-scale[h]).sum()
            logs.append((t,r))
        (u,s),(z,t) = logs
        flip = (u>s)!=(z>t)
        if flip.any():
            y = []
            for h,(m,n) in enumerate(logs):
                delta = abs(m-n)[flip]
                with np.errstate(divide="ignore"):
                    y.append((lm+np.maximum(m,n))[flip]-scale[h]+np.log(-np.expm1(-delta)))
            conflicts.append(np.column_stack(y))
    if not conflicts:
        return np.empty((0,2)), np.log(risk)+scale
    logs = np.concatenate(conflicts) - np.log(risk)
    return logs[np.isfinite(logs).all(1)], np.log(risk)+scale


def deposit(x, weight, step, n):
    pos = x/step
    i = np.floor(pos).astype(np.int64)
    rem = pos-i
    return np.bincount(i%n,weight*(1-rem),minlength=n)+np.bincount((i+1)%n,weight*rem,minlength=n)


def calibrated(d, v, w, margins, step, span):
    """Convolve Bhattacharyya-weighted log ratios, without probability-tail subtraction."""
    if not len(margins):
        return [0.]*3
    a, b = words(v), words(w)
    rho = np.sqrt(a*b).sum()
    q = np.sqrt(a*b)/rho
    ll = np.log(a/b)
    mean = q@ll
    sd = np.sqrt(q@(ll-mean)**2)
    z = margins[:,0]-margins[:,1]
    amp = np.exp(margins.mean(1))
    n = next_fast_len(int(2*span/step)+2,real=True)
    grid = (np.arange(n)+n//2)%n-n//2
    grid = grid*step
    # Outlying log ratios give negligible kernel values. No wrapped support
    # is kept on the deployment side.
    keep = abs(z)<.55*span
    start = rfft(deposit(z[keep],amp[keep],step,n))
    one = rfft(deposit(ll-mean,q,step,n))
    one[0] = 1
    out = [dual(*np.exp(margins.T))[0]]
    for k in [1,2]:
        count = d*k
        assert count*abs(mean)+10*np.sqrt(count)*sd < .44*span
        weights = irfft(start*(one**count),n=n)*np.exp(count*np.log(rho))
        # Tiny FFT residuals at large log ratios can be signed.
        values = grid+count*mean
        def objective(s):
            return -(weights@np.exp(-.5*np.abs(values+s)))/(2*np.cosh(.5*s))
        res = minimize_scalar(objective,bounds=(-16,16),method="bounded",options={"xatol":step/32})
        out.append(-res.fun)
    return out


def run():
    rows = []
    for d in [15,31,63,127,255,511,1023,2047,4095,8191,16383]:
        laws = [("fixed",.03,.10)]
        if d>=255:
            h=.035*np.sqrt(255/d)
            laws.append(("moving",.065-h,.065+h))
        for family,v,w in laws:
            for width,step,span in [(9,.0004,240),(12,.0002,300)]:
                m,r = deployment(d,v,w,width)
                vals = calibrated(d,v,w,m,step,span)
                # A clean majority of quiet site words uniquely identifies
                # the true lift. Bound transfer by total conflicting regret.
                a = min(words(v)[0],words(w)[0])
                log_failure = d*np.log(2*np.sqrt(a*(1-a)))
                log_penalty = (np.logaddexp.reduce(m,axis=0).max() if len(m) else -np.inf)
                err = (np.log(2)+log_failure+log_penalty)/np.log(10)
                print(d,family,width,*vals,err,flush=True)
                rows.append(dict(d=d,family=family,v=v,w=w,width=width,step=step,span=span,
                    log_oracle_v=r[0],log_oracle_w=r[1],no_extra=vals[0],one_extra=vals[1],
                    two_extra=vals[2],lift_log10_proxy=err))
            save("budgets",rows)


if __name__ == "__main__":
    run()
