"""Full observation enumeration for the two noisy repetition readout stages."""
import numpy as np
from common import dual, save, site


def priors(v, r):
    raw = site(v).reshape(2, 4)
    return (1-r)*raw + r*raw[::-1]


def line(d, q, r, v=.03, w=.50, prefix=4):
    """Index observations by relative terminal bits and two-bit check outcomes."""
    ps = np.array([priors(x,r) for x in (v,w)])
    noise = np.array([(1-q)**2,q*(1-q),q*(1-q),q*q])
    ix = np.arange(4)
    op = noise[ix[:,None]^ix]
    # axes: observation, law, first terminal bit, current two-bit mask
    def extend(arr):
        updated = arr @ op
        return np.concatenate([updated[:,:,:,ix^y]*ps[:,[b,1-b]]
                               for b in range(2) for y in range(4)])
    root = ps[None]
    for _ in range(min(prefix,d-1)):
        root = extend(root)
    total, oracle = np.zeros(2),np.zeros(2)
    conflicts = []
    for block in np.array_split(root, max(1,len(root)//64)):
        for _ in range(max(0,d-1-prefix)):
            block = extend(block)
        p = block.sum(axis=3)
        total += p.sum(axis=(0,2))
        oracle += p.min(axis=2).sum(axis=0)
        delta = p[:,:,0]-p[:,:,1]
        conflicts.append(abs(delta[delta[:,0]*delta[:,1]<0]))
    np.testing.assert_allclose(total,1,atol=2e-12,rtol=0)
    a,b = (np.concatenate(conflicts)/oracle).T
    excess, mix = dual(a,b)
    return dict(d=d,v=v,w=w,q=q,r=r,records=8**(d-1),oracle_v=oracle[0],oracle_w=oracle[1],
                conflict_records=len(a),relative=excess,prior_v=mix)


if __name__ == "__main__":
    rows = []
    for d in [3,5,7,9]:
        for q in [.001,.002,.008]:
            rows.append(line(d,q,.008))
            print(rows[-1],flush=True)
            save("readout",rows)
