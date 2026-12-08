"""Sharp range of old-minus-new joint accuracy from coordinate marginals."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
import json
import numpy as np
from scipy.optimize import linprog

def cap(q,u):
    if not q: return Q(0), Q(0)
    lo=max(0,1-sum(1-x for x in u))
    hi=min(u,default=Q(1))
    e=min(hi,max(lo,max(q)))
    f=[min(a,e) for a in q]
    s=sum(f)
    if len(q)==1 or s<=e:
        return (2*f[0]-e if len(q)==1 else s-e),e
    return min(min(f),(s-e)/(len(q)-1)),e

def arcs(w,ls,cover):
    """Lift marginal lengths onto a line or circle; returns refined segments."""
    assert w>=0 and all(0<=l<=w for l in ls)
    if w==0: return []
    at=Q(0)
    pieces=[]
    for l in ls:
        a=at if cover else Q(0)
        b=a+l
        seg=[(a,min(b,w))]
        if b>w: seg.append((Q(0),b-w))
        pieces.append(seg)
        if cover: at=b%w
    ends=sorted({Q(0),w}|{t for part in pieces for seg in part for t in seg})
    return [(b-a,tuple(int(any(x<=(a+b)/2<y for x,y in seg)) for seg in pieces)) for a,b in zip(ends,ends[1:])]

def exemplar(q,u):
    m=len(q)
    if m==0: raise ValueError('Needs a changed coordinate')
    value,e=cap(q,u)
    f=[min(a,e) for a in q]
    dist=defaultdict(Q)
    shared=0 if m==1 or sum(f)<=e else value
    if shared: dist[(1,)*(m+len(u))]+=shared
    for p,x in arcs(e-shared,[a-shared for a in f],True):
        dist[x+(1,)*len(u)]+=p
    remaining_faults=arcs(1-e,[a-b for a,b in zip(q,f)],False)
    remaining_unchanged=arcs(1-e,[1-a for a in u],True)
    if remaining_faults:
        # Independent overlays inside E complement.
        for a,x in remaining_faults:
            for b,y in remaining_unchanged:
                assert any(y)  # No row here is all-correct on unchanged coordinates.
                dist[x+tuple(1-i for i in y)]+=a*b/(1-e)
    assert sum(dist.values())==1
    assert tuple(sum(w for z,w in dist.items() if z[i]) for i in range(m+len(u)))==tuple(q)+tuple(u)
    assert dist[(1,)*(m+len(u))]-dist[(0,)*m+(1,)*len(u)]==value
    return {'upper':value,'e':e,'support':len([x for x in dist.values() if x])}

def lp(q,u):
    m=len(q)
    n=m+len(u)
    y=np.array(list(product((0,1),repeat=n)),dtype=float)
    obj=(y==1).all(1).astype(float)-(y==[0]*m+[1]*len(u)).all(1).astype(float)
    a=np.vstack([np.ones(len(y)),y.T])
    b=[1]+[float(x) for x in list(q)+list(u)]
    out=[]
    for sg in [1,-1]:
        r=linprog(sg*obj,A_eq=a,b_eq=b,bounds=(0,None),method='highs')
        assert r.success
        out.append(sg*r.fun)
    return tuple(out)

def audit():
    grid=[Q(i,4) for i in range(5)]
    checked=0
    max_support=0
    for m in range(1,5):
        for n in range(3):
            for r in product(grid,repeat=m+n):
                out=exemplar(r[:m],r[m:])
                max_support=max(max_support,out['support'])
                checked+=1
    rng=np.random.default_rng(2101)
    err=0
    for j in range(512):
        m=int(rng.integers(1,7))
        n=int(rng.integers(0,min(4,9-m)))
        q=[Q(int(x),32) for x in rng.integers(0,33,m)]
        u=[Q(int(x),32) for x in rng.integers(0,33,n)]
        low,high=lp(q,u)
        exact_low=-exemplar([1-x for x in q],u)['upper']
        exact_high=exemplar(q,u)['upper']
        err=max(err,abs(low-float(exact_low)),abs(high-float(exact_high)))
        assert err<1e-8
    q=[Q(3,10)]*3
    u=[Q(4,5)]
    return dict(exact_rational_couplings=checked,largest_support=max_support,linear_programs=1024,
                max_lp_discrepancy=err, example_exact_interval=[
                   str(-cap([1-x for x in q],u)[0]),str(cap(q,u)[0])],
                numpy=np.__version__,scipy=__import__('scipy').__version__)
if __name__=='__main__':
    print(json.dumps(audit(),indent=2))
