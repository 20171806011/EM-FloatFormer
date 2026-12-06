"""Audit byte tags and full-score signs on binary64 inputs with exact integers.

No conversion to an approximate complex interval library is needed for these
two particular checks. This does not evaluate the new interval itself with
directed rounding.
"""
import math
import numpy as np

def scale(*arrays):
    xs=[np.abs(v[v!=0]) for a in arrays for v in (a.real,a.imag)]
    min_exp=min(int(np.min(np.frexp(y)[1])) for y in xs if y.size)
    k=max(0,53-min_exp)
    assert k<500 # the fixture has no subnormals needing a larger conversion
    return k

def ints(a,k):
    # ldexp exactly shifts the supplied binary64 significands.
    r=np.ldexp(a.real,k).astype(object); i=np.ldexp(a.imag,k).astype(object)
    return r,i

def vector(vr,vi):
    r,i=[int(n) for n in vr],[int(n) for n in vi]
    assert all(t==x for t,x in zip(r,vr)) and all(t==x for t,x in zip(i,vi))
    return r,i

def norm2(x):
    return sum(a*a+b*b for a,b in zip(*x))

def dot(x,y):
    return (sum(a*c+b*d for a,b,c,d in zip(*x,*y)),
            sum(a*d-b*c for a,b,c,d in zip(*x,*y)))

def tag_ok(x,u,t):
    # min_{|p|=1} ||p x-u||^2 = ||x||^2+||u||^2-2|u*x|.
    q=norm2(x)+norm2(u)-t*t
    if q<=0: return True
    a,b=dot(u,x)
    return q*q<=4*(a*a+b*b)

def magnitude_interval(dot_value):
    a,b=dot_value
    square=(a*a+b*b)<<16
    n=math.isqrt(square)
    return n,n+(n*n!=square)

def audit(data):
    z,enc,groups,anchor_ids=data
    tcount=0; scount=0
    x=z[np.asarray(anchor_ids)]
    for b,(u,eta,_) in enc.items():
        k=scale(x,u,eta)
        rx,ix=ints(x,k); ru,iu=ints(u,k)
        tagged=np.ldexp(eta,k).reshape(-1)
        for xr,xi,ur,ui,t in zip(rx.reshape(-1,16),ix.reshape(-1,16),
                                  ru.reshape(-1,16),iu.reshape(-1,16),tagged):
            ti=int(t); assert t==ti and tag_ok(vector(xr,xi),vector(ur,ui),ti)
            tcount+=1
    k=scale(z)
    rr,ii=ints(z,k)
    cache={}
    def get(u):
        if u not in cache:
            cache[u]=[vector(x,y) for x,y in zip(rr[u].reshape(-1,16),ii[u].reshape(-1,16))]
        return cache[u]
    for a,b,c,_ in groups.values():
        for u,v,w in zip(a,b,c):
            lower=upper=0
            for x,y,h in zip(*(get(q) for q in (u,v,w))):
                f0,f1=magnitude_interval(dot(x,y))
                g0,g1=magnitude_interval(dot(x,h))
                lower+=f0-g1; upper+=f1-g0
            assert lower>0 or upper<0
            expected=(abs(np.sum(z[u].conj()*z[v],axis=-1))-abs(np.sum(z[u].conj()*z[w],axis=-1))).mean()
            assert (lower>0)==(expected>0)
            scount+=1
    return {"exact_dyadic_tag_checks":tcount,"exact_integer_enclosed_full_signs":scount}
