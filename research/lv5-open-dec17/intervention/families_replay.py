"""Exact rational enclosures and exhaustive toy realization for FAMILIES.md.
Runs standalone with Python 3.10+ (standard library only). No inputs or network.
"""
from fractions import Fraction as Q
from itertools import product, permutations
from functools import lru_cache
from math import factorial
import json

class B:
    """Closed rational intervals. All arithmetic in the certificates uses these."""
    def __init__(self, l, h=None):
        if isinstance(l,B):
            self.lo,self.hi=l.lo,l.hi
        else:
            self.lo=Q(l); self.hi=Q(h) if h is not None else Q(l)
        assert self.lo <= self.hi
    def __add__(self,r):
        r=B(r);return B(self.lo+r.lo,self.hi+r.hi)
    __radd__=__add__
    def __neg__(self):return B(-self.hi,-self.lo)
    def __sub__(self,r):return self+(-B(r))
    def __rsub__(self,r):return B(r)+(-self)
    def __mul__(self,r):
        r=B(r); z=[a*b for a in (self.lo,self.hi) for b in (r.lo,r.hi)]
        return B(min(z),max(z))
    __rmul__=__mul__
    def __truediv__(self,r):
        r=B(r);assert r.lo>0
        return self*B(1/r.hi,1/r.lo)
    def __rtruediv__(self,r):return B(r)/self
    def nums(self):return [float(self.lo),float(self.hi)]

@lru_cache(None)
def lnr(y):
    # First 32 terms of 2*atanh(z), then a geometric upper bound on the rest.
    assert 1<=y<=2
    z=(Q(y)-1)/(Q(y)+1)
    v=2*sum(z**(2*i+1)/(2*i+1) for i in range(32))
    return B(v,v+2*z**65/(65*(1-z*z)))

@lru_cache(None)
def lg(x):
    assert x>0
    x=Q(x); k=0
    while x<1: x*=2; k-=1
    while x>2: x/=2; k+=1
    return k+lnr(x)/lnr(2)

def h(x):
    x=B(x);assert 0<x.lo<=x.hi<=Q('.5')
    def val(z):return -z*lg(z)-(1-z)*lg(1-z)
    return B(val(x.lo).lo,val(x.hi).hi)

def dh(x):
    x=B(x);assert 0<x.lo<=x.hi<1
    return B(lg((1-x.hi)/x.hi).lo,lg((1-x.lo)/x.lo).hi)

def ff(p,a,b):
    p,a,b=map(B,(p,a,b));t=B('.4')-4*b;y=(1-p)*a+p*(1-t)
    v=h(y)-(1-p)*h(a)-p*h(t)
    dp=(1-a-t)*dh(y)+h(a)-h(t)
    da=(1-p)*(dh(y)-dh(a))
    db=4*p*(dh(y)+dh(t))
    return v,dp,da,db

def lower_tangent(p,r):
    v,_,da,db=ff(p,r,r)
    return min((v+(s-Q(r))*(da+db)).lo for s in [0,Q('.1')]),v.hi

def bounds():
    fixed,_=lower_tangent('.42','.0044')
    assert fixed>Q('.40292')
    lo,hi=lower_tangent('.5','.00278635')
    assert Q('.393780')<lo<=hi<Q('.393781')
    for r,sgn in [('.00278',-1),('.00279',1)]:
        _,_,fa,fb=ff('.5',r,r)
        assert (sgn*(fa+fb)).lo>0
    R=B('.00278','.00279'); _,fp,fa,fb=ff('.5',R,R)
    k=-fp/(fb-fa)
    assert k.lo>Q('.030') and k.hi<Q('.031')
    p=B('.45','.55'); a=R-k*(p-Q('.5')); b=R+k*(p-Q('.5'))
    t=B('.4')-4*b; y=(1-p)*a+p*(1-t);dy=1-t-a+(5*p-1)*k
    assert a.lo>=Q('.00123') and a.hi<=Q('.00434')
    assert t.lo>=Q('.38264') and t.hi<=Q('.39508')
    assert y.lo>Q('.27') and y.hi<Q('.345') and dy.lo>Q('.60')
    first=Q('.60')**2/(lnr(2)/4)
    # z(1-z) increases up to 1/2. Bound every positive term separately.
    am=Q('.00123');tm=Q('.38264');km=Q('.031')
    plus=10*km*dh('.27')+Q('.55')*km**2/(lnr(2)*am*(1-am))
    plus+=8*km*dh(tm)+16*Q('.55')*km**2/(lnr(2)*tm*(1-tm))
    assert first.lo>Q('2.05') and plus.hi<Q('1.36')
    outer=[]
    for p,a,b,endpoints in [('.418','.0052','.002',['0','.45']),
                              ('.55','.002','.0052',['.55','1'])]:
        v,dp,_,_=ff(p,a,b)
        bound=max((v+(Q(z)-Q(p))*dp).hi for z in endpoints)
        outer.append(float(bound));assert bound<Q('.392')
    return dict(adaptive=[float(lo),float(hi)],fixed_at_least=float(fixed),
                k=k.nums(),negative_magnitude_at_least=float(first.lo),
                positive_terms_at_most=float(plus.hi),outer_at_most=outer)

def lottery(n,err):
    t=n*err;k=int(t)
    return [(m,p) for m,p in [(k,k+1-t),(k+1,t-k)] if p]

def toy(n=5):
    """Simulate all words, context outcomes, unbiased rows and permutations."""
    words=list(product((0,1),repeat=n)); ps=list(permutations(range(n)))
    assert len(ps)==factorial(n)
    checks=draws=labels=0
    @lru_cache(None)
    def cover(ones,d0,d1):
        # Joint type via number of errors on each input symbol.
        Y=[y for y in words if sum(y)==ones+d0-d1]
        X=[x for x in words if sum(x)==ones]
        def hits(x,y):
            return (sum(a==0 and b==1 for a,b in zip(x,y))==d0 and
                    sum(a==1 and b==0 for a,b in zip(x,y))==d1)
        cells={y:set(x for x in X if hits(x,y)) for y in Y}
        remaining=set(X);code={}
        while remaining:
            q=max(Y,key=lambda y:len(cells[y]&remaining))
            group=cells[q]&remaining;assert group
            for x in group: code[x]=q
            remaining-=group
        return code
    a,b=Q('.0052'),Q('.002')
    for x in words:
        k=sum(x); A,Bb=(a,b) if 2*k<n else (b,a)
        risks=[Q(0) for _ in range(n)]
        # Context 1 can reveal true 1; context 2 can reveal true 0.
        for good,err in [(1,(A,Q('.4')-4*Bb)),(0,(Q('.4')-4*A,Bb))]:
            rr=[Q(0) for _ in range(n)]
            for (d0,p0),(d1,p1) in product(lottery(n-k,err[0]),lottery(k,err[1])):
                code=cover(k,d0,d1); counts=[0]*n
                for s in ps:
                    y=code[tuple(x[j] for j in s)]
                    for j,idx in enumerate(s):counts[idx]+=int(x[idx]!=y[j])
                    draws+=1
                for i in range(n):rr[i]+=counts[i]*p0*p1/len(ps)
            for i in range(n):
                assert rr[i]==err[x[i]]
                risks[i]+=rr[i]*(Q(1,4) if x[i]==good else Q(1))/2
                checks+=1
        assert risks==[Q('.05')]*n
        labels+=n
    return dict(n=n,inputs=len(words),permuted_lottery_cases=draws,
                exact_fallback_tests=checks,pointwise_risk_tests=labels,
                risk='1/20',joint_type_covers=cover.cache_info().currsize)
if __name__=='__main__':
    print(json.dumps(dict(intervals=bounds(),exhaustive_toy=toy()),indent=2))
