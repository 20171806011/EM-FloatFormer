"""Exact centered-input geometric diagnostic, no hardware models or emissions."""
import itertools as it
import json
from fractions import Fraction as Q
from math import sqrt

TONES=tuple(i for i in range(-28,29) if i)
TARGET=(-18,-17,-16,-15,-14)

def dot(a,b): return sum(x*y for x,y in zip(a,b))
def vec(values):
    x=tuple(Q(values.get(i,0)) for i in TONES)
    mean=sum(x)/len(x)
    return tuple(v-mean for v in x)
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def mul(a,s): return tuple(x*s for x in a)
def projection(x,basis):
    r=x
    for b in basis:
        r=sub(r,mul(b,dot(r,b)/dot(b,b)))
    return r
def setup():
    b=vec({i:1 for i in TONES if -8<=i<=7})
    a=vec({i:1 if i%2 else -1 for i in TONES})
    r=projection(a,(b,))
    xs=[vec({i:1}) for i in TARGET]
    res=[projection(x,(b,r)) for x in xs]
    assert all(dot(z,s)==0 for z in res for s in (b,a))
    return (b,r),xs,res
def run():
    B,X,R=setup()
    totals=[dot(x,x) for x in X]
    base=tuple(dot(z,z)/t for z,t in zip(R,totals))
    def score(c):
        v=vec(dict(zip(TARGET,c)))
        r=projection(v,B)
        rr=dot(r,r)
        assert rr>0
        return tuple(s-dot(z,r)**2/(rr*t) for z,s,t in zip(R,base,totals))
    def render(c,l):
        return dict(pattern=list(c),fractions=list(map(str,l)),mean_squared=float(sum(l)/len(l)),
                    worst_squared=float(max(l)),worst_norm=sqrt(float(max(l))))
    rows={}
    # Only the first nonzero is required positive (global sign gives the same span).
    for c in it.product((-1,0,1),repeat=len(TARGET)):
        if next((v for v in c if v),0)!=1:
            continue
        rows[c]=score(c)
    ans={}
    for k in range(1,6):
        q=min((c for c in rows if sum(x!=0 for x in c)<=k),
              key=lambda c:(max(rows[c]),sum(rows[c]),c))
        ans[k]=render(q,rows[q])
    c=(0,0,1,0,0)
    raw=vec(dict(zip(TARGET,c)))
    assert projection(raw,B)==R[2]
    assert score(c)[2]==0
    return dict(tones=TARGET,candidates=len(rows),base=render((0,)*5,base),
        by_at_most_k_active=ans,central_singleton=render(c,score(c)),
        in_phase_all=render((1,)*5,score((1,)*5)),
        alternating_local=render((1,-1,1,-1,1),score((1,-1,1,-1,1))))
if __name__=="__main__":
    print(json.dumps(run(),indent=2,sort_keys=True))
