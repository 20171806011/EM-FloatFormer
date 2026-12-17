#!/usr/bin/env python3
"""Independent exact checks of fallible reference identification."""
from fractions import Fraction as Q
from itertools import product
from collections import Counter
from math import comb
import json

def coupled_world(world):
    out=Counter()
    for V,d in product(range(2),repeat=2):
        Y=V^d
        p=Q(1,2)*(Q(1,10) if d else Q(9,10))
        pc=d if world==0 else 0 if d else Q(1,9)
        for flip,f in ((0,1-pc),(1,pc)):
            X=V^flip
            out[X,Y,V]+=p*f
    assert sum(out.values())==1
    return out

def erased_noisy(z,V):
    return Q(1,5) if z==2 else Q(4,5)*(Q(9,10) if z==V else Q(1,10))

def repeat_observed(w,k):
    ans=Counter()
    for (X,Y,V),mass in w.items():
        for values in product(range(3),repeat=k):
            m=mass
            for z in values:
                m*=erased_noisy(z,V)
            ans[(Y,values)]+=m
    return ans

def correlation():
    a,b=map(coupled_world,(0,1))
    keys={}
    for i,w in enumerate((a,b)):
        leaves=Counter()
        v_y=Counter()
        for (x,y,v),p in w.items():
            leaves[x,v]+=p
            v_y[y,v]+=p
        assert all(leaves[x,v]==(Q(9,20) if x==v else Q(1,20))
                   for x,v in product(range(2),repeat=2))
        assert all(v_y[y,v]==(Q(9,20) if y==v else Q(1,20))
                   for y,v in product(range(2),repeat=2))
        keys[str(i)]=str(sum(m for (x,y,v),m in w.items() if x!=y))
    checked=0
    for k in range(1,7):
        r1,r2=repeat_observed(a,k),repeat_observed(b,k)
        assert r1==r2 and sum(r1.values())==1
        checked+=len(r1)
    assert keys=={'0':'0','1':'1/5'}
    return {'risk_by_world':keys,'checked_complete_receipt_transcripts':checked,
            'same_calibrated_marginal_error':'1/10','same_primary_reference_disagreement':'1/10',
            'invalid_marginal_deconvolution_risk':'0'}

def variance():
    p=Q(1,10)
    rho=Q(1,10)
    table=[]
    for n in (1,3,5,9,15):
        e=sum(comb(n,k)*p**k*(1-p)**(n-k) for k in range((n+1)//2,n+1))
        shared=rho+(1-2*rho)*e
        assert 0<e< Q(1,2) and rho < shared < Q(1,2)
        assert 1-2*shared==(1-2*rho)*(1-2*e)
        table.append({'repeats':n,'independent_error':str(e),'shared_error':str(shared),
                      'independent_TV':str(1-2*e),'shared_TV':str(1-2*shared)})
    return {'majority':table,'pair_disagreement_any_shared_flip_rate':str(2*p*(1-p))}

def strength():
    Q0=tuple(Q(v,20) for v in (15,1,4))
    Q1=tuple(Q(v,20) for v in (2,12,6))
    ds=tuple(y-x for x,y in zip(Q0,Q1))
    tv=sum(abs(u) for u in ds)/2
    subset={(set(i for i in range(3) if (m>>i)&1) != set() and
             sum(ds[i] for i in range(3) if (m>>i)&1) or Q()) for m in range(8)}
    assert max(subset)==tv==Q(13,20)
    E=(1,2)
    a=sum(Q0[i] for i in E)
    g=[(int(i in E)-a)/tv for i in range(3)]
    assert sum(w*v for w,v in zip(g,Q0))==0
    assert sum(w*v for w,v in zip(g,Q1))==1 and max(g)-min(g)==Q(20,13)
    assert ds[1]==Q(11,20)
    # Coordinate-only observation of an independently selected one of two
    # bits cannot identify parity of the current pair.
    two_ways=[[(u,u^p) for u in range(2)] for p in range(2)]
    for coordinate in (0,1):
        assert [Counter(v[coordinate] for v in law) for law in two_ways]==[Counter({0:1,1:1})]*2
    assert [sum(x^y for x,y in law)/2 for law in two_ways]==[0,1]
    return {'best_full_transcript_TV':str(tv),'only_valid_1_gap':str(ds[1]),
            'minimum_unbiased_range':str(max(g)-min(g)),
            'unbiased_proxy':list(map(str,g)),'single_coordinate_parity_fiber':['0','1']}

if __name__=='__main__':
    print(json.dumps(dict(correlation=correlation(),repetition=variance(),strength=strength()),
                     indent=2,sort_keys=True))
