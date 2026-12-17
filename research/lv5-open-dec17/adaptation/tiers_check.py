#!/usr/bin/env python3
"""Finite-family credit allocation certificates; standard library only.
Stress all binary first-miss streams through 16 ticks, including impossible ones.
No assertion that a scheduler chosen using these counters can see a future miss.
"""
from fractions import Fraction as Q
from math import lcm
import json

gamma = Q(1,2)
p = (Q(1,8),Q(2,9),Q(1,3))
x = tuple(gamma*u/(gamma-u) for u in p)
w = tuple(u-v for u,v in zip(x,(0,)+x))
r = (Q(2,3),Q(1,2),Q(1,3))
s = tuple(u*u for u in r)
e = tuple((1-u)**2/5 for u in r)
f0 = Q(1,7)
budget = Q(143,1944)
target = (Q(1,360), Q(83,9720), Q(371,16200))

def envelope(xs, caps):
    start=0
    levels=[]
    y=Q()
    while start<len(xs):
        old=xs[start-1] if start else Q()
        slope,neg_index=min(((caps[i]-y)/(xs[i]-old),-i)
                           for i in range(start,len(xs)))
        if slope>=f0:
            levels.extend([f0]*(len(xs)-start))
            break
        assert slope>=0
        end=-neg_index
        levels.extend([slope]*(end-start+1))
        y=caps[end]
        start=end+1
    assert all(u<=v for u,v in zip(levels,levels[1:]))
    return tuple(levels)

def corners():
    caps=tuple((1+u/gamma)*v for u,v in zip(x,target))
    assert envelope(x,caps)==e
    # Loosen the middle constraint enough to force exact pooling of slopes.
    assert envelope(x,(caps[0],1,caps[2]))==(e[0],Q(39,500),Q(39,500))
    assert envelope(x,(Q(0),Q(0),Q(7)))==(Q(),Q(),f0)
    costs=tuple(sum(w[i]*s[i] for i in range(j+1))/(1+x[j]/gamma)
                for j in range(len(x)))
    assert costs==(Q(1,18),budget,Q(43,648))
    k=Q(7,100)
    assert costs[0]<k and costs[2]<k and k<costs[1]
    # With the middle promise removed, a common allocation fits both endpoints.
    assert w[0]*s[0]+(x[2]-x[0])*Q(19,50)**2 <= k*(1+2*x[2])
    assert w[0]*e[0]+(x[2]-x[0])*(1-Q(19,50))**2/5<=caps[2]
    # Random rational diagrams, checked against every pairwise chord, including origin.
    from itertools import product
    for vals in product(range(9),repeat=3):
        bounds=tuple(Q(v,31) for v in vals)
        levels=envelope(x,bounds)
        xs=(Q(),)+x
        ds=(Q(),)+bounds
        for j in range(1,4):
            z=xs[j]
            candidates=[ds[i]+f0*(z-xs[i]) for i in range(j+1)]
            candidates+=[ds[i]+(ds[k]-ds[i])*(z-xs[i])/(xs[k]-xs[i])
                         for i in range(j) for k in range(j,4)]
            assert sum(w[i]*levels[i] for i in range(j))==min(candidates)
    return {"caps":list(map(str,p)),"service":list(map(str,s)),
            "target":list(map(str,target)),"required_budget":list(map(str,costs)),
            "binding_index":2,"rational_diagrams":729}

def scaled(v, den):
    a=v*den
    assert a.denominator==1
    return a.numerator

def priority(depth=16):
    # Convert the rational envelopes to integers once.
    P=lcm(*(u.denominator for u in p))
    pi=tuple(scaled(v,P) for v in p)
    E=lcm(*(u.denominator for u in (*e,f0,*target)))
    ei=tuple(scaled(v,E) for v in (*e,f0))
    ti=tuple(scaled(v,E) for v in target)
    S=lcm(*(u.denominator for u in (*s,budget)))
    si=tuple(scaled(v,S) for v in (*s,Q(0)))
    ai=scaled(budget,S)
    slope=Q(ei[0])+sum((ei[i+1]-ei[i])*(1+2*x[i]) for i in range(3))
    slack=sum((ei[i+1]-ei[i])*(x[i]+i+1) for i in range(3))
    D=lcm((slope/P).denominator,slack.denominator)
    sc=scaled(slope/P,D)
    sc0=scaled(slack,D)
    visits=[0]*4
    def rec(t,M,N,used,overflow,peak,due,loss):
        if t==depth: return
        # Offer is fixed before choosing whether the next read misses.
        cap=tuple(N*v.numerator//v.denominator for v in w)
        offer=next((i for i in range(3) if used[i]<cap[i]),3)
        capsum=[cap[0],cap[0]+cap[1],sum(cap)]
        for hitmiss in (0,1):
            u=t+1
            m=M+hitmiss
            n=max(N,u-2*m)
            taken=list(used)
            if hitmiss:
                visits[offer]+=1
                taken[offer]+=1
            assert all(taken[i]<=cap[i] for i in range(3))
            excess=tuple(max(overflow[i],m-capsum[i]) for i in range(3))
            assert all(sum(taken[i+1:])==excess[i] for i in range(3))
            d=due+hitmiss*si[offer]
            l=loss+hitmiss*ei[offer]
            assert d<=ai*(n+2*m)
            peak1=tuple(max(peak[i],P*m-pi[i]*u) for i in range(3))
            assert all(D*(l-ti[i]*u) <= sc*peak1[i]+sc0 for i in range(3))
            rec(u,m,n,taken,excess,peak1,d,l)
    rec(0,0,0,[0]*4,[0]*3,[0]*3,0,0)
    assert sum(visits)==2**depth-1 and all(visits)
    return {"max_ticks":depth,"all_nonempty_words":2**(depth+1)-2,
            "miss_assignments_by_tier":visits,"caps_checked_per_word":3}

if __name__=="__main__":
    print(json.dumps({"envelope":corners(),"scheduling":priority()},sort_keys=True,indent=2))
