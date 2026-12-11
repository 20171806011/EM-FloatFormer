#!/usr/bin/env python3
"""Independent finite-world oracle; no third-party dependencies."""
from itertools import product, combinations
from math import prod
from collections import defaultdict

def nonempty(xs):
    return [t for k in range(1,len(xs)+1) for t in combinations(xs,k)]

def run(n,h):
    ticks=tuple(range(2*h+1)); vs=tuple(range(n)); pairs=tuple((i,j) for i in vs for j in vs if i!=j)
    As=nonempty(vs); Ss=nonempty(ticks)
    # Project the oracle on every (anchor-identity set, permitted anchor values) design.
    seen=defaultdict(set); matrices=world_checks=bound_checks=0
    # For the zero-anchor restricted-deadline corollary we test all palettes on one typical A.
    seen_pal=defaultdict(set); A0=tuple(range(max(1,n-1)))
    for vals in product(range(h,2*h+1),repeat=len(pairs)):
        U=dict(zip(pairs, vals)); matrices+=1
        worlds=[x for x in product(ticks,repeat=n) if all(x[j]-x[i]<=u for (i,j),u in U.items())]
        world_checks+=len(ticks)**n
        assert all(tuple([s]*n) in worlds for s in ticks)
        # Present pair order has both strict witnesses for every distinct pair.
        for i,j in pairs:
            assert any(x[i]<x[j] for x in worlds) and any(x[j]<x[i] for x in worlds)
        vals_by={} # actual extrema, measured across feasible worlds
        for a in vs:
            for s in ticks:
                candidates=[x for x in worlds if x[a]==s]
                for b in vs:
                    values={x[b] for x in candidates}
                    l,r=min(values),max(values); vals_by[a,s,b]=(l,r); bound_checks+=1
                    assert (l,r)==(max(0,s-U.get((b,a),0)),min(2*h,s+U.get((a,b),0)))
                    # Verify the three-valued threshold interpretation directly.
                    for d in ticks:
                        raw={v<=d for v in values}
                        pred={True} if r<=d else ({False} if l>d else {False,True})
                        assert raw==pred
        for A in As:
            for S in Ss:
                prof=tuple(vals_by[a,s,b] for a in A for s in S for b in vs if a!=b)
                seen[A,S].add(prof)
        for D in nonempty(ticks)+[()]:
            prof=tuple(vals_by[a,0,b][1]<=d for a in A0 for b in vs if b!=a for d in D)
            seen_pal[D].add(prof)
    for (A,S),actual in seen.items():
        T=lambda i,j:max(h,(2*h-min(S)) if i in A else h,max(S) if j in A else h)
        assert len(actual)==prod(T(i,j)-h+1 for i,j in pairs), (n,h,A,S,len(actual))
    for D,actual in seen_pal.items():
        B=1+sum(h<=d<2*h for d in D)
        assert len(actual)==B**(len(A0)*(n-1))
    return matrices,world_checks,bound_checks,len(seen),len(seen_pal)

if __name__=="__main__":
    totals=[0]*5
    for n,h in [(2,1),(2,2),(2,3),(3,1),(3,2)]:
        r=run(n,h)
        print(f"n={n} h={h}: matrices={r[0]}, candidate worlds={r[1]}, posterior intervals={r[2]}, anchor designs={r[3]}, deadline palettes={r[4]}")
        totals=[a+b for a,b in zip(totals,r)]
    print("TOTAL",*totals)
