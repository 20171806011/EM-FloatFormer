#!/usr/bin/env python3
"""Independent finite report and rational budget audits, NOT a continuum proof."""
import itertools as it
from fractions import Fraction as F
from collections import defaultdict


def singleton_chains():
    total = 0
    e = 3
    for n in range(2, 8):
        for b in range(e+1):
            for amps in it.combinations_with_replacement(range(0, e+b+2), n):
                for r in range(1, n+1):
                    for chosen in it.combinations(range(n), r):
                        ds = [max(amps[i]-e, 0) for i in chosen]
                        if sum(ds)>b: continue
                        bias=-b; signs=[1]*n; centers=[]
                        for j in range(r+1):
                            centers.append(tuple(s*a+bias for s,a in zip(signs,amps)))
                            if j<r:
                                signs[chosen[j]]=-1; bias+=2*ds[j]
                        assert -b <= bias <= b
                        y=tuple(max(c)-e for c in zip(*centers))
                        assert all(all(abs(ctr-ans)<=e for ctr,ans in zip(row,y)) for row in centers)
                        total+=1
    return total


def uniform_decoding():
    cases=reports=0
    # bounded rows use the exact *real* bias-interval feasibility test,
    # evaluated over the integer transcript grid only.
    for n,b,e in [(2,1,2),(3,2,2),(4,1,2),(4,3,3)]:
        for a in range(e+1,e+b+2):
            words=list(it.product((1,-1),repeat=n))
            vals=range(-a-b-e,a+b+e+1)
            for y in it.combinations_with_replacement(vals,n):
                ok=[]
                for word in words:
                    centers=[r-s*a for r,s in zip(y,word)]
                    lo,hi=max(-b,max(centers)-e),min(b,min(centers)+e)
                    if lo<=hi: ok.append((lo,word))
                if not ok: continue
                ok.sort(); reports+=1
                assert len(ok)<=1+b//(a-e)
                marked=[]
                for (_,s),(_,v) in zip(ok,ok[1:]):
                    flipped=[i for i,(u,w) in enumerate(zip(s,v)) if u!=w]
                    assert flipped and all(s[i]==1 and v[i]==-1 for i in flipped)
                    marked.append(flipped[0])
                assert len({tuple(w[i] for i in marked) for _,w in ok})==len(ok)
            cases+=1
    return cases,reports


def heterogeneous():
    # Test the exact two-channel singleton-pair condition using the relative
    # half-bias h across worlds. Intersect the three closed integer intervals.
    pairs=cheap=0
    for e1,e2,b in it.product(range(1,6),range(1,6),range(0,8)):
        for a in range(e1+b+3):
            feasible=max(-b,-e2,a-e1)<=min(b,e2,a+e1)
            assert feasible == (a<=e1+min(b,e2))
            pairs+=1
        for g1,g2 in it.product(range(1,5),repeat=2):
            c=min(F(e1+min(b,e2),g1),F(e2+min(b,e1),g2))
            for a1,a2 in it.product(range(e1+b+2),range(e2+b+2)):
                if F(a1,g1)+F(a2,g2)>c: continue
                for s,v in it.product((1,-1),repeat=2):
                    u,w=s*a1,v*a2
                    assert max(-b,-u-e1,-w-e2)<=min(b,-u+e1,-w+e2)
                    cheap+=1
    return pairs,cheap


def two_shot(n,b):
    rows=[(n+n*b/(k+1)+k*(1+b),k) for k in range(n)]
    return min(rows)


if __name__ == "__main__":
    print("singleton-chain full common reports:",singleton_chains())
    print("uniform (pilot settings, nonempty sorted reports):",uniform_decoding())
    print("heterogeneous (edge checks, cheap signed cubes):",heterogeneous())
    for b in [F(1,10),F(1,3),F(1,2),F(2,3),F(1)]:
        first=next(n for n in range(2,80) if two_shot(n,b)[0]<n*(1+b))
        assert first==2//b+3
        print(f"b={b} first strict two-shot gain n={first}")
    c,k=two_shot(30,F(1,2)); assert (c,k)==(38,2)
    print(f"n=30 b=1/2 exact two-shot infimum {c}, k={k}, fixed 45")
