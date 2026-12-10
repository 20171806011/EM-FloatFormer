#!/usr/bin/env python3
"""Exact integer replay: output intervals of common reports, cap, and counts.
Not a solver over adaptive policies, and not needed as a proof by enumeration.
"""
from fractions import Fraction
from collections import Counter
from itertools import product

c = Counter()
seen3 = set()
for e in (3, 6, 10, 18, 24):
    for B in range(1, e+1):
        n = (2*e)//B + 2                 # largest dimension on no-gain side
        T = e+B
        for k in range(n-1):
            cap = (k+1)*T
            if (k+1)*B <= e:
                continue                 # exception provably impossible
            for x in range(e+1, T+1):
                for y in range(max(0,2*e+1-x),x+1):
                    s = (k+1)*x+y
                    if cap < s: continue
                    assert s>(k+2)*e
                    Hx,Hy=max(0,x-e),max(0,y-e)
                    H=Hx+Hy
                    assert H<=B
                    zs=(-H,Hx-Hy,H)
                    # Compute the exact same report for three paths by interval intersection.
                    pa=((1,1),(-1,1),(-1,-1))
                    fixed=[]
                    for j,a in enumerate((x,y)):
                        centers=[p[j]*a+z for p,z in zip(pa,zs)]
                        report=max(centers)-e
                        assert all(abs(report-u)<=e for u in centers)
                        fixed.append(report)
                    assert all(-B<=z<=B for z in zs) and max(map(abs,zs))<=e
                    c['exceptional_pairs']+=1
                    seen3.add((e,B,k))
                    if k+3<=n:
                        for w in range(min(y,cap-s)+1):
                            assert w+H<=e
                            assert all(abs(p*w+z)<=e for p,z in product((-1,1),zs))
                            c['exceptional_triples']+=1
            # For a second exception, where at least two axes survive k+1 removals:
            if k+3<=n:
                for x in range(T+1):
                    for y in range(x+1):
                        if (k+2)*x+y<=cap:
                            assert x+y<=2*e
                            c['second_cap_pairs']+=1
        # Verify combinatorial spending at all neighboring endpoints at this common scale.
        for k,l in product(range(n),repeat=2):
            if (k+1)*B<=e or (l+1)*B<=e or k+l+1>n-1: continue
            assert n-(k+l+1)<=2
            assert (k+l+4)*e >= (k+l+1)*T
            c['joint_charges']+=1
        for m in (n,n+1):
            lim=Fraction(m)*(e+Fraction(B,2))+T
            assert (lim<m*T) == (m==n+1)
            c['adjacent_dimensions']+=1
        # Check both signs on largest and arbitrary signs on each smaller axis.
        for x in range(T+1):
            for y in range(min(x,2*e-x)+1):
                for p,q in product((-1,1),repeat=2):
                    z=-p*max(x-e,0)
                    assert abs(z)<=B and abs(p*x+z)<=e and abs(q*y+z)<=e
                    c['ordinary_report_sign_pairs']+=1
assert seen3 and c['exceptional_triples']
for name,count in sorted(c.items()): print(f"{name}\t{count}")
