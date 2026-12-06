#!/usr/bin/env python3
"""Exact checks of the bridge, syndrome completion, and diverted-leaf packing."""
from itertools import combinations, product
from random import Random

def bit(x,j): return (x>>j)&1

def syndrome(x,cols):
    s=0
    for j,c in enumerate(cols):
        if bit(x,j): s^=c
    return s

def recover(v, erased, wanted, cols):
    residual=wanted^syndrome(v,cols)
    solutions=[]
    for u in range(1<<len(erased)):
        w=sum(bit(u,k)<<j for k,j in enumerate(erased))
        if syndrome(w,cols)==residual: solutions.append(w)
    assert len(solutions)==1
    return v^solutions[0]

def test_code():
    rng=Random(20261206)
    counts=[0,0]
    for n in (2,3,4,5,7,8,17,33):
        for erasure_limit in (1,2):
            cols=([1]*n if erasure_limit==1 else list(range(1,n+1)))
            patterns=[p for e in range(erasure_limit+1) for p in combinations(range(n),e)]
            states=(product(range(1<<n),repeat=2) if n<=5 else
                    ((rng.randrange(1<<n),rng.randrange(1<<n)) for _ in range(60)))
            for x,y in states:
                bridge=bit(x^y,0)
                dx,dy=syndrome(x,cols),syndrome(y,cols)
                for p in patterns:
                    mask=sum(1<<j for j in p)
                    vx=recover(x&~mask,p,dx,cols)
                    vy=recover(y&~mask,p,dy,cols)
                    assert vx==x and vy==y
                    for j in range(1,n):
                        assert (bridge^bit(vy,0)^bit(vy,j))==(bit(x,0)^bit(y,j))
                        assert (bridge^bit(vx,0)^bit(vx,j))==(bit(y,0)^bit(x,j))
                        counts[erasure_limit-1]+=2
    print(f"One erasure: {counts[0]} exact query decodes.")
    print(f"Two erasures: {counts[1]} exact query decodes.")

def test_packing():
    checked=0
    for t in range(5):
        for w in range(1<<(1<<t)):
            points=[a for a in range(1<<t) if bit(w,a)]
            if any((a^b).bit_count()<3 for a,b in combinations(points,2)):
                continue
            covered=set()
            for a in points:
                ball={a}|{a^(1<<j) for j in range(t)}
                assert covered.isdisjoint(ball)
                covered|=ball
            assert len(covered)==len(points)*(t+1)<=1<<t
            for d in range(8):
                assert (d+t+1)*len(points)<=1<<(d+t)
                checked+=1
    print(f"{checked} exact small packing and diverted-leaf bounds checked.")

if __name__=='__main__':
    test_code()
    test_packing()
