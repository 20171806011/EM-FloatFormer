#!/usr/bin/env python3
"""Small independent check of the allocation and quadratic inequality (5)."""
from itertools import product,combinations
from collections import Counter
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError("Leave assertions enabled")
N=3
q=2
space=list(product(range(4),repeat=N))
cells=[x for x in space if x[0]^x[1]^x[2]==0]
assert len(cells)==16
def dist(x,y):
    return sum(u!=v for u,v in zip(x,y))
def move(x,i,a):
    return x[:i]+(x[i]^a,)+x[i+1:]
pairs=[(1<<j)|(1<<i) for j,y in enumerate(cells) for i,x in enumerate(cells[:j]) if dist(x,y)==2]
good=Counter()
tight=0
L=2*N//3-2+2*q
a0=q*q+2*(N-1)*q-(N*N//3+2*N//3-1)
for mask in range(1<<len(cells)):
    if any(mask&pair==pair for pair in pairs):continue
    S={x for i,x in enumerate(cells) if mask>>i&1}
    good[len(S)]+=1
    assert all(dist(x,y)==3 for x,y in combinations(S,2))
    seen=set()
    neg=set()
    score=0
    for x in S:
        for i in range(N):
            for a in (1,2):
                y=move(x,i,a)
                assert y not in seen
                seen.add(y)
                s={z for z in S if dist(z,y)==2}
                for z in s:
                    assert (z,y) not in neg
                    neg.add((z,y))
                w=len(s)
                assert w+1==sum(move(move(y,j,3),k,3^a) in S
                                for j in range(N) for k in range(N))
                score+=w*(L-w)
    rhs=2*N*(a0*len(S)-F(q*q*len(space),4*N))
    assert score>=rhs
    tight+=score==rhs
print('Small check: 65536 subsets; independent counts by size:',dict(sorted(good.items())))
print('All allocations and (5) passed; exact equalities:',tight)
