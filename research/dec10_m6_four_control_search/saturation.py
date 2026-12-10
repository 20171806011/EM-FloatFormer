#!/usr/bin/env python3
"""Audit only the 648 normalized balanced completions at one fixed mixed projection.
For the 16 direction-admissible matches, find one counterexample to the established
global saturation test (suffices; no search over all affine comparators needed).
"""
from itertools import combinations, product
from functools import reduce
from operator import xor

CTRL=(15,64,20,32)
MENU={3,6,7,9,11,12,13,14,15}
MASK=65535
def par(x):
    return x.bit_count()%2

A=[sum(par(a&(16+x))<<x for x in range(16)) for a in range(32)]
H0=H1=0
for x in range(16):
    a,b,c,s=(x>>i&1 for i in range(4))
    h=a^b; u=(a*b)^c; v=((a^b)*c)^a
    H0|=(h^(s*u))<<x
    H1|=(h^((1-s)*v))<<x
P=[((i,j),(~(ai^H0)&~(aj^H1)&MASK)) for (i,ai),(j,aj) in product(enumerate(A),repeat=2)]
P=[(ij,S) for ij,S in P if S.bit_count()>=8]
B=[[x for x in range(16) if (H0>>x&1)+2*(H1>>x&1)==i] for i in range(4)]
C=[[(1<<x)|(1<<y) for x,y in combinations(Z,2)] for Z in B]

def lift(m):
    return reduce(xor,(q for i,q in enumerate(CTRL) if m>>i&1),0)
done=0
for w in sorted(sum(U) for U in product(*C) if sum(U)%2==0):
    if any(((H0 if t&1 else 0)^(H1 if t&2 else 0)^(w if t&4 else 0)) in A for t in range(1,8)):
        continue
    F=[(H0>>x&1)+2*(H1>>x&1)+4*(w>>x&1) for x in range(16)]
    D={x^y for x,y in combinations(range(16),2) if F[x]==F[y]}
    if D-MENU:continue
    best=max((S&~(az^w)).bit_count() for (_,S),az in product(P,A))
    if best>8:continue
    assert best==8
    # Only fits constant on control fibres are considered. A single bad
    # comparator suffices to reject under the previous necessary condition.
    candidates=((i,j,k,S&~(az^w)) for ((i,j),S),(k,az) in product(P,enumerate(A)))
    witness=None
    for a,b,c,S in candidates:
        if S.bit_count()!=8:continue
        cols=[1,2,4,8,16,32,64,lift(a),lift(b),lift(c)]
        K={reduce(xor,J,0) for k in range(4) for J in combinations(cols,k)}
        for d in range(1,16):
            h=sum((1 if S>>x&1 else -1)*(1-2*par(x&d)) for x in range(16))
            if not h:continue
            q=next((q for q in range(128) if q not in K and q^lift(d) not in K),None)
            if q is not None:
                witness=(a,b,c,q,q^lift(d),8*h)
                break
        if witness:break
    print(f'{w}: directions={sorted(D)} witness={witness}')
    done+=bool(witness)
assert done==16
print('All 16 admissible balanced completions fail a saturation witness on this mixed projection.')
