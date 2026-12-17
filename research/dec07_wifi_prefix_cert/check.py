#!/usr/bin/env python3
"""Compare vector code with every five-ID case, using direct completions."""
from itertools import combinations
import numpy as np
from certify import lower

n=5
bits=list(range(1<<n))
size=int.bit_count
sizes=np.array([size(a) for a in bits])
count=0
for p in bits:
    tail=[1<<j for j in range(n) if not p & (1<<j)]
    b0=np.array([size(b&p) for b in bits])
    for m in range(len(tail)+1):
        k=size(p)+m
        if not k: continue
        possible=[p+sum(v) for v in combinations(tail,m)]
        overlap=np.array([[size(b&t) for b in bits] for t in possible])
        for i,a in enumerate(bits):
            ab=np.array([size(a&b&~p) for b in bits])
            floor=lower(k,sizes[i],sizes,b0[i],b0,ab,len(tail),m)
            exact=(k+sizes)*overlap[:,i,None]-(k+sizes[i])*overlap
            assert np.array_equal(floor,exact.min(axis=0))
            count+=len(bits)
assert count==113664, count
print(count,'exact five-ID vector minima')
