"""Pure Python, no third-party packages; exact finite checks, no model calls."""
from itertools import combinations
from math import comb
import json
from pathlib import Path

def masks(n, k):
    return [sum(1 << i for i in s) for s in combinations(range(n),k)]

scope_tests=0
instance_tests=0
for n in range(9):
    for d in range(n+1):
        dmask=(1<<d)-1
        for k in range(n+1):
            worlds=masks(n,k)
            # old zero and a replacement equal to 1 only on D
            classes={s&dmask for s in worlds}
            analytical=sum(comb(d,j) for j in range(max(0,k-n+d),min(k,d)+1))
            assert len(classes)==analytical
            scope_tests+=1

rows=[]
for n in range(3,7):
    # For t=2, k=3, each mask is a possible distinct pair in the patch dictionary.
    # Enumerate all such dictionaries; no assumption on graph structure.
    ps=masks(n,2)
    triple_pair_incidence=[
         sum(1<<j for j,p in enumerate(ps) if p&s==p)
         for s in masks(n,3)]
    optimum=len(ps)
    best=0
    feasible=0
    for f in range(1<<len(ps)):
        instance_tests+=1
        if all(f&t for t in triple_pair_incidence):
            feasible+=1
            if f.bit_count()<optimum:
                optimum, best = f.bit_count(),f
    assert optimum == comb(n,2)-(n*n//4)
    for k in range(1,n+1):
        ws=masks(n,k)
        assert min(f.bit_count() for f in range(1<<n) if all(f&w for w in ws)) == n-k+1
    rows.append(dict(n=n,feasible_pair_dictionaries=feasible,
                     optimum_t1_k3=n-2,optimum_t2_k3=optimum,optimum_t3_k3=comb(n,3),
                     total_pair_dictionaries=1<<len(ps)))
report = dict(quotient_parameter_triples=scope_tests,pair_dictionaries_checked=instance_tests,
              small_universe_results=rows)
print(json.dumps(report,indent=2))
