from itertools import product, combinations
from collections import defaultdict
from fractions import Fraction as F
import json
p=F(1,4)
def law(edges,s,t,gauge,mode):
    nv=1+max(max(u,v) for u,v in edges)
    out=defaultdict(int)
    for U in product((0,1),repeat=nv):
        for N in product((0,1),repeat=len(edges)):
            Y=tuple((U[u]^U[v]^gauge[u]^gauge[v]^z if mode!='reset' else z)
                    for (u,v),z in zip(edges,N))
            out[(Y,U[s]^U[t])]+=(3**(len(edges)-sum(N)) if mode!='reset' else 1)
    den=sum(out.values())
    return {z:F(v,den) for z,v in out.items()}
def marg(D,subset,truth=True):
    o=defaultdict(F)
    for (Y,B),v in D.items():o[(tuple(Y[i] for i in subset), B if truth else None)]+=v
    return o
E=[(0,1),(1,2),(2,3),(0,4),(4,5),(5,0)]
plus=law(E,0,3,(0,)*6,'root')
minus=law(E,0,3,(0,0,0,1,0,0),'root')
reset=law(E,0,3,(0,)*6,'reset')
assert marg(plus,range(6),False)==marg(minus,range(6),False)
check=0
for k in range(4):
    for S in combinations(range(6),k):
        assert (marg(plus,S)==marg(minus,S))==(S!=(0,1,2))
        assert (marg(plus,S,False)==marg(reset,S,False))==(S!=(3,4,5))
        check+=1
def par(D,S,truth):
    return sum(v for (Y,B),v in D.items() if (sum(Y[i] for i in S)+(B if truth else 0))%2==0)
rates=[par(plus,[3,4,5],False),par(reset,[3,4,5],False),
       par(plus,range(3),True),par(minus,range(3),True)]
assert rates==[F(9,16),F(1,2),F(9,16),F(7,16)]
# Exact completeness for <=d adaptive trees follows from matching cylinder marginals;
# verify posterior-law likelihood ratios for every observed path/endpoint tuple.
P=marg(plus,range(3)); M=marg(minus,range(3))
assert set(P[z]/M[z] for z in P)=={F(9,7),F(7,9)}
print(json.dumps(dict(adaptive_relevant_marginal_masks=check,
                      cycle_and_endpoint_even_rates=list(map(str,rates)),
                      shortest_path_likelihood_ratios=sorted({str(P[z]/M[z]) for z in P})),indent=2,sort_keys=True))
