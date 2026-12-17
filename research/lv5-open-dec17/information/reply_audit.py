from itertools import combinations, combinations_with_replacement
from math import comb, exp
from fractions import Fraction
import json
def C(n,j): return comb(n,j) if 0<=j<=n else 0
V=range(6)
E=[set(e) for e in combinations(V,2)]
def score(ts): return sum(any(e.isdisjoint(t) for t in ts) for e in E)
def cover(n,g,t,l):
    return Fraction(sum((-1)**(j+1)*C(l,j)*C(n-j*t,g) for j in range(1,l+1)),C(n,g))
rows=[]; swaps=0
for l in range(1,4):
    vals=[]
    for idx in combinations_with_replacement(range(len(E)),l):
        ts=[E[i] for i in idx]; v=score(ts); vals.append(v)
        U=set.union(*ts)
        for i,t in enumerate(ts):
            for p in t:
                if sum(p in w for w in ts)<2: continue
                for z in set(V)-U:
                    assert score(ts[:i]+[t-{p}|{z}]+ts[i+1:])>=v
                    swaps+=1
    assert Fraction(max(vals),len(E))==cover(6,2,2,l)
    rows.append(dict(L=l,max=max(vals),fixtures=len(vals)))
q=128
ps=[float(cover(q*(q-1),q-1,q,l)) for l in (1,2)]
assert abs(ps[0]-exp(-1))<.015
assert abs(ps[1]-(2*exp(-1)-exp(-2)))<.015
print(json.dumps(dict(rows=rows,swaps=swaps,q128=ps),sort_keys=True))
