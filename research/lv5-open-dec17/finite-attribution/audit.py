from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import product
import json

def oracle(rows,key):
    counts=defaultdict(Counter)
    for row in rows:
        counts[tuple(row[i] for i in key)][row[3]]+=1
    return F(sum(max(v.values()) for v in counts.values()),len(rows))
def score(rows):
    raw=oracle(rows,(0,1))
    sealed=oracle(rows,(1,2))
    native=F(sum(y==h for _,_,_,y,h in rows),len(rows))
    return [raw,sealed,native,raw-sealed,sealed-native]
report=[]
for i in (0,1):
    rows=[(r,q,r[i],r[q],0) for r in product(range(2),repeat=2) for q in range(2)]
    all_scores=score(rows)
    assert all_scores==[1,F(3,4),F(1,2),F(1,4),F(1,4)]
    target0=score([z for z in rows if z[1]==0])
    assert target0[3:]==([0,F(1,2)] if i==0 else [F(1,2),0])
    report.append(dict(i=i,aggregate=list(map(str,all_scores)),q0=list(map(str,target0))))
def observed(native):
    return [(c,c,c,native(c,c)) for c in (0,1)]  # truth,c,e,H
use=lambda c,e:e
bypass=lambda c,e:c
assert observed(use)==observed(bypass)
assert all(use(c,1-c)!=bypass(c,1-c) for c in (0,1))
xor=tuple(s^q for s,q in product(range(2),repeat=2))
bad_witnesses=0
for i in range(4):
    observed_indices=[j for j in range(4) if j!=i]
    alternatives=[tab for tab in product(range(2),repeat=4)
                  if all(tab[j]==xor[j] for j in observed_indices)]
    assert len(alternatives)==2 and xor in alternatives
    assert any(tab[i]!=xor[i] for tab in alternatives)
    bad_witnesses+=1
cycle=[(i,(i+1)%5) for i in range(5)]
colorings=[]
for k in [1,2,3]:
    colorings.append(sum(all(c[u]!=c[v] for u,v in cycle)
                         for c in product(range(k),repeat=5)))
assert colorings==[0,0,30]
print(json.dumps(dict(scores=report,passive_trace_atoms=2,transplant_disagreements=2,
  factorial_omission_witnesses=bad_witnesses,cycle_colourings=colorings),indent=2))
