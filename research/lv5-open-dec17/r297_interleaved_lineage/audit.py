from collections import Counter
from fractions import Fraction as Q
from itertools import product
import json
def live(g,a,b): return ((a,b)[g],a,b)
for g,mask,d in product(range(2),range(1,8),range(2)):
    def ok(w):return all(v==d for i,v in enumerate(w) if mask>>i&1)
    count=sum(ok(live(g,a,b)) for a,b in product(range(2),repeat=2))
    assert count >= (2 if mask.bit_count()==1 else 1)
def trace(records):
    a,b=records[0][0],records[1][1]
    if a==b:
        return a,b,records[0][1],records[1][0]
    return a,b,records[0][2],records[1][2]
ps=[]
for g in (0,1):
    h=Counter(trace((live(g,a,b),live(g,c,d))) for a,b,c,d in product(range(2),repeat=4))
    ps.append({k:Q(v,16) for k,v in h.items()})
q=Counter(trace(((a,)*3,(b,)*3)) for a,b in product(range(2),repeat=2))
assert all(p.get(k,0)>=Q(v,16) for p in ps for k,v in q.items())
e=sum(min(v,ps[1].get(k,0)) for k,v in ps[0].items())/2
assert e==Q(3,16)
print(json.dumps(dict(error=str(e),common_paths=len(q)),sort_keys=True))
