from collections import Counter
from itertools import combinations,product
import json
h=[]
for w in range(3):
    tally=[0]*4
    for x,u,v,z,r in product(range(2),repeat=5):
        record=(u,x,z) if w==0 else (u,v,z if w==1 else x^u^v)
        for a,b in product(range(2),repeat=2):
            tally[2*a+b]+=int((record[a if b else 0]^r)==(x^r))
    h.append(tally)
for x in range(2):
    for m in range(3):
        for s in combinations(range(3),m):
            erased=Counter(tuple(y[i] for i in s) for y in product(range(2),repeat=3))
            distributed=Counter(tuple(y[i] for i in s) for y in product(range(2),repeat=3) if sum(y)%2==x)
            assert all(erased[k]==2*v for k,v in distributed.items())
            assert set(erased)==set(distributed)
assert h==[[16,16,16,32],[16,16,16,16],[16,16,16,16]]
print(json.dumps(h))
