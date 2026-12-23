from collections import Counter
from itertools import product
from math import log2
import json
def ent(c):
    s=sum(c.values())
    return -sum((n/s)*log2(n/s) for n in c.values())
hh=0.; wrong=0
for mask in product((0,1),repeat=3):
    tables={m:Counter() for m in product((0,1),repeat=2)}
    for x in product((0,1),repeat=6):
        cols=(x[:3],x[3:])
        m=tuple(int(sum(a)>=2) for a in cols)
        a=tuple(cols[j][i] for i,j in enumerate(mask))
        tables[m][a]+=1
        wrong+=sum(m[1-j]!=cols[1-j][i] for i,j in enumerate(mask))
    hh+=sum(sum(r.values())/64*ent(r) for r in tables.values())
e=wrong/(8*64*3); L=hh/(8*3)
assert e==.25 and round(L,6)==.744486 and L+2*e<4/3
print(json.dumps({"late_error":e,"reset":round(L,6)},separators=(",",":")))
