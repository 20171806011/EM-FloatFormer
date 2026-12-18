from itertools import product
from fractions import Fraction as F
from collections import Counter
from math import log2
import json
w=list(product((0,1),repeat=2)); p=F(1,4)
def cond(tab):
    z=0.
    for s in range(2):
        a,b=[tab[s,x] for x in range(2)]
        if a: z-=float(a)*log2(a/(a+b))
        if b: z-=float(b)*log2(b/(a+b))
    return z
groups=Counter(); coord=set()
for f in product((0,1),repeat=4):
    one=sum(f)
    kind=("constant" if one in (0,4) else "indicator" if one in (1,3)
          else "coordinate" if any(all(a==x[i]^f[0] for x,a in zip(w,f)) for i in range(2)) else "parity")
    groups[kind]+=1
    e=F(0); L=0
    for t,pt in enumerate((1-p,p)):
        tab=[Counter((a,x[j]) for x,a in zip(w,f)) for j in (t,1-t)]
        L+=float(pt)*cond({(s,b):F(tab[0][s,b],4) for s,b in w})
        e+=pt*sum(F(min(tab[1][s,0],tab[1][s,1]),4) for s in range(2))
    assert L>=float(p) and e>=p/2 and L+2*float(e)>=1-1e-12
    if kind=="coordinate":coord.add((str(F(str(L))),str(e)))
    if kind=="indicator":assert e==F(1,4) and L>.5
print(json.dumps({"function_counts":dict(sorted(groups.items())),"direct_endpoints":sorted(coord)},separators=(",",":")))
