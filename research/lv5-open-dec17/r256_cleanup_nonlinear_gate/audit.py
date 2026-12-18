from itertools import product,combinations
from collections import Counter
from math import log2
import json
def h(p):return -p*log2(p)-(1-p)*log2(1-p) if 0<p<1 else 0.
raw=[(int(all(a)),)+a for a in product((0,1),repeat=3)]
cnt={v:sum(sum(x*(v>>i&1) for i,x in enumerate(a))%2 for a in raw) for v in range(1,16)}
laws=Counter(cnt.values())
assert laws[1]==1 and laws[4]==7 and laws[3]+laws[5]==7
cost=[]
for b in combinations(cnt,4):
    span={0}
    for v in b: span|={u^v for u in span}
    if len(span)==16:cost.append(sum(h(cnt[v]/8) for v in b))
assert abs(min(cost)-(h(1/8)+3*h(3/8)))<1e-12
print(json.dumps({"k3_rare_forms":laws[1],"k3_fair_forms":laws[4],"k3_other_biased_forms":laws[3]+laws[5],
                  "k3_min_affine_charge":round(min(cost),6),
                  "k2_T4_G2_exact_charge":round(8+2*(3*h(1/4)-2),6)},separators=(",",":")))
