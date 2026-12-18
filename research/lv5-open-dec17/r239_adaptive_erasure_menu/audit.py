from fractions import Fraction as F
from itertools import combinations, product
import json
n,k,p=4,2,F(1,3)
words=list(product((0,1),repeat=n))
profiles=[]; bins=set()
for E in combinations(range(n),k):
    for g in product((0,1),repeat=k):
        loss=tuple(F(sum(x[i]!=a for i,a in zip(E,g)),n) for x in words)
        profiles.append(loss)
        bins.add(tuple(sum(v<=t for v in loss) for t in (0,F(1,4),F(1,2))))
for g in words:
    profiles.append(tuple(p*F(sum(a!=b for a,b in zip(x,g)),n) for x in words))
best=min(sum(map(min,a,b))/len(words) for a,b in product(profiles,repeat=2))
zero=max(sum(min(v,w)==0 for v,w in zip(a,b)) for a,b in product(profiles,repeat=2))
free=sum(F(max(0,k-x.count(0)),n) for x in words)/len(words)
assert (len(profiles),bins,best,zero,free)==(40,{(4,12,16)},F(5,48),8,F(3,32))
print(json.dumps({"label_candidates":len(profiles),
                  "destructive_sublevel_sizes":list(next(iter(bins))),
                  "best_two_label_risk":str(best),"best_two_label_zero_coverage":zero,
                  "illegal_payload_aware_zero_bit_risk":str(free)},separators=(",",":")))
