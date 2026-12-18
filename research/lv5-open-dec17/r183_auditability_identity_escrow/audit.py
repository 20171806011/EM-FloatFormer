from itertools import product,combinations
from fractions import Fraction as F
from collections import Counter
import json
W=list(product(range(2),repeat=3))
best=0
for code in product(range(2),repeat=len(W)):
    cert=0
    for a in (0,1):
        S=[w for w,b in zip(W,code) if a==b]
        cert+=len(S)*sum(len({w[i] for w in S})==1 for i in range(3))
    best=max(best,cert)
coverage=F(best,3*len(W))
assert coverage==F(1,3)
attempts=Counter()
for W0 in product(range(4),repeat=3):
    archive=tuple(v>>1 for v in W0)
    for i,z in enumerate(W0):
        opts=(archive[i]<<1,archive[i]<<1|1)
        t=opts.index(z)+1
        assert t<=2
        attempts[t]+=1
assert sum(attempts.values())==192
S=list(combinations(range(1,7),2))
wait=F(sum(max(p) for p in S),len(S))
assert wait==F(14,3)
assert 8-(8-2)*coverage==6
print(json.dumps(dict(nonlinear_encoders=2**len(W),independent_coverage=str(coverage),shared_coverage='1',
    same_prices_independent_cost=6,same_prices_shared_cost=2,exact_retry=attempts,
    randomized_scan_expected=str(wait)),indent=2))
