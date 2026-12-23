from itertools import combinations,product
from math import comb,log2
import json
n,k=6,2
w=list(product((0,1),repeat=n))
checks=0
for a in w:
    for e in combinations(range(n),k):
        shells=[0]*(n+1); clean=[0]*(n+1)
        for x in w:
            d=sum(v!=u for v,u in zip(x,a))
            shells[d]+=1
            clean[d]+=all(x[i]==a[i] for i in e)
        for d in range(n+1):
            assert shells[d]==comb(n,d)
            assert clean[d]*comb(n,k)==shells[d]*comb(n-d,k)
            checks+=1
def h(p):
    return -p*log2(p)-(1-p)*log2(1-p) if 0<p<1 else 0.
delta=.25
qc=(1-delta)/2
I=lambda q: 1-h(q)
J=lambda q: h(delta)-(1-q)*h(delta/(1-q))
for q in (0,.125,qc,.5):
    assert abs(I(q)+J(q)-(delta+(1-delta)*(1-h(q/(1-delta)))))<1e-12
print(json.dumps({"shell_checks":checks,"critical_public_rate":round(I(qc),6),
                  "private_only_rate":round(J(.5),6),
                  "total_rate_at_transition":round(I(qc)+J(qc),6)},separators=(",",":")))
