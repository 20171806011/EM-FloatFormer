from itertools import combinations,product
from fractions import Fraction as F
from collections import Counter
import json
def improve(m):
    d=Counter({0:1})
    for _ in range(m):
        nxt=Counter()
        for i,f in d.items():
            for a in (-1,0,1):nxt[i+a]+=f
        d=nxt
    return F(sum(abs(s)*f for s,f in d.items()),2*3**m)
def fixed(groups):
    return F(1,3)-sum(map(improve,groups),F())/sum(groups)
a=F(1,2)
assert fixed([2,2])==F(1,9) and a*fixed([2,2])==F(1,18) and fixed([2,1,1])==F(1,18)
assert a*fixed([4])>F(1,18)
H=list(product(range(3),repeat=4))
M=[[sum(1<<j for j,h in enumerate(H) if sum(x==y for x,y in zip(h,w))<=r) for r in range(4)] for w in H]
best=325;witness=None;n=0
for i,j,k in combinations(range(1,len(H)),3):
    val=sum(len(H)-(M[0][r]|M[i][r]|M[j][r]|M[k][r]).bit_count() for r in range(4))
    if val<best:
        best=val;witness=[H[x] for x in (0,i,j,k)]
    n+=1
assert best==27 and n==82160
coded_residual=0
for h in H:
    options=tuple(tuple(h0 for h0 in h[j:j+2]) for j in (0,2))
    for block in options:
        coded_residual+=min(sum(t==0 for t in block),sum(t==1 for t in block))
assert F(coded_residual,324)==F(1,9)
print(json.dumps(dict(no_side_q1='1/9',with_side_q1='1/18',wrong_root_q1='1/9',
    paid_q0='1/6',no_side_B3_q1='1/18',B2_q2_no_side=str(F(best,324)),
    q2_candidates=n,q2_action_vectors=witness,single_read_explicit_total=coded_residual),indent=2))
