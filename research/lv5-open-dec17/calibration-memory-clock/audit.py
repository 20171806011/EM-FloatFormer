from fractions import Fraction as F
from math import log,ceil,comb
import json
D=F(1,8); pm=F(1,4)-D; pp=F(1,4)+D
n=ceil(log(16)/(2*float(D*D)))
def vote(p):
    return sum(F(comb(n,k))*p**k*(1-p)**(n-k)
               for k in range(n//4+1,n+1))
rp,rm=vote(pp),vote(pm)
assert rp>=F(15,16) and rm<=F(1,16)
# Same stage product law as direct enumeration of independent disjoint bundles.
plus=F(1); minus=F(1); expect=F(0); rows=[]
for j in (3,4,5):
    k=6*(1<<j); vp=(1-rp**j)**k; vm=(1-rm**j)**k
    expect+=plus*j*n*sum((1-rp**j)**i for i in range(k))
    plus*=vp;minus*=vm
    assert vp<F(1,64) and minus>F(1,2)
    rows.append(dict(j=j,bundles=k,stage_plus_survival=float(vp),
                     cumulative_minus_survival=float(minus)))
# Finite Markov-tree formula on a nontrivial three-state kernel.
def kernel(p):
    return [[1-p,p,F(0)],[1-p,F(0),p],[p,1-p,F(0)]]
def stationary(P):
    weights=[]
    for r in range(3):
        a,b=[v for v in range(3) if v!=r]
        weights.append(P[a][r]*P[b][r]+P[a][b]*P[b][r]+P[b][a]*P[a][r])
    s=sum(weights); return [w/s for w in weights]
def reset(P,e):
    return [[(1-e)*x+(e if j==0 else 0) for j,x in enumerate(row)] for row in P]
lam=pp/pm
for e in [F(0),F(1,16),F(1,2)]:
    v,w=stationary(reset(kernel(pm),e)),stationary(reset(kernel(pp),e))
    assert all(F(1,lam**4)<=a/b<=lam**4 for a,b in zip(v,w))
print(json.dumps(dict(base_vote_rounds=n,stages=rows,expected_adverse_rounds=float(expect),
                      tree_cases=3),indent=2))
