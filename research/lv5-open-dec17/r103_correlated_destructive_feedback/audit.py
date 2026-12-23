import itertools as it, json
from collections import Counter
from fractions import Fraction as F
from math import comb
k=3
def dot(a,b):return sum(x*y for x,y in zip(a,b))%2
basis=[tuple(int(i==j) for i in range(k)) for j in range(k)]
bs=list(it.product((0,1),repeat=k))
vec=basis+[v for v in bs if any(v) and v not in basis]
t=len(vec)
flips=[tuple(dot(S,v) for v in vec) for S in bs]
pairs=0
for i,j in it.combinations(range(t),2):
    cnt=Counter((y,z,y^f[i],z^f[j]) for f in flips for y,z in it.product((0,1),repeat=2))
    assert len(cnt)==16 and set(cnt.values())=={2}
    pairs+=1
bijections=0
# Given a fixed public report prefix, every tree (indexed by past flags) realizes a bijective mask.
for Y in bs:
    for tree in range(128):
        seen=[]
        for S in bs:
            j=0; e=[]
            for i in range(k):
                a=tree>>j&1
                flag=a^Y[i]^S[i]
                e.append(flag)
                j=2*j+1+flag
            seen.append(tuple(e))
        assert len(set(seen))==2**k
        bijections+=1
for Y,S in it.product(it.product((0,1),repeat=t),bs):
    flags=[Y[i]^(Y[i]^S[i]) for i in range(k)]
    assert all((Y[i]^dot(flags,vec[i]))==(Y[i]^dot(S,vec[i])) for i in range(k,t))
def acc(n,B,Q):
    return sum(F(comb(n,e),2**n)*min(1,F(Q**B,Q**e)) for e in range(n+1))
# Exhaust finite syndrome cells for three archived candidate positions over GF(7).
Q=7
for B in (0,1,2,3):
    for f in bs:
        fibers=Counter((tuple(None if e else x for x,e in zip(X,f)),
                        tuple(sum(pow(i,l,Q)*x for i,x in enumerate(X))%Q for l in range(B)))
                       for X in it.product(range(Q),repeat=k))
        assert len(fibers)==min(Q**k,Q**(k-sum(f)+B))
# Check balanced blackout masks for every report word and both roots.
d=5
blackouts=0
for Y in it.product((0,1),repeat=d):
    for S in (0,1):
        regret=[(y^(i<d//2))!=(y^S) for i,y in enumerate(Y)]
        assert sum(regret)<=3
        blackouts+=1
print(json.dumps(dict(pairwise_joint_checks=pairs,feedback_tree_bijections=bijections,
                      successes_one_symbol=[str(acc(k,1,Q)),str(acc(t,1,Q))],
                      balanced_blackout_cases=blackouts),indent=2,sort_keys=True))
