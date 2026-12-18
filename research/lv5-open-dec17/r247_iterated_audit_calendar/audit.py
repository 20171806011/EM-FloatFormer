from fractions import Fraction as F
from itertools import combinations
from functools import lru_cache
import json
T,r=6,F(1,2)
@lru_cache(None)
def opt(t,j):
    if not t:return F(0)
    if j==1:return F(t)
    return min(l+r**l*opt(t-l,j-1) for l in range(1,t+1))
def brute(j):
    m=[]
    for k in range(j):
        for cuts in combinations(range(1,T),k):
            z=(0,)+cuts+(T,)
            m.append(sum((b-a)*r**a for a,b in zip(z,z[1:])))
    return min(m)
f=[opt(T,j) for j in range(1,T+1)]
assert f==[brute(j) for j in range(1,T+1)]
s=sum(r**i for i in range(1,T+1))
print(json.dumps({"first_sums":list(map(str,f)),"unsafe_costs":[str(x-s) for x in f],
                  "stable_service":str(s)},separators=(",",":")))
