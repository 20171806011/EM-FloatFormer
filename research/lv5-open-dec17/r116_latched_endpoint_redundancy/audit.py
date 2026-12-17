from itertools import product
from fractions import Fraction as F
from collections import Counter
from functools import cache
from math import comb
import json
L=16
cnt=Counter({2:F(3,8),4:F(1,4),6:F(3,8)})
s1=sum(w*r/L for r,w in cnt.items())
s2=sum(w*F(r*(r-1),L*(L-1)) for r,w in cnt.items())
assert s1==F(1,4) and s2==F(1,16)
pair=[1-2*s1+s2,s1-s2,s1-s2,s2]
p=F(1,4)
def trace(h,z):
    return p**sum(y!=z for y in h)*(1-p)**sum(y==z for y in h)
for obs in product(range(2),repeat=4):
    value=sum(w*trace(obs[:2],a)*trace(obs[2:],b) for (a,b),w in zip(product(range(2),repeat=2),pair))
    iid=sum((F(1,4)**(a+b)*F(3,4)**(2-a-b))*trace(obs[:2],a)*trace(obs[2:],b)
            for a,b in product(range(2),repeat=2))
    assert value==iid
zeta=sum(w*(-1)**r for r,w in cnt.items())
assert zeta==1
def mag(s):
    f=F(3)**s
    return (f-1)/(f+1)
@cache
def dp(s,t,n):
    if n==0:return mag(s)**2*mag(t)**2
    a=(1+mag(s)/2)/2;b=(1+mag(t)/2)/2
    return max(a*dp(s+1,t,n-1)+(1-a)*dp(s-1,t,n-1),
               b*dp(s,t+1,n-1)+(1-b)*dp(s,t-1,n-1))
K=dp(0,0,6)
print(json.dumps(dict(two_link_repeat_traces=16,latch_first=str(s1),latch_double=str(s2),
                      coupled_zeta=str(zeta),iid_zeta=str(F(1,2)**16),
                      optimal_six_score_two_link_K=str(K),
                      endpoint_K_ratio=str(F(4)**16)),indent=2,sort_keys=True))
