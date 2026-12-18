from fractions import Fraction as F
from itertools import product
from math import comb
import json
p0,p1=F(1,4),F(3,4)
def mass(t,k,p):return comb(t,k)*p**k*(1-p)**(t-k)
def roc(t):
    return [(sum((mass(t,k,p0) for k in range(j)),F()),sum((mass(t,k,p1) for k in range(j)),F())) for j in range(t+2)]
R=[roc(t) for t in range(3)]
assert all(u>=F(7,15)*r-F(t,10) for t in range(3) for r,u in R[t])
w=[F(1,20),F(3,20),F(4,5)]
r=sum(x*R[t][int(t>0)][0] for t,x in enumerate(w))
u=sum(x*R[t][int(t>0)][1] for t,x in enumerate(w))
c=sum(t*x for t,x in enumerate(w))
assert (r,u,c)==(F(9,16),F(7,80),F(7,4))
def tape(z,p):
    return (p if z[0] else 1-p)*(p if z[1] else 1-p)
T=list(product((0,1),repeat=2))
least=min(tape(z,p1)/tape(z,p0) for z in T)
accepted=lambda z:not any(z)
ad_r=sum(tape(z,p0) for z in T if accepted(z))
ad_u=sum(tape(z,p1) for z in T if accepted(z))
ad_c=sum(tape(z,p0)*(1+(z[0]==0)) for z in T)
assert (least,ad_r,ad_u,ad_c)==(F(1,9),F(9,16),F(1,16),F(7,4))
gamma=F(7,8)
print(json.dumps(dict(roc=[[list(map(str,x)) for x in z] for z in R],
 stable_release=str(r),stable_expected_pairs=str(c),fixed_mixture=list(map(str,w)),
 unsafe_release_fixed=str(u),unsafe_release_adaptive=str(ad_u),complete_tape_min_LR=str(least),
 physical_like_fair_single_flag='1/2',rollback_fixed=str(u*gamma),rollback_adaptive=str(ad_u*gamma)),indent=2))
