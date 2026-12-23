from itertools import product
from fractions import Fraction as F
from math import comb
import json
n=4; true=[x for x in range(1<<n) if x.bit_count()==n//2]
action=list(range(1<<n))
means=[]
for t in range(4):
    hits=[0,0]
    mean_majority_errors=0
    for tape in product(action,repeat=t):
        w=[3**(n*t-sum((y^x).bit_count() for y in tape)) for x in true]
        maj=sum(1<<j for j in range(n) if sum((y>>j)&1 for y in tape)*2>t)
        mean_majority_errors+=sum(mass*(x^maj).bit_count() for x,mass in zip(true,w))
        for D in (0,1):
            hits[D]+=max(sum(mass for x,mass in zip(true,w) if (x^g).bit_count()<=D) for g in action)
    den=len(true)*4**(n*t)
    err=sum(F(comb(t,j)*3**(t-j),4**t)*(1 if 2*j>t else F(1,2) if 2*j==t else 0) for j in range(t+1))
    assert F(mean_majority_errors,den*n)==err
    means.append(dict(t=t, posterior_ball=[str(F(q,den)) for q in hits],error_per_lane=str(err)))
assert means[0]['posterior_ball']==['1/6','1/2']
print(json.dumps(dict(exact_small_balanced=means,row_tapes=sum(2**(n*t) for t in range(4))),indent=2,sort_keys=True))
