#!/usr/bin/env python3
"""Exact finite-design replay, not physically acquired reward data."""
import json
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod
from collections import defaultdict

def one_scores(choice, x,y,p,w):
    return sum(-wi*(yi-F(1,2))/pi if a else wi*(xi-F(1,2))/(1-pi)
               for a,xi,yi,pi,wi in zip(choice,x,y,p,w))

def assignment_prob(choice,p):
    return prod(pi if a else 1-pi for a,pi in zip(choice,p))

bchecks=0
for p,w in [((F(1,8),F(1,4),F(1,3)),(F(1,6),F(1,2),F(1,3))),
            ((F(1,10),F(1,3),F(1,2),F(3,4)),(F(1,5),F(1,4),F(1,4),F(3,10)))]:
    m=len(p)
    hard=sum(wi*wi/(4*pi*(1-pi)) for wi,pi in zip(w,p))
    got=F(0)
    coins=[(c,assignment_prob(c,p)) for c in product((0,1),repeat=m)]
    assert sum(a for _,a in coins)==1
    for X in product(product((0,1),repeat=2), repeat=m):
        x,y=zip(*X)
        truth=sum(wi*(xi-yi) for xi,yi,wi in zip(x,y,w))
        s=[(one_scores(c,x,y,p,w),wt) for c,wt in coins]
        assert sum(v*wt for v,wt in s)==truth
        var=sum((v-truth)**2*wt for v,wt in s)
        assert var==hard-sum((wi*(xi-yi))**2 for wi,xi,yi in zip(w,x,y))
        got=max(got,var)
        bchecks+=1
    assert got==hard

def extend_basis(basis,row):
    a=[F(x) for x in row]
    for j in sorted(basis):
        if a[j]:
            v=a[j]
            a=[x-v*y for x,y in zip(a,basis[j])]
    for j,x in enumerate(a):
        if x:
            basis[j]=[y/x for y in a]
            break

quota={}
qchecks=0
for m in range(2,7):
    for B in range(1,m):
        nA=m-B
        masks=[sum(1<<i for i in J) for J in combinations(range(m),B)]
        all_bits=(1<<m)-1
        C=F((m*m)//4,m*(m-1))
        worst=C*(F(1,B)+F(1,nA))
        best=F(0)
        basis={}
        for x,y in product(range(1<<m),repeat=2):
            counts=defaultdict(int)
            for mask in masks:
                counts[(x&(~mask & all_bits)).bit_count(),(y&mask).bit_count()]+=1
            if len(basis)<(nA+1)*(B+1):
                extend_basis(basis,[counts[i,k] for i in range(nA+1) for k in range(B+1)])
            d=F(x.bit_count()-y.bit_count(),m)
            mean=sum((F(k,nA)-F(j,B))*c for (k,j),c in sorted(counts.items()))/len(masks)
            v=sum((F(k,nA)-F(j,B)-d)**2*c for (k,j),c in sorted(counts.items()))/len(masks)
            assert mean==d
            s_x=F(x.bit_count()*(m-x.bit_count()),m*(m-1))
            s_y=F(y.bit_count()*(m-y.bit_count()),m*(m-1))
            diff=[((x>>i)&1)-((y>>i)&1) for i in range(m)]
            sd=sum((t-d)**2 for t in diff)/(m-1)
            assert v==s_x/nA+s_y/B-sd/m and v<=worst
            best=max(best,v)
            qchecks+=1
        assert len(basis)==(nA+1)*(B+1) and best==worst
        if B==1:
            quota[str(m)]={"B":B,"unbiased_symmetric_count_system_rank":len(basis),
                       "exact_worst_risk":str(best),"matched_bernoulli_variance_ratio":str(4*C)}

def scored_law(world,choice):
    p=defaultdict(F)
    for (a,b),u in world.items():
        for Y in (-1,1):
            V=Y if (a,b)[choice] else -Y
            p[Y,V]+=u/2
    return dict(p)

u={(1,1):F(1,2),(1,0):F(1,4),(0,1):F(0),(0,0):F(1,4)}
v={(1,1):F(1,4),(1,0):F(1,2),(0,1):F(1,4),(0,0):F(0)}
assert all(scored_law(u,a)==scored_law(v,a) for a in [0,1])
N,m,B=200,40,1
q=F(B,m)
hard=F(m,4*N*N)/(q*(1-q))
quota_eg=hard*F(m,m-1)
assert hard==F(2,195)
out={"data":"finite potential outcome fixtures only","bernoulli_variance_tables":bchecks,
 "hard_quota_tables":qchecks,"hard_quota_fixtures":quota,
 "paired_ambiguity":{"same_gain":"1/4","pi_only_low":str(u[1,0]),"pi_only_high":str(v[1,0]),
                     "full_selected_reply_and_truth_identical":True},
 "sparse_budget_example":{"eligible":N,"disagreement":m,"expected_or_quota":B,
   "bernoulli_no_comparator_probability":round(float((1-q)**m),8),
   "bernoulli_worst_variance":str(hard),"quota_worst_variance":str(quota_eg)}}
print(json.dumps(out,sort_keys=True,indent=2))
