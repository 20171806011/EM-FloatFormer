"""Exact rational validation of single-fiber worst priors and the many-fiber gap."""
from fractions import Fraction as F
from itertools import combinations
from random import Random
import json

def normalize(a):
    s=sum(a)
    return tuple(F(x,s) for x in a)

def tv(a,b):
    return sum(abs(x-y) for x,y in zip(a,b))/2

def pair_cost(a,b,fiber):
    p,q=[[r[j] for j in fiber] for r in (a,b)]
    m,n=sum(p),sum(q)
    if not m or not n:
        return F(0),None
    return m*n/(m+n)*tv(normalize(p),normalize(q)), n/(m+n)

def risk_gap(K,prior,target,fibers):
    a=[sum(prior[i]*r[j] for i,r in enumerate(K) if target[i]) for j in range(len(K[0]))]
    b=[sum(prior[i]*r[j] for i,r in enumerate(K) if not target[i]) for j in range(len(K[0]))]
    return sum(min(sum(a[j] for j in f),sum(b[j] for j in f))-sum(min(a[j],b[j]) for j in f)
               for f in fibers)

def run():
    rng=Random(62026);checked=0;witnesses=0
    for _ in range(30):
        K=[]
        for i in range(4):
            x=[rng.randrange(6) for j in range(6)]
            x[i]+=1
            K.append(normalize(x))
        fiber=list(range(rng.randrange(2,7)))
        for mask in range(1,15):
            target=[bool(mask&(1<<i)) for i in range(4)]
            pairs=[(i,j) for i,j in combinations(range(4),2) if target[i]!=target[j]]
            vals=[(pair_cost(K[i],K[j],fiber),i,j) for i,j in pairs]
            (limit,p),i,j=max(vals,key=lambda v:v[0][0])
            if p is not None:
                prior=[F(0)]*4
                prior[i]=p;prior[j]=1-p
                assert risk_gap(K,prior,target,[fiber])==limit
                witnesses+=1
            for _ in range(25):
                w=[rng.randrange(7) for i in range(4)]
                w[0]+=1
                assert 0<=risk_gap(K,normalize(w),target,[fiber])<=limit
                checked+=1
    examples={}
    for k in (2,4,8,16,32):
        K=[tuple(F(int(j==2*i)) for j in range(2*k)) for i in range(k)]
        K.append(tuple(F(j%2,k) for j in range(2*k)))
        target=[False]*k+[True]
        f=[(2*i,2*i+1) for i in range(k)]
        worst=max(sum(pair_cost(K[i],K[k],z)[0] for z in f) for i in range(k))
        pair=[F(0)]*(k+1);pair[0]=F(1,k+1);pair[k]=1-pair[0]
        mixture=[F(1,2*k)]*k+[F(1,2)]
        large=risk_gap(K,mixture,target,f)
        assert large==F(1,2) and risk_gap(K,pair,target,f)==worst==F(1,k+1)
        examples[k]={"pair_limit":str(worst),"mixed_regret":str(large),"mixed_to_pair_ratio":str(large/worst)}
    return dict(exact_gap_checks=checked,exact_optimum_prior_witnesses=witnesses,examples=examples)

if __name__=="__main__":
    print(json.dumps(run(),sort_keys=True,indent=2))
