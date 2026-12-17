from collections import defaultdict
from fractions import Fraction as F
from itertools import product
import json
m=Q=3
states=list(product(range(m),range(Q)))
def brute(p,K,choices,fee=0):
    best=F(10)
    for actions in product(choices,repeat=K):
        for encoded in product(range(K),repeat=len(states)):
            cells=defaultdict(lambda:defaultdict(F))
            surcharge=0
            for (j,v),l in zip(states,encoded):
                a=actions[l]
                if a==m:surcharge+=fee/F(m*Q)
                for theta,w in enumerate(p):
                    if not w:continue
                    erased=None if a==m else (a+theta)%m
                    observed=tuple(('erased' if k==erased else v if k==j else 'empty') for k in range(m))
                    # Same return theta with either action, plus changed scene.
                    cells[(l,theta,observed)][v]+=w/F(m*Q)
            risk=1-sum(max(mass.values()) for mass in cells.values())+surcharge
            best=min(best,risk)
    return best
def formula(p,K,fee=None,fixed=False):
    def opt(k,premium):
        if not k:return premium
        choices=([(0,)*k] if fixed else product(range(m),repeat=k))
        return (1-F(min(k,Q),Q))*min(sum(min(p[(j-a)%m] for a in aa) if premium is None else
             min(premium,min(p[(j-a)%m] for a in aa)) for j in range(m))/m for aa in choices)
    d=opt(K,None)
    return d if fee is None else min(d,opt(K-1,fee))
results=[]
for p in [(F(0),F(1,2),F(1,2)),(F(1,2),F(1,3),F(1,6))]:
    for K in (1,2):
        for mode,options,fee in [('adaptive',range(m),None),('fixed',[0],None),('surcharge',range(m+1),F(1,20))]:
            got=brute(p,K,options,fee or 0)
            assert got==formula(p,K,fee,mode=='fixed')
            results.append([list(map(str,p)),K,mode,str(got)])
assert brute((F(0),F(1,2),F(1,2)),1,[m])==0
print(json.dumps(dict(exact_cases=results, reversible_zero_error=True),indent=2))
