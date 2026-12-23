from itertools import combinations,product
from fractions import Fraction as F
import json
p=(F(1,2),F(1,4),F(1,10),F(1,16))
d,k=2,1
m=len(p)
def tail(risks,limit):
    val=0
    for x in product((0,1),repeat=len(risks)):
        if 2*d*sum(x)>limit:continue
        pr=1
        for yi,q in zip(x,risks):pr*=q if yi else 1-q
        val+=pr
    return val
def brute(cap,B):
    # 0=MAP, 1=antiMAP, 2=hedge, 3=audit; any adaptive branch ends in one assignment.
    best=0
    for a in product(range(4),repeat=m):
        if a.count(3)>cap:continue
        pars=[q if a[i]==0 else 1-q for i,q in enumerate(p) if a[i]<2]
        best=max(best,tail(pars,B-k*a.count(3)-d*a.count(2)))
    return best
def sorted_rule(cap,B):
    return max(tail(p[a+h:],B-k*a-d*h)
               for a in range(cap+1) for h in range(m-a+1))
cases=0
for cap in range(m+1):
    for B in range(2*d*m+1):
        assert brute(cap,B)==sorted_rule(cap,B)
        cases+=1
# Pair matching ambiguity: all m pair-orbit assignments uniformly.
N=4; pairs=3
unique=sum(len(set(x))==pairs for x in product(range(N), repeat=pairs))
assert F(unique,N**pairs)==F(3,8)
mean=F(3,8)*F(1,2)+F(5,8)*F(1,10)
target=3*F(3,8)+8*(mean-F(3,8)*F(1,2))
fixed=8*mean
forced=3*F(3,8)+8*F(5,8)*mean
print(json.dumps(dict(exact_policy_cases=cases,
                      example_thresholds=[str(target),str(fixed),str(forced)],
                      noiseless_identification_example=str(F(unique,N**pairs))),indent=2,sort_keys=True))
