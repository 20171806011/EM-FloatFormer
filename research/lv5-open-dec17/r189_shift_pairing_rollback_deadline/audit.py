from fractions import Fraction as F
from itertools import product,combinations
from collections import Counter
import json
n=4;b=1;rho=F(1,2);tau=4;D=5
gamma=1-F(2**b,2**n)
target=F(7,16)/gamma
time=[0,4,5]
risk=[rho**t for t in range(3)]
V=[]
for i in range(3):
    if risk[i]<=target:
        x=[F(0)]*3;x[i]=F(1);V.append(x)
for i,j in combinations(range(3),2):
    if min(risk[i],risk[j])<=target<=max(risk[i],risk[j]):
        p=(target-risk[j])/(risk[i]-risk[j])
        x=[F(0)]*3;x[i]=p;x[j]=1-p;V.append(x)
def show(x):
    return dict(plan=list(map(str,x)),tickets=str(sum(t*w for t,w in enumerate(x))),
        holding=str(sum(t*w for t,w in zip(time,x))),failure=str(gamma*sum(z*w for z,w in zip(risk,x))))
results=[]
for c in (1,2,3):
    result=min(V,key=lambda w:sum((c*t+time[t])*x for t,x in enumerate(w)))
    results.append(dict(price=c,**show(result)))
assert results[0]['holding']=='10/3' and results[2]['holding']=='4'
match=Counter((u,u^j) for u,j in product(range(2),repeat=2))
wrong=Counter((u,v) for u,v in product(range(2),repeat=2))
stable=[(u,u) for u in range(2)]
assert sum(a for a,b in stable)==1
assert match==wrong # only for this unsafe 1/2-witness fixture; stable true pair differs
wrong_stable=Counter((u,v) for u,v in product(range(2),repeat=2))
assert wrong_stable==wrong
all_guess=[(word,suffix) for word,suffix in product(range(16),range(8))]
error=F(sum(((word&1)|(suffix<<1))!=word for word,suffix in all_guess),len(all_guess))
assert error==gamma
print(json.dumps(dict(gamma=str(gamma),deadline_best_failure=str(gamma*rho**2),
 wrong_root_best_failure_if_always_stable_release=str(gamma),
 stable_resource_optima=results,match_and_wrongroot_single_marginal='1/2'),indent=2))
