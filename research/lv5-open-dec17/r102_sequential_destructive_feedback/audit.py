from fractions import Fraction as F
from itertools import product
from math import comb
import json
t=2; Q=2; delta=F(1,4)
bits=list(product(range(2),repeat=t))
cases=[]
for y,f in product(bits,repeat=2):
    u=tuple(a^b for a,b in zip(y,f))
    w=F(1,4)*delta**sum(f)*(1-delta)**(t-sum(f))
    cases.append((y,u,w))
# All no-archive deterministic policies: first by Y1, second by Y1,Y2,previous erasure.
best=F(0)
for f,g in product(range(4),range(256)):
    score=0
    for y,u,w in cases:
        a0=f>>y[0]&1;e0=a0^u[0]
        idx=4*y[0]+2*y[1]+e0
        a1=g>>idx&1;e1=a1^u[1]
        score+=w*F(1,Q**(e0+e1))
    best=max(best,score)
assert best==F(49,64)
def scored(policy,B):
    good=0
    for y,u,w in cases:
        for x in bits:
            for fake in (bits if policy=='shuffle' else [None]):
                a=y if policy=='map' else fake if policy=='shuffle' else (0,0)
                scene=tuple(None if ai!=ui else xi for xi,ai,ui in zip(x,a,u))
                check=(sum(x)%2 if B else None)
                candidates=[z for z in bits if (not B or sum(z)%2==check)
                            and all(s is None or s==zj for s,zj in zip(scene,z))]
                good+=F(x==min(candidates),4*(4 if policy=='shuffle' else 1))*w
    return good
def law(p,B):
    return sum(F(comb(t,e))*p**e*(1-p)**(t-e)*min(1,F(Q**B,Q**e)) for e in range(t+1))
scores={k:[str(scored(k,b)) for b in (0,1)] for k in ('map','fixed','shuffle')}
for k,sc in scores.items():
    assert sc==[str(law(delta if k=='map' else F(1,2),b)) for b in (0,1)]
print(json.dumps(dict(controller_tables=1024,best_no_archive=str(best),success_by_archive_symbols=scores),indent=2,sort_keys=True))
