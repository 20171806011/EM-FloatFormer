from collections import defaultdict
from fractions import Fraction as F
from itertools import product
import json

def law(q):
    return {(i,s):(q if i==s else 1-q)/2 for i,s in product(range(2),repeat=2)}
def observe(mu,q,charge,read):
    tab=defaultdict(lambda:[F(0),F(0)])
    for (i,s),m in mu.items():
        for y in range(2):
            d=charge(y); assert s+d<=2
            tab[y,read(s+d)][i]+=m*(q if i==y else 1-q)
    return dict(tab)
def posterior(tab):
    d=defaultdict(F)
    for a,b in tab.values():
        if a+b:d[b/(a+b)]+=a+b
    return sorted((str(k),str(v)) for k,v in d.items())
def risk(tab,w=1):return sum(min(w*a,b) for a,b in tab.values())
J,H,H2=map(law,(F(1,2),F(5,8),F(3,4)))
mark=lambda m:observe(m,F(2,3),lambda y:y,lambda x:int(x>=2))
unmarked=lambda m:observe(m,F(2,3),lambda y:0,lambda x:int(x>=2))
j,h,h2=map(mark,(J,H,H2))
assert j!=h and posterior(j)!=posterior(h)
assert unmarked(J)==unmarked(H)
assert [risk(j),risk(h),risk(h2)]==[F(1,3),F(1,3),F(7,24)]
assert [risk(j,3),risk(h,3)]==[F(1,2),F(23,48)]
assert h[1,1]==[F(3,48),F(10,48)]
stop=lambda m:{s:[m[i,s] for i in range(2)] for s in range(2)}
assert stop(H2)!=stop(law(F(1,4)))
assert posterior(stop(H2))==posterior(stop(law(F(1,4))))
u={(i,s):F(1,10) for i,s in product(range(2),range(5))}
v={k:p+({(0,0):1,(0,1):-1,(1,0):-1,(1,1):1}.get(k,0))*F(1,20)
   for k,p in u.items()}
assert u!=v and min(v.values())>0
sign=lambda s:tuple(int(s+d>=4) for d in range(2))
assert [sign(i) for i in range(5)]==[(0,0),(0,0),(0,0),(0,1),(1,1)]
for d in range(2):
    for i,z in product(range(2),repeat=2):
        assert sum(u[i,s] for s in range(5) if (s+d>=4)==z)==sum(v[i,s] for s in range(5) if (s+d>=4)==z)
print(json.dumps(dict(independent=posterior(j),moderate=posterior(h),
     symmetric=[str(risk(t)) for t in (j,h,h2)],asymmetric=[str(risk(t,3)) for t in (j,h)],
     settlement_relabel=posterior(stop(H2)),bin_signatures=[sign(i) for i in range(5)]),sort_keys=True))
