from fractions import Fraction as F
from collections import defaultdict
from itertools import product
from math import comb
import json

p=F(1,4);q=1-p
xs=[F(1,4),F(3,4)]
lo=F(1,8);a=F(3,8);b=F(1,2);c=F(5,8)
def law(ts,x,tag=False):
    roots=tuple(sorted(set(g for g,_ in ts)))
    d=defaultdict(F)
    for bs in product(range(2),repeat=len(roots)):
        prob=F(1)
        for z in bs:prob*=p if z else q
        seed=dict(zip(roots,bs))
        y=tuple(int(x>=t)^seed[g] for g,t in ts)
        d[(y,bs) if tag else y]+=prob
    assert sum(d.values())==1
    return dict(d)
data=[]
for name,ts,expected in [
    ("fresh",[(0,b),(1,b),(2,b)],F(5,32)),
    ("latched_adjusted",[(0,a),(0,b),(0,c)],F(1,4)),
    ("per_level_two",[(0,a),(1,b),(1,b)],F(1,4)),
    ("same_root_guard",[(0,lo),(0,b)],F(0)),
    ("different_root_guard",[(0,lo),(1,b)],F(1,4)),
]:
    u,v=[law(ts,x) for x in xs]
    err=sum((min(u.get(k,0),v.get(k,0)) for k in set(u)|set(v)),F(0))/2
    assert err==expected
    data.append(dict(menu=name,support_overlap=len(set(u)&set(v)),minimax=str(err)))
u,v=[law([(0,b)],x,tag=True) for x in xs]
assert not set(u)&set(v)
assert all(sum(z for (y,bs),z in w.items() if bs[0])==p for w in [u,v])

def comps(n):
    if n==0:yield ()
    for i in range(1,n+1):
        for s in comps(n-i):yield (i,)+s
splits=0
for n in range(1,10):
    single=q**n+p**n
    for parts in comps(n):
        prod=F(1)
        for i in parts:prod*=q**i+p**i
        assert prod>=single
        splits+=1
assert 1-q**3-p**3==F(9,16)
zeta=F(1,4); alpha=F(1,10);beta=F(1,5)
R=0
while (1-zeta)**R*(1-beta)>alpha:R+=1
r=2
while (1-q**r-p**r)**R<1-beta:r+=1
power=(1-q**r-p**r)**R
coin=(1-beta)/power
false=(1-zeta)**R*power*coin
assert R==8 and coin<=1 and false<=alpha and (1-zeta)**(R-1)*(1-beta)>alpha
print(json.dumps(dict(binary_task=data,exact_dwell_partitions=splits,pure_three_read_power="9/16",
    roots_exact_min=R,dwell_each=r,random_admit_probability=float(coin),
    power_exact=str(power*coin),false_exact=str(false)),indent=2))
