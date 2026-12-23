from cmath import exp
from math import pi,sin,log
from itertools import product
from fractions import Fraction as F
import json

records=[]
for H in [1,2,8,32,128]:
    N=2*H
    J=[(sin(pi*k/N)/(pi*k/N))**2 for k in range(1,H+1)]
    assert min(J)>=4/pi**2-1e-14
    records.append(dict(H=H,alphabet=N,least_power=min(J)))
for p in [0.01,.1,.2,.5,.7,.99]:
    assert sin(pi*p)**2 <=4*p*(1-p)+1e-14

period=16
powers=[[exp(2j*pi*k*t/period) for t in range(period)] for k in range(period)]
# q_j root cancellation: the predecessor phases in a fixed successor fibre
# have exact exponents making a complete coset of equally spaced roots.
groups=0
for a,b in [(1,2),(2,4),(4,8),(1,4)]:
    q=b//a
    for u in {F(b*t,period)%1 for t in range(period)}:
        xs={F(a*t,period)%1 for t in range(period) if F(b*t,period)%1==u}
        t0=min(xs)
        assert {(x-t0)%1 for x in xs}=={F(j,q) for j in range(q)}
        groups+=1

checks=0; tight=0.; chainmax=0.
for bits in product((0,1),repeat=period):
    ns=[bits.count(0),bits.count(1)]
    if min(ns)==0:continue
    idx=[t for t in range(period) if bits[t]]
    J={}
    for k in range(1,period//2+1):
        J[k]=abs(sum(powers[k][t] for t in idx))**2/(ns[0]*ns[1])
    ps=sum(J[k] for k in range(1,period//2))
    assert abs(2*ps+J[period//2]-1)<1e-12
    chain=J[1]+J[2]+J[4]
    H=-sum((n/period)*log(n/period) for n in ns)
    assert chain<=2*H+1e-12
    tight=max(tight,ps);chainmax=max(chainmax,chain)
    checks+=1
print(json.dumps(dict(sector_examples=records,exact_preimage_cosets=groups,
    cyclic_partitions_checked=checks,max_sampled_parseval_positive=tight,
    max_sampled_dyadic_sum=chainmax,discrete_grid_period=period),indent=2))
