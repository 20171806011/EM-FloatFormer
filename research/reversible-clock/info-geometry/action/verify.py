from fractions import Fraction as F
from random import Random
rng=Random(12014166)
checks=0
for _ in range(1536):
    price=F(rng.randint(0,8),9)
    g=F(rng.randint(1,12),2)**2
    rplus=F(rng.randint(3,13),3)**2
    rootg=F(0)
    from math import isqrt
    rootg=F(isqrt(g.numerator),isqrt(g.denominator))
    rootb=F(isqrt(rplus.numerator),isqrt(rplus.denominator))
    r=rplus-price
    toll=F(rng.randint(0,16),7)
    t=F(rng.randint(1,21),5)
    h=F(rng.randint(1,25),11)
    eps=F(rng.randint(0,9),20)
    assert 2*rootg*rootb <= g/t + rplus*t
    t0=rootg/rootb
    assert g/t0+rplus*t0 == 2*rootg*rootb
    assert g*h*h/(t*h)+r*t*h == h*(g/t+r*t)
    new=lambda x:x*(1+rng.choice([-1,0,1])*eps)
    old=g/t+r*t+toll
    new_cost=new(g)/t+new(r)*t+new(toll)
    assert (1-eps)*old <= new_cost <= (1+eps)*old
    checks+=1
# Hard capacity at fixed D=1. Each free minimizing time >=1 before truncating to D.
for k in (1,2,5,100,1000000):
    for n in range(1,33):
        delta=F(1,2**n)
        old=[(F(1),F(2)),(F(1,2),F(k+1))]
        new=[(F(1)+delta,F(2)),old[1]]
        val=lambda a,M:min(v for m,v in a if m<=M)
        M=F(1)
        assert val(old,M)==2 and val(new,M)==k+1
        assert val(old,M+delta)<=val(new,M)<=val(old,M-delta)
print(f"{checks} exact priced action, gauge and multiplicative fixtures, 160 sharp memory-shift checks")
