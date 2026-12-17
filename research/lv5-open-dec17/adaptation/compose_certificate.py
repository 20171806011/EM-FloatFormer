#!/usr/bin/env python3
"""Exact arithmetic checks for the calibration-to-continuation contract.
No replay simulator or optimization package is imported.
"""
from fractions import Fraction as Q
from itertools import product, combinations
from math import isqrt
import json

a = Q(1,20)
gamma = Q(1,2)
baseline = a/gamma
x = (Q(13,150),Q(26,125),Q(13,25))
p = tuple(y/(1+2*y) for y in x)
w = tuple(y-z for y,z in zip(x,(0,)+x))
s = (Q(4,9),Q(1,4),Q(1,9))
e = (Q(1,45),Q(1,20),Q(4,45))
L = (Q(1,10),Q(1,5),Q(2,5))
d = tuple(sum(w[i]*e[i] for i in range(j+1)) for j in range(3))
J = tuple(v/(1+2*y) for v,y in zip(d,x))
cost_coarse = Q(1,1000)
cost_full = Q(1,25)
cost_silent = Q(1,100)
unit_cost_warm = Q(9,10)
SCALE = 10**12

def inverse_box(v):
    assert Q(1,45) <= v <= Q(5,49)
    q = 5*v*SCALE**2
    r = isqrt(q.numerator//q.denominator)
    return Q((SCALE-r-1)**2,SCALE**2),Q((SCALE-r)**2,SCALE**2)

def area_of_face(indices, hourly=baseline):
    used=loss=0
    lower=upper=0
    slopes=[]
    for j in indices:
        dx,dv=x[j]-used,d[j]-loss
        ec=dv/dx
        slopes.append(ec)
        l,h=inverse_box(ec)
        lower+=dx*max(l-hourly,0)
        upper+=dx*max(h-hourly,0)
        used,loss=x[j],d[j]
    assert all(u<=v for u,v in zip(slopes,slopes[1:]))
    assert all(v < Q(1,7) for v in slopes)
    return lower,upper

def F(s):
    """Exact plug-in when sqrt(service) is rational."""
    rn=isqrt(s.numerator)
    rd=isqrt(s.denominator)
    assert rn*rn==s.numerator and rd*rd==s.denominator
    return (1-Q(rn,rd))**2/5

def separator():
    ordinary_cost = (Q(1),Q(1),Q(1,5))
    codes = list(product(product(range(2),repeat=3),product(range(4),repeat=2)))
    A = tuple(1/l-(1/L[i+1] if i+1<len(L) else 0) for i,l in enumerate(L))
    for j in range(3):
        prior = ((Q(1,3),Q(1,4),Q(1,6))[j],)*2
        prior = prior + (1-sum(prior),)
        want = e[j]+L[j]*s[j]
        for price in L[j:]:
            minrisk=min(sum(prior[k]*(price if dec[enc[k]]==3 else
                                     ordinary_cost[k]*int(dec[enc[k]]!=k))
                            for k in range(3)) for enc,dec in codes)
            assert minrisk==want
    cost0=sum(w[i]*s[i] for i in range(3))-(a+baseline*x[-1])
    cost1=sum(A[j]*(sum(w[i]*L[i]*s[i] for i in range(j+1))-
                     L[j]*(a-cost_full+baseline*x[j])) for j in range(3))
    assert A==(Q(5),Q(5,2),Q(5,2))
    assert cost0==Q(41,27000) and cost1==Q(1133,67500)
    return dict(dual_cost_codes=len(codes),weights=list(map(str,A)),
        skip_weighted_defect=str(cost0),full_weighted_defect=str(cost1))

def verify():
    all_faces={}
    for size in (1,2,3):
        for shape in combinations(range(3),size):
            l,h=area_of_face(shape)
            all_faces['+'.join(map(lambda j: str(j+1),shape))]=(str(l),str(h))
            assert (h<a-cost_coarse if size<=2 else l>a)
    assert area_of_face((1,))[0]>a-cost_full
    required=sum(w[i]*(s[i]-baseline) for i in range(3))
    assert required==Q(1391,27000)
    assert a-cost_coarse==Q(49,1000)
    high=Q(2,125)
    assert area_of_face((0,))[1] < a-high < area_of_face((1,))[0]
    assert area_of_face((0,))[1] < a-cost_coarse and area_of_face((1,))[1] < a-cost_coarse
    # A simple rational service for singleton 3.
    rate=Q(21,50)**2
    assert F(rate)*x[2] < d[2]
    assert rate*x[2] <= a-cost_coarse+baseline*x[2]
    # Noninformative hardware setup lowers repeat-read cost, exactly tested
    # in physical units. A 10% discount is not enough; 20% is enough.
    expensive=unit_cost_warm
    cheap=Q(4,5)
    assert area_of_face((0,1,2),baseline/expensive)[0]>(a-cost_silent)/expensive
    assert area_of_face((0,1,2),baseline/cheap)[1]<(a-cost_silent)/cheap
    return dict(x=list(map(str,x)),p=list(map(str,p)),d=list(map(str,d)),
                J=list(map(str,J)),initial_slack_intervals=all_faces,
                all_worlds_exact=str(required),min_retained_tags=2,
                same_cost_marginals=["high in world 1 passes", "high in world 2 fails"],
                repeat_read_cost_noninformative=['9/10 fails','4/5 passes'],
                **separator())

if __name__=='__main__':
    print(json.dumps(verify(),sort_keys=True,indent=2))
