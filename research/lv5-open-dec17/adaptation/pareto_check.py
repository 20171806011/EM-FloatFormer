#!/usr/bin/env python3
"""Exact rational checks of a two-cap unknown-drift theorem.
The decimal estimate was known before these bracket tests; this is not blind data.
"""
from fractions import Fraction as Q
from itertools import product
from math import isqrt, ceil, floor
import json

p,q,g,a=Q(1,8),Q(2,9),Q(1,2),Q(1,18)
r=(g-q)/(g-p)
c=g*(q-p)/(g-q)
assert (r,c)==(Q(20,27),Q(7,40))

def Froot(x):
    # Input sqrt(s), exact on 2/7 <= x <= 2/3.
    assert Q(2,7)<=x<=Q(2,3)
    return (1-x)**2/5

def rootbounds(z):
    D=10**25
    lo=isqrt(z.numerator*D*D//z.denominator)
    assert Q(lo,D)**2<=z<Q(lo+1,D)**2
    return Q(lo,D),Q(lo+1,D)

def direct_diff(s):
    x0,x1=rootbounds(s)
    y0,y1=rootbounds((3-5*s)/7)
    # D1-D2 evaluated using unsquared original weighted regret expressions.
    l1=p*Froot(x1)-Q(1,360)
    h1=p*Froot(x0)-Q(1,360)
    l2=r*p*Froot(x1)+(1-r)*g*Froot(y1)-Q(1,90)
    h2=r*p*Froot(x0)+(1-r)*g*Froot(y0)-Q(1,90)
    return l1-h2,h1-l2

def root_test():
    # First bracket the positive root in x by rational bisection.
    h=lambda x:243*x**4-252*x**3+380*x*x+224*x-256
    lo,hi=Q(1,2),Q(2,3)
    for _ in range(100):
        assert h(lo)<0<h(hi)
        mid=(lo+hi)/2
        if h(mid)<0: lo=mid
        else: hi=mid
    sL,sH=Q("0.3750504112"),Q("0.3750504113")
    eL,eH=Q("0.00097780275"),Q("0.00097780276")
    assert sL<lo*lo<hi*hi<sH
    assert eL<p*Froot(hi)-Q(1,360)<p*Froot(lo)-Q(1,360)<eH
    # Independent signs without using the quartic.
    assert direct_diff(sL)[0]>0 and direct_diff(sH)[1]<0
    return {"s_bracket":[str(sL),str(sH)],"regret_bracket":[str(eL),str(eH)],
            "crosscheck":"rational quartic and direct radicals"}

def price_certificates():
    # Enumerate all 8 encoding maps and all 16 decoder pairs at rational prices.
    tested=0
    for j in range(129):
        x=Q(2,7)+Q(j,128)*(Q(2,3)-Q(2,7))
        mu=(x/2,x/2,1-x)
        price=(1/x-1)/5
        chosen_A=price/(price+Q(1,5))
        value=price*x
        assert price*(1-chosen_A)==Q(1,5)*chosen_A==value
        assert value-price*x*x==Froot(x)
        for enc in product((0,1),repeat=3):
            for dec in product(range(4),repeat=2):
                cost=Q(0)
                for i in range(3):
                    y=dec[enc[i]]
                    if y==3: cost+=mu[i]*price
                    elif y!=i: cost+=mu[i]*(Q(1,5) if i==2 else 1)
                assert cost>=value
                tested+=1
    return tested

def phase_envelope():
    # Test all endpoint aggregates satisfying these count caps through T=33.
    # The largest admissible stage-3 count dominates both resource and loss.
    pairs=[(Q(1,2),Q(1,2)),(Q(85,142),Q(59,142)),(Q(2,3),Q(1,3))]
    tested=0
    for x,y in pairs:
        s,mid,tail=x*x,y*y,a/q
        assert 5*s+7*mid==3 and s>=tail>=mid>=a/g
        F1,F2,F3=Froot(x),Froot(y),Froot(Q(1,2))
        H=r*p*F1+(1-r)*g*F2
        assert p*s+c*mid==a*(1+c/g)
        assert p*F1+c*F2==H*(1+c/g)
        assert q*F3<=H
        if s==Q(4,9):
            assert p*F1==Q(1,360) and H==Q(11,810)
            assert H-q*F3==Q(1,405)
        if s==Q(1,4):
            assert H==Q(1,90)
        for T in range(1,34):
            for tau in range(1,T+1):
                k1=floor(p*tau)+1
                if k1>q*tau or k1>floor(p*(tau-1))+1:
                    continue
                U=ceil(c*tau)
                for v in range(T-tau+1):
                    for m in range(min(U,v)+1):
                        if T>tau+v and m!=U: continue
                        for k2 in range(min(v,floor(q*(tau+v))-k1)+1):
                            k3=min(T-tau-v,floor(q*T)-k1-k2)
                            if k3<0: continue
                            D=max(0,m-g*v,m-k2)
                            due=s*k1+mid*m+tail*k3
                            loss=F1*k1+F2*m+F3*k3
                            assert due<=a*T+2+D
                            assert loss<=H*T+2+2*D
                            tested+=1
    return tested

if __name__=="__main__":
    print(json.dumps({"brackets":root_test(),"price_tests":price_certificates(),
        "phase_count_tests":phase_envelope()},indent=2,sort_keys=True))
