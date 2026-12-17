#!/usr/bin/env python3
"""All-drift minimax regret certificate for the ternary classification example.
Independent rational estimates of the cost integral. No noninteger comparisons.
The rough value was explored beforehand; this is not a blind experiment.
"""
from fractions import Fraction as Q
from math import isqrt
import json

D=10**20
lo=Q("0.00171225021")
hi=Q("0.00171225024")
P=65536
base=Q(1,9)
a=Q(1,18)
A=Q(1,10)
B=Q(1,6)

def sbox(z0,z1,D):
    # Input normalized e/c in [z0/D,z1/D]. Output s scaled by D**2.
    assert 0<z0<=z1<D
    low=isqrt(z0*D)
    high=isqrt(z1*D)+1
    assert 0<low<=high<D
    return (D-high)**2,(D-low)**2

def s_const(delta,D):
    z=Q(5,18)+10*delta
    floor=int(z*D)
    return sbox(floor,floor+1,D)

def s_curve(k,d,zc,D):
    # x=k/d. en = 10/9 + 10*delta - (4x+1)/sqrt(18x(2x+1)).
    w=isqrt(D*D*(4*k+d)**2//(18*k*(2*k+d)))
    return sbox(zc-w-1,zc+1-w,D)

def en_limits(x):
    # en(x) at the two delta bounds, conservative rational enclosure.
    k,d=x.numerator,x.denominator
    w=isqrt(D*D*(4*k+d)**2//(18*k*(2*k+d)))
    return Q(10,9)+10*lo-Q(w+1,D), Q(10,9)+10*hi-Q(w,D)

def excess(delta,parts):
    # Integral of [s-b]+ over 0..1. The integrand is zero past 1.
    s0=Q(2,3)-120*delta
    s1low,s1high=s_const(delta,D)
    zc=int((Q(10,9)+10*delta)*D)
    # Positions B+(1-B)j/(2*parts)=(2*parts+5*j)/(12*parts).
    mid=trap=0
    for j in range(2*parts+1):
        l,h=s_curve(2*parts+5*j,12*parts,zc,D)
        if j%2:
            mid+=max(9*l-D*D,0)
        else:
            trap+=max(9*h-D*D,0)*(1 if j in (0,2*parts) else 2)
    ll=A*(s0-base)+(B-A)*(Q(s1low,D**2)-base)
    hh=A*(s0-base)+(B-A)*(Q(s1high,D**2)-base)
    lower=ll+(1-B)*mid/(9*parts*D**2)
    upper=hh+(1-B)*trap/(18*parts*D**2)
    assert lower<upper
    return lower,upper

def outward(q,upper=False,digits=16):
    n=q.numerator*10**digits
    m=q.denominator
    k=(n+m-1)//m if upper else n//m
    return f'{k//10**digits}.'+str(k%10**digits).zfill(digits)

def report(bounds):
    return {'outward_decimal':[outward(bounds[0]),outward(bounds[1],True)],
            'fractions':list(map(str,bounds))}

if __name__=='__main__':
    assert 0<12*lo<12*hi<Q(1,45)
    assert hi<Q(1,180)
    assert Q(1,9)<Q(5,18)+10*lo<Q(5,18)+10*hi<Q(4,9)
    assert Q(4,9)+10*hi<Q(25,49)
    assert Q(2,45)+hi<Q(1,14)
    assert en_limits(Q(1))[0]>Q(4,9)
    left=Q("0.87418662")
    right=Q("0.87418665")
    assert en_limits(left)[1]<Q(4,9)<en_limits(right)[0]
    low=excess(lo,P)
    high=excess(hi,P)
    assert low[0]>a>high[1]
    p_left=left/(1+2*left)
    p_right=right/(1+2*right)
    assert Q('0.31807420')<p_left<p_right<Q('0.31807421')
    # Finite-state worst excess: p=a/(1-5*4/45)^2=9/50.
    p=Q(9,50)
    assert p*(Q(4,45)-Q(1,5)*(1-Q(5,9))**2)==Q(2,225)
    print(json.dumps({
      'drift_range':['0','1/2'],'scale_decimal_digits':20,'intervals':P,
      'regret_strict_bracket':[str(lo),str(hi)],
      'drift_at_budget_transition':report((p_left,p_right)),
      'excess_service_at_low_regret':report(low),
      'excess_service_at_high_regret':report(high),
      'binding_excess_budget':str(a),'finite_state_minimax_regret':'2/225'
    },sort_keys=True,indent=2))
