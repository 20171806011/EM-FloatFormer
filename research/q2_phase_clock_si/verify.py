#!/usr/bin/env python3
"""Exact-rational regression of fixtures, not a proof or a hardware replay."""
from fractions import Fraction as F
from itertools import product
import json

def rates(K, eta, L, H):
    h = min(L, H)
    return h, K*h/2 + eta/h

def integral_bump(K, r, x):
    m = min(abs(x), r/K)
    return (1 if x >= 0 else -1)*(r*m - K*m*m/2)

def vel(K, r, x):
    return max(0,r-K*abs(x))

def side(K, eta, h, x):
    q = K*h/2+2*eta/h
    y = min(h,max(0,x))
    return -eta + q*x - K*y*y/2 - K*h*max(0,x-h)

def half_gap(lo, a):
    return (1/lo - 1/(lo+2*a))/2

checks = dict(oracle_models=0, common_stamp_marks=0, reciprocal_fixture=0,
              one_sided_pairs=0, local_joint_absence=0, oracle_pair_search=0)
for K, H, aperture_factor, prior_factor in product(
    (F(1,50),F(3,5),F(7,3)), (F(1,3),F(1),F(4,3)),
    (F(1,4),F(1),F(3,2),F(5,2)), (F(0),F(1,4),F(1),F(2))
):
    eta, L = K*H*H/2, H*aperture_factor
    h,r = rates(K,eta,L,H)
    lo,w = F(1,1000), prior_factor*r
    hi,a = lo+2*w, min(w,r)
    z,m = a/r,lo+a
    assert half_gap(lo,a) == a/(lo*(lo+2*a))
    assert K*h<=r and h*r-K*h*h/2==eta and (h==L or r==K*h)
    assert (m-z*vel(K,r,F(0)),m+z*vel(K,r,F(0))) == (lo,lo+2*a)
    checks["oracle_models"] += 1
    for j in range(-24,25):
        x=L*F(j,24)
        b,deriv=z*integral_bump(K,r,x),z*vel(K,r,x)
        assert abs(b)<=eta and lo<=m-deriv<=m+deriv<=hi
        checks["common_stamp_marks"]+=1
    for j in range(1,25):
        step=L*F(j,24)
        assert r<=K*step/2 + eta/step
        checks["oracle_pair_search"]+=1
    if w>r:
        d=min(w,r+eta/L)
        assert r<d and d<=w
        for h1 in [L*F(j,7) for j in range(1,8)]:
            q=K*h1/2+2*eta/h1
            assert q>=r+eta/L and half_gap(lo,d)>half_gap(lo,a)
            got=[d/q*side(K,eta,h1,t) for t in (F(0),h1)]
            assert all(abs(t)<=eta for t in got)
            for j in range(-8,9):
                x=L*F(j,8)
                ds=d/q*(q-K*min(h1,max(0,x)))
                assert lo<=lo+d-ds<=hi and lo<=lo+d+ds<=hi
            checks["one_sided_pairs"]+=1
        for h1,h2 in [(-L,L),(-L,-L/3),(L/7,L/7),(-L/20,L/3)]:
            slack=min(d,2*w-d)
            rho = min(abs(h1)/3,abs(h2)/3,slack/K,L/3)
            local = lambda x: integral_bump(K/2,K*rho/2,x+rho)-integral_bump(K/2,K*rho/2,x-rho)
            assert local(h1)==local(h2)==0 and local(0)==K*rho*rho/2>0
            assert 2*(eta+local(0))>2*eta
            for j in range(-8,9):
                x=L*F(j,8)
                ds=vel(K/2,K*rho/2,x+rho)-vel(K/2,K*rho/2,x-rho)
                assert lo<=lo+d-ds<=hi and lo<=lo+d+ds<=hi
            checks["local_joint_absence"]+=1

K,eta,L,lo = F(1,50000), F(1,100000),F(1),F(1,1000)
h,a=rates(K,eta,L,F(1))
assert (h,a,1/lo,1/(lo+2*a),half_gap(lo,a),K*L/2+2*eta/L)==(
    1,F(1,50000),1000,F(12500,13),F(250,13),F(3,100000))
checks["reciprocal_fixture"]+=1
print(json.dumps({"checks":checks,"toy_instantaneous_Hz":{"extremes":["12500/13","1000"],
       "absolute_radius":"250/13"}},indent=2,sort_keys=True))
