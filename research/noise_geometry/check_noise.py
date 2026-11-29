#!/usr/bin/env python3
"""Exact rounding regressions plus actual inherited physical feedback calls.
Floating Gaussian checks and Monte Carlo are diagnostics, not a probability proof.
"""
from pathlib import Path
import sys,json,math,platform
from fractions import Fraction
from decimal import Decimal,localcontext,ROUND_CEILING
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'probe_backtracking'))
import numpy as np
from check_backtracking import run,transitions
from check_two_test import World,potential

SEED=2026112903

def schedule(m,tau,delta):
    assert m>=1 and tau>0 and 0<delta<=Fraction(1,4)
    v=tau*tau
    q=max(1,-(-(128*v).numerator//(128*v).denominator))
    with localcontext() as ctx:
        ctx.prec=90
        dv=Decimal(v.numerator)/Decimal(v.denominator)
        dd=Decimal(delta.numerator)/Decimal(delta.denominator)
        L=(1/dd).ln()
        # Positive guard for decimal roundoff. This is a diagnostic implementation,
        # not a kernel-certified transcendental floor/ceiling oracle.
        x=128*dv*L/Decimal(q)+Decimal('1e-80')
        T=max(2*m,int(x.to_integral_value(rounding=ROUND_CEILING)))
        assert q*T<=384*(Decimal(m)+dv*m+dv*L)
        assert -Decimal(q*T)/(128*dv)<=-L
    assert q>=1 and Fraction(q)>=128*v and Fraction(q)<=1+128*v
    return q,T

def main():
    rng=np.random.default_rng(SEED)
    rows=[];schedule_count=0
    for m in [1,2,3,10,100]:
        for tau in [Fraction(1,10**6),Fraction(1,100),Fraction(1,10),Fraction(1,2),Fraction(1),Fraction(10),Fraction(1000)]:
            for delta in [Fraction(1,4),Fraction(1,10**6),Fraction(1,10**100)]:
                schedule(m,tau,delta);schedule_count+=1
    geometry_count=0;worst=0.
    for m in range(1,5):
        for theta in range(1<<m):
            for node in range(1,2*(1<<m)):
                for chain in (range(4) if node>=1<<m else [0]):
                    for tf in [Fraction(1,100),Fraction(1,10),Fraction(1),Fraction(3)]:
                        q,T=schedule(m,tf,Fraction(1,4));tau=float(tf)
                        state=node,chain;phi=potential(state,theta,m)
                        good=sum(p for ns,p in transitions(state,theta,m,q,tau) if potential(ns,theta,m)==phi+1)
                        bound=2*math.exp(-q/(8*tau*tau))
                        assert 1-good<=bound+2e-15
                        worst=max(worst,max(0.,1-good));geometry_count+=1
    for m,tf,delta,n in [(1,Fraction(1,100),Fraction(1,10**100),100),
                         (8,Fraction(1,20),Fraction(1,10**6),100),
                         (8,Fraction(1),Fraction(1,100),60),
                         (3,Fraction(3),Fraction(1,4),30)]:
        q,T=schedule(m,tf,delta);fail=0;calls=0
        for _ in range(n):
            theta=int(rng.integers(1<<m));world=World(m,theta,float(tf),rng)
            ans=run(world,q,T);calls+=world.calls
            fail+=not ans['reached'] or ans['guess']!=theta
        assert calls==q*T*n
        rows.append(dict(m=m,tau=str(tf),delta=str(delta),q=q,T=T,raw_calls_each=q*T,trials=n,failures=int(fail),actual_calls=calls))
    print(json.dumps(dict(status='PASS',seed=SEED,python=platform.python_version(),numpy=np.__version__,schedule_cases=schedule_count,
        all_state_checks=geometry_count,max_floating_bad_probability=worst,trials=rows,
        scope='Full physical feedback controller; all raw Gaussian calls counted. Decimal ceilings/float transition checks/Monte Carlo are reproducibility diagnostics, not the analytic proof.'),indent=2))
if __name__=='__main__':main()
