#!/usr/bin/env python3
"""Exact rational CDF enclosures and downward-rounded full Gaussian recursion.
Analytic justification: FIXTURE.md. No floating CDF is used in this certificate.
"""
from fractions import Fraction as F
from math import factorial,isqrt
import json,platform,time

Q=10**15
GIVEN={
 'A':(887327153125247,887327153181302),
 'B':(12171691786396,12171691856996),
 'D':(396668227683636,396668227741044),
 'C':(940483550744294,940483550808042),
 'E':(28373408205561,28373408273816),
 'F':(431245115062256,431245115072207)}

def atan_bounds(x,n):
    s=sum(((-1)**k*x**(2*k+1)/F(2*k+1) for k in range(n)),F(0))
    nextterm=x**(2*n+1)/F(2*n+1)
    return (s,s+nextterm) if n%2==0 else (s-nextterm,s)

def pi_bounds():
    a,b=atan_bounds(F(1,5),64),atan_bounds(F(1,239),16)
    return 16*a[0]-4*b[1],16*a[1]-4*b[0]

def sqrt_bounds(lo,hi,digits=70):
    scale=10**digits
    low=isqrt(lo.numerator*scale**2//lo.denominator)
    high=isqrt(hi.numerator*scale**2//hi.denominator)+1
    assert F(low,scale)**2<=lo and hi<=F(high,scale)**2
    return F(low,scale),F(high,scale)

def phi_positive(a,factor,n=96):
    assert 0<a<=F(13,10)
    # For every k>=0: (2k+1)/((k+1)(2k+3))<=1/3.
    # Hence successive absolute integral-series terms have ratio <=a^2/2<=169/200<1.
    s=sum(((-1)**k*F(3,2)**k*a**(2*k+1)/F(factorial(k)*(2*k+1)) for k in range(n)),F(0))
    nxt=F(3,2)**n*a**(2*n+1)/F(factorial(n)*(2*n+1))
    slo,shi=(s,s+nxt) if n%2==0 else (s-nxt,s)
    assert slo>0
    return F(1,2)+factor[0]*slo,F(1,2)+factor[1]*shi

def exact_intervals():
    pi=pi_bounds();assert F(3)<pi[0]<pi[1]<F(22,7)
    factor=sqrt_bounds(F(3)/(2*pi[1]),F(3)/(2*pi[0]))
    prob={}
    for name,a in [('A',F(7,10)),('B',F(13,10)),('D',F(3,10)),('C',F(9,10)),('E',F(11,10)),('F',F(1,10))]:
        lo,hi=phi_positive(a,factor)
        if name in ['B','E','F']:lo,hi=1-hi,1-lo
        if name=='D':lo,hi=2*lo-1,2*hi-1
        L=lo.numerator*Q//lo.denominator
        U=-((-hi.numerator*Q)//hi.denominator)
        assert F(L,Q)<=lo<=hi<=F(U,Q)
        assert GIVEN[name][0]<=L<=U<=GIVEN[name][1]
        prob[name]=(L,U)
    return prob,dict(pi_lower=str(pi[0]),pi_upper=str(pi[1]),sqrt_factor_lower=str(factor[0]),sqrt_factor_upper=str(factor[1]),atan_terms=[64,16],cdf_terms=96,sqrt_grid_digits=70)

def edges(l,d,m,intervals):
    def lo(x):return intervals[x][0]
    def hi(x):return intervals[x][1]
    if d<m:
        if l==d:
            return [(l+1,d+1,lo('A')),(l,d+1,lo('B')),(max(0,l-1),max(0,d-1),Q-hi('A')-hi('B'))]
        return [(l,d-1,lo('D')),(l,d+1,Q-hi('D'))]
    name='C' if l==m else ('E' if l==m-1 else 'F')
    parent=(m-1,m-1) if l==m and d==m else (l,d-1)
    return [(l,d+1,lo(name)),(*parent,Q-hi(name))]

def propagate(m,T,intervals):
    mass={(0,0):Q};trace=[]
    for j in range(T):
        out={}
        for (l,d),w in sorted(mass.items()):
            assert 0<=l<=min(m,d)
            row=edges(l,d,m,intervals)
            assert all(0<=p<=Q for _,_,p in row) and sum(p for _,_,p in row)<=Q
            for a,b,p in row:out[a,b]=out.get((a,b),0)+w*p//Q
        mass={s:w for s,w in out.items() if w}
        trace.append(dict(round=j+1,total_lower_units=sum(mass.values()),true_leaf_lower_units=sum(w for (l,d),w in mass.items() if l==m),nonzero_states=len(mass)))
    success=sum(w for (l,d),w in mass.items() if l==m)
    return success,trace,[[l,d,w] for (l,d),w in sorted(mass.items())]

def main():
    start=time.monotonic();intervals,certificate=exact_intervals()
    success,trace,states=propagate(10,18,GIVEN)
    tighter,ttrace,tstates=propagate(10,18,intervals)
    assert success==908161559008548
    risk=2*(1-F(success,Q));assert risk<F(183677,10**6)
    prior=1-F(2*54+1,1024);assert prior==F(915,1024) and risk<prior
    print(json.dumps(dict(status='EXACT_RATIONAL_PASS',python=platform.python_version(),Q=Q,m=10,T=18,batch=3,h='3/10',g='1/10',raw_calls=54,
        supplied_envelopes=GIVEN,independently_computed_envelopes=intervals,analytic_certificate=certificate,
        supplied_lower_success_units=success,tighter_lower_success_units=tighter,
        worst_expected_patch_loss_upper=str(risk),all_preselected_same_budget_lower=str(prior),
        trace=trace,final_state_lower_units=states,
        scope='Exact Python integer/Fraction arithmetic plus the explicitly written Machin, alternating-series and Gaussian-recursion proof. No floating CDF, Monte Carlo or finite noise cutoff. Lean independently checks the supplied-envelope DP integer identity; analytic CDF and operational lifting boundaries are listed separately.',elapsed_seconds=time.monotonic()-start),indent=2))
if __name__=='__main__':main()
