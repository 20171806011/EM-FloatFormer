#!/usr/bin/env python3
"""Exact rational diagnostics; not a full-source coding construction."""
from fractions import Fraction as F
from math import comb
from random import Random
import json, platform

def moment(k):
    if k%2:return F(0)
    out=1
    for j in range(1,k,2):out*=j
    return F(out)
def shift(p,mu,sig):
    out=[F(0)]*len(p)
    for n,a in enumerate(p):
        for k in range(n+1):out[k]+=a*comb(n,k)*mu**(n-k)*sig**k
    return out
def deriv(p):return [i*p[i] for i in range(1,len(p))] or [F(0)]
def ex(p):return sum((a*moment(i) for i,a in enumerate(p)),F(0))
def mul(p,q):
    out=[F(0)]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):out[i+j]+=a*b
    return out
def evalp(p,x):return sum((a*x**i for i,a in enumerate(p)),F(0))
def smooth(p,sigma):
    out=[F(0)]*len(p)
    for n,a in enumerate(p):
        for k in range(n+1):out[n-k]+=a*comb(n,k)*sigma**k*moment(k)
    return out
rng=Random(20261129)
rows=[]
for d in [0,1,2,3,4,8,16]:
    minimum=None
    for j in range(36):
        scale=[F(1,10**12),F(1),F(10**12)][j%3]
        p=[scale*F(rng.randrange(-9,10),rng.randrange(1,8)) for _ in range(d+1)]
        mu=F(rng.randrange(-7,8),10);sigma=F(1,2**[4,16,40][j%3]);T=F(rng.randrange(-12,13),7)
        R=shift(p,mu,sigma);q=smooth(p,sigma)
        assert ex(R)==evalp(q,mu)
        assert ex(deriv(R))==ex([F(0)]+R)
        assert ex(deriv(R))==sigma*evalp(deriv(q),mu)
        f=R[:];f[0]-=T
        A=ex(f);B=ex([F(0)]+f);risk=ex(mul(f,f))
        residual=f+[F(0)]*max(0,2-len(f));residual[0]-=A;residual[1]-=B
        resrisk=ex(mul(residual,residual))
        assert risk==A*A+B*B+resrisk and resrisk>=0
        minimum=resrisk if minimum is None else min(minimum,resrisk)
    rows.append({'degree':d,'cases':36,'exact_rational_identities':True,'residual_nonnegative':True})
cubics=[]
for sigma in [F(1,16),F(1,2**20)]:
    p=[F(0),-F(3,16)-3*sigma*sigma,F(0),F(1)]
    q=smooth(p,sigma)
    assert q==[F(0),-F(3,16),F(0),F(1)]
    assert evalp(deriv(q),F(-1,4))==evalp(deriv(q),F(1,4))==0
    gap=evalp(q,F(-1,4))-evalp(q,F(1,4));assert gap==F(1,16)
    cubics.append({'sigma':str(sigma),'mean_gap':str(gap),'both_endpoint_slopes':'0'})
# With N = epsilon^(-7/8), the proven N*d*epsilon product scales as
# epsilon^(1/8-alpha) for d = epsilon^(-alpha). These are exact exponents,
# not empirical estimates of an optimal degree.
scales=[{'degree_exponent':str(a),'product_exponent':str(F(1,8)-a)}
        for a in [F(0),F(1,16),F(1,8),F(1,4)]]
print(json.dumps({'status':'PASS','python':platform.python_version(),'arithmetic':'fractions.Fraction, exact rational',
    'cases':sum(x['cases'] for x in rows),'degree_cases':rows,'cubic_shortcut_counterexamples':cubics,
    'necessary_degree_scaling':scales,'scope':'Finite polynomial/Gaussian-moment diagnostics only; no new full-source upper bound, fitted slope, or degree sufficiency claim.'},indent=2))
