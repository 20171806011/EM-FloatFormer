#!/usr/bin/env python3
"""Seeded finite-grid construction checks, not continuous-query evidence."""
import json, math, random, sys
rng=random.Random(2026112903)
L=math.log(2)
def F(s): return s+math.exp(s)

def encode(x,y,z,r,sigma,Q):
    s,v=math.log1p(x),math.log1p(y)
    h=min(L,math.sqrt(sigma/4))
    anchor=math.floor(s/h)
    s0=anchor*h
    c=1+math.exp(s0)
    wmin=-3*L
    iw=math.floor((z-c*v-wmin)/sigma)
    wq=wmin+(iw+.5)*sigma
    Delta=r/4
    A=math.sqrt(2*math.log(128/r**2))
    K=math.ceil((4*(sigma+r)+12*sigma*A)/Delta)
    H=K*Delta
    jz,ju=math.floor(z/Delta),math.floor(F(s)/Delta)
    return (s,v,z,s0,c,wq,jz,ju,K,H,A)

def read(enc,r,sigma,Q,p,n):
    s,v,z,s0,c,wq,jz,ju,K,H,A=enc
    t=p/Q
    obs=v-t*s+sigma*n
    B=wq+c*obs+t*(c*s0-F(s0))
    R=(Q*(jz%K)-p*(ju%(Q*K)))%(Q*K)
    numerator=Q*jz-p*ju
    assert (numerator-R)%(Q*K)==0
    origin=(r/4/Q)*R
    index=round((B-origin)/H)
    q=origin+index*H
    true_index=(numerator-R)//(Q*K)
    if abs(n)<=A:
        assert index==true_index
    out=min(1,max(-F(L),q))
    err=out-(z-t*F(s))
    if abs(n)<=A:
        assert abs(err)<=r/2+2e-14
    return err

rows=[]
for k in (12,20,28):
    r=2.0**(-k);sigma=math.sqrt(r)
    for Q in (1,3,16):
        mse=[0.0]*(Q+1)
        N=1200
        for _ in range(N):
            enc=encode(rng.random(),rng.random(),rng.random(),r,sigma,Q)
            for p in range(Q+1):
                e=read(enc,r,sigma,Q,p,rng.gauss(0,1))
                mse[p]+=e*e/N
        # Exercise all source corners, both signs of the guard, and every query.
        boundary_checks=0
        for x in (0,1):
            for y in (0,1):
                for z in (0,1):
                    enc=encode(x,y,z,r,sigma,Q)
                    for p in range(Q+1):
                        for n in (-enc[-1],0,enc[-1]):
                            read(enc,r,sigma,Q,p,n)
                            boundary_checks+=1
        h=min(L,math.sqrt(sigma/4))
        nc=(math.floor(L/h)+1)*(math.floor((1+3*L)/sigma)+1)
        K=enc[-3]
        assert max(mse)<r*r
        rows.append(dict(r=r,sigma=sigma,Q=Q,
            sample_states=N,query_count=Q+1,boundary_checks=boundary_checks,
            K=K,residue_pair_count=Q*K*K,
            cache_bits_bound=math.ceil(math.log2(nc*Q*K*K)),
            max_empirical_mse_over_r2=max(mse)/r**2,
            analytic_risk_bound_over_r2=.5))
print(json.dumps(dict(python=sys.version,seed=2026112903,rows=rows,
                     scope='finite rational-grid implementation only; not a continuum proof'),indent=2))
