#!/usr/bin/env python3
"""Deterministic codec cross-check. Standard library; no lower-bound claim."""
import itertools
import json
import math
import random

L = math.log(2.0)

def encode(s, v, z, r, delta):
    h = L if delta == 0 else min(L, math.sqrt(r/(4*delta)))
    si = math.floor(s/h)
    s0 = si*h
    c = 1 + delta*math.exp(s0)
    lo, hi = -3*L, 1.0
    count = math.ceil((hi-lo)/r)
    wi = min(count-1, max(0, math.floor((z-c*v-lo)/r)))
    left, right = lo+wi*r, min(hi, lo+(wi+1)*r)
    return s0, (left+right)/2, c, (math.floor(L/h)+1)*count

def decode(s0, w, c, t, obs, delta):
    return w+c*obs+t*(c*s0-(s0+delta*math.exp(s0)))

def run():
    rows=[]
    ts=[0, 1/7, 0.5, math.sqrt(2)/2, 1]
    grid=[i/12 for i in range(13)]
    for k in (4,8,12,16,20):
        r=2.0**(-k)
        for name, delta in [('zero',0),('r2',r*r),('r/16',r/16),
                ('r',r),('16r',min(1,16*r)),('sqrt_r',math.sqrt(r)),('one',1)]:
            worst=0.0
            for x,y,z in itertools.product(grid, repeat=3):
                s,v=math.log1p(x),math.log1p(y)
                s0,w,c,n=encode(s,v,z,r,delta)
                for t in ts:
                    ans=decode(s0,w,c,t,v-t*s,delta)
                    target=z-t*(s+delta*math.exp(s))
                    worst=max(worst,abs(ans-target)/r)
            assert worst <= 1+1e-8, (k,name,worst)
            B=k+0.5*math.log2(1+delta/r)
            rows.append(dict(k=k,delta_case=name,delta=delta,
                messages=n,bits=(n-1).bit_length(),formula=B,
                bit_overhead=(n-1).bit_length()-B,max_error_over_r=worst,
                source_question_pairs=len(grid)**3*len(ts)))
    # Stable mixed difference avoids subtracting four almost equal floats.
    rng=random.Random(20261129)
    minimum_ratio=float('inf')
    for _ in range(10000):
        base=rng.random()*L/3
        u=(0.001+0.999*rng.random())*L/3
        v=(0.001+0.999*rng.random())*L/3
        delta=10**rng.uniform(-12,0)
        D=2.0**(-rng.randrange(0,50))
        dk,dl=D*u,D*v
        mixed=delta*math.exp(base)*math.expm1(dk/D)*math.expm1(dl/D)
        lower=delta*(dk/D)*(dl/D)
        assert mixed >= lower*(1-1e-12)
        minimum_ratio=min(minimum_ratio,mixed/lower)
    slopes=[]
    for k in (8,16,32,64,128,256):
        B=k+0.5*math.log2(1+2.0**(k/2))
        assert abs(B-(1.25*k+0.5*math.log2(1+2.0**(-k/2))))<1e-12
        slopes.append(dict(k=k,normalized_formula=B/(2*k)))
    return dict(scope='finite upper-code and algebra checks, not proof of converse',
        seed=20261129,rows=rows,mixed_trials=10000,
        minimum_mixed_ratio=minimum_ratio,five_eighths=slopes)

if __name__ == '__main__':
    print(json.dumps(run(),indent=2,sort_keys=True))
