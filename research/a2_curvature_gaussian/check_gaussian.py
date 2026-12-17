#!/usr/bin/env python3
"""Seeded single-read Gaussian codec checks. No optimal-rate claim."""
import json
import math
import random
from check_numeric import L, encode, decode

def midpoint(x, lo, hi, step):
    n=math.ceil((hi-lo)/step)
    j=min(n-1,max(0,math.floor((x-lo)/step)))
    return (lo+j*step+min(hi,lo+(j+1)*step))/2,n

def run():
    rng=random.Random(20261130)
    n=16000
    samples=[(math.log1p(rng.random()),math.log1p(rng.random()),rng.random(),rng.gauss(0,1)) for _ in range(n)]
    r=2**-8
    rows=[]
    bypass_max=0.0
    identity_max=0.0
    for delta in (0,r,math.sqrt(r),1):
        for ratio in (0,1/12,1/6,1/2,2):
            sigma=ratio*r
            for t in (0,math.sqrt(2)/2,1):
                det=coeff=observed=0.0
                residual=[]
                for s,v,z,noise in samples:
                    s0,w,c,count=encode(s,v,z,r/2,delta)
                    truth=z-t*(s+delta*math.exp(s))
                    e=decode(s0,w,c,t,v-t*s,delta)-truth
                    noisy=decode(s0,w,c,t,v-t*s+sigma*noise,delta)-truth
                    identity_max=max(identity_max,abs(noisy-e-c*sigma*noise))
                    det+=e*e; coeff+=c*c; observed+=noisy*noisy
                    residual.append(noisy*noisy-e*e-c*c*sigma*sigma)
                    zq,nz=midpoint(z,0,1,r)
                    fq,nf=midpoint(s+delta*math.exp(s),delta,L+2*delta,r)
                    bypass_max=max(bypass_max,abs(zq-t*fq-truth)/r)
                expected=(det+sigma*sigma*coeff)/n
                empirical=observed/n
                mu=sum(residual)/n
                se=math.sqrt(sum((v-mu)**2 for v in residual)/(n*(n-1)))
                assert abs(empirical-expected)<=8*se+1e-15
                if ratio<=1/6:
                    assert expected<=r*r/2+1e-15
                rows.append(dict(delta=delta,noise_over_r=ratio,t=t,
                    deterministic_risk_over_epsilon=det/n/(r*r),
                    coefficient_second_moment=coeff/n,
                    conditional_risk_over_epsilon=expected/(r*r),
                    sampled_risk_over_epsilon=empirical/(r*r),
                    sampling_se_over_epsilon=se/(r*r),bits=(count-1).bit_length()))
    assert bypass_max<=1+1e-10
    assert identity_max<1e-12
    return dict(scope='constructed codec only; no minimax or real-data inference',
        seed=20261130,sources=n,r=r,rows=rows,
        direct_codec_max_error_over_r=bypass_max,
        max_noise_decomposition_error=identity_max,
        direct_codec_works_for_every_sigma=True)

if __name__=='__main__':
    print(json.dumps(run(),indent=2,sort_keys=True))
