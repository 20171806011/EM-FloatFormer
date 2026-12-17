#!/usr/bin/env python3
"""Exploratory numerical instantiation of Section 7, not pre-registered."""
import json
from math import log2
from audit import rate
def row(k,m,r,n):
    eps=.125
    def h(t):
        return 1-rate(min(t,1-t))
    def f(q):
        return h(2*q)+2*q*log2(k-2)
    a,b=0.,(k-2)/(2*(k-1))
    for _ in range(100):
        c=(a+b)/2
        if f(c)<log2(m):a=c
        else:b=c
    q=(a+b)/2
    HA=1+log2(m)/2
    HB=.5-(.5-q)*log2(.5-q)-q*log2(q/(k-2))
    assert abs(HA-HB)<1e-10 and q/2<eps
    assert max(.5,.5-q,q/(k-2))==max(.5,.5/m)==.5
    lower=n*m/(r+1)*rate(2*eps)
    upper=n*(1+(r==0))+(k-1).bit_length()
    return dict(k=k,m=m,n=n,r=r,q=q,q_half=q/2,
        world_MI_A=log2(k)-HA,world_MI_B=log2(k)-HB,
        map_success=.5,A_lower_bits=lower,B_upper_bits=upper,
        certified_ratio_lower=lower/upper)
if __name__=="__main__":
    print(json.dumps([row(1<<24,1<<10,r,4096) for r in (0,1,3,7)],indent=2))

