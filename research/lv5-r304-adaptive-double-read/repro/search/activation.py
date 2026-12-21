#!/usr/bin/env python3
"""R304. Exact elementary checks for positive conjunctions, no reciprocal reading."""
from fractions import Fraction as F
ql,qh=F('.452635694306432'),F('.452635694308432')
rl,rh=F('.283617917258245'),F('.283617917258445')
Bmin,Bmax=1+ql*rl,1+qh*rh
Pmin=1+ql**2+2*ql*rl**2
p=qh*(1-rl)/Bmin
v=qh*rh/Bmin
assert (p+v)**2<ql*(1-rh)/Bmax
ratio=(1+p**4/4)**2*Bmax**2/Pmin
assert ratio<F('0.999953')**2
if __name__=='__main__':
    print('activation <=',float(p),'forced one <=',float(v))
    print('two or more new vertices success <=',float((p+v)**2))
    print('cycle increment <=',float(p**4/4))
    print('squared ratio <=',float(ratio),'PASS < (0.999953)^2')
