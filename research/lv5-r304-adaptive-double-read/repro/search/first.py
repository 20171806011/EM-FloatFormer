#!/usr/bin/env python3
"""R304. Paired first-address theorem, with arbitrary branch-dependent signed literals."""
from fractions import Fraction as F
from activation import ql,qh,rl,rh,Bmax,Pmin
Pmax=1+qh**2+2*qh*rh**2
d=qh*(1-rl)/Pmin
s=rh*d
m00=1/Pmax-2*d
m11=ql**2/Pmax-2*s
m01=ql*rl**2/Pmax
m0,m1=F('.21'),F('.0034')
b=F('.1168')
assert m00>=m0 and m11>=m1
assert m00+m01+ql*(1-rh)/Pmax>b
assert m11+m01+ql*rl*(1-rh)/Pmax>b
# Slack in the 00 and 11 rows with one or two wrong predictions.
assert (1-rh)/Pmax-d>=m0 and (1-rh**2)/Pmax-2*d>=m0
assert ql**2*(1-rh)/Pmax-s>=m1 and ql**2*(1-rh**2)/Pmax-2*s>=m1
# Off-diagonal rows use d+s=q(1-r^2)/P and d>s.
assert ql*(1-rh)/Pmax>s
a=m0*b
c=m1*b
x=d/(1-a)
y=s/(1-a)
z=x+y
assert z<1
L0=(z**4-y**4)*(1+1/(1-z*z))/2
L1=y**4
assert L0/a+L1/c<F('.614')
if __name__=='__main__':
    print('branch activation <=',float(d),float(s))
    print('check probabilities',float(a),float(c))
    print('inflated row sum <=',float(z))
    print('maximum pair load <=',float(L0/a+L1/c))
    print('PASS. All rational checks.')
