#!/usr/bin/env python3
"""Exact arithmetic for the online two-step bound. Python 3.10+, no optimization flags."""
from fractions import Fraction as F
from math import ceil
from activation import qh,rh,Pmin,Bmax

def upper_root(x,n):
    unit=10**18
    target=ceil(x*unit**n)
    lo,hi=0,4*unit
    assert 0<=target<=hi**n
    while lo+1<hi:
        j=(lo+hi)//2
        if j**n>=target: hi=j
        else:lo=j
    return F(hi,unit)

def pressure(t):
    d,n=t.numerator,t.denominator
    a=1+upper_root(rh**n,d)
    b=1+upper_root(qh**n,n-d)
    return upper_root(a**d*b**(n-d),n)

def check():
    H=F('1.1303531785')
    assert H**2<Pmin
    r0=Bmax/H
    r1=pressure(F(3,5))/H
    r2=pressure(F(1,2))/H
    assert rh**5 < (qh*rh)**3 # t*=ln r/ln(qr)>3/5
    # Use lower endpoints to check both comparisons over the whole rectangle.
    from activation import ql,rl
    assert rh**5 < (ql*rl)**3 and rl**8 > (qh*rh)**5
    assert r0<F('.998251') and r1<F('.998422') and r2<F('1.009388')
    assert r2**452 * r1**2673<1 # 452/3125=14.464%
    assert r2**157 * r0**843<1
    for t in (F(1,2),F(3,5),F(7,12),F(4,7)):
        print('t',t,'upper pressure',float(pressure(t)),'upper ratio',float(pressure(t)/H))
        if t>F(1,2):assert pressure(t)<H
    print('B upper ratio',float(r0))
    print('PASS. 14.464% general, 15.7% if all other two-step sets have size <=3.')

if __name__=='__main__':check()
