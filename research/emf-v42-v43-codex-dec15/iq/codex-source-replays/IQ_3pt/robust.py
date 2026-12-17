#!/usr/bin/env python3
"""H-independent version and exact ordered triple bounds."""
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path
if not __debug__:raise RuntimeError("Assertions required")
q0=run_path(str(Path(__file__).with_name('verify.py')))
A,n,h,r,rho=(q0[k]for k in ('A','n','h','r','rho'))
def raw_quantities(A,n):
    return (2*A(1,2)+(n-1)*A(1,0),3*A(0,3)+(n-1)*A(0,1),
            A(2,1),A(0,1)+A(1,0))
def display(name,z):
    print(name,'=',z,'[floor 1e-6 units:',(z*10**6)//1,']')
def test():
    V,W,U,d=raw_quantities(A,n)
    left,_=q0['test'](h,r)
    right=2*r*(V+W-3*U-h*d)-n*r*r-4*(V+3*A(1,3))
    upper=V+3*A(1,3)
    lower=(2*r*(V+W-3*U-h*d)-n*r*r-left)/4
    assert right-left==4*(lower-upper)
    assert right-left==F(1197764101961302607,8548237707529)
    assert lower>upper and right>left
    for name,val in [('v',V),('w',W),('u',U),('d',d),('LHS',left),('RHS',right),
                     ('required J lower',lower),('allowed J upper',upper),('gap in J',lower-upper),
                     ('necessary inverse density at fixed low shells',1/rho+(right-left)/h**2)]:
        display(name,val)
    assert left>2*r*(V+W-3*U-h*d)-n*r*r-4*(n//2)*V
    assert q0['test'](0,r)[0]>right
    print('PASS: pinned relaxation contradicts triple consistency.')
    print('Without the shared-slot bound or with h=0 these tests do not exclude it.')
if __name__=='__main__':test()
