"""Exact rational replay of the two-projection Gaussian simulation proof kernels."""
from fractions import Fraction as F
from itertools import product
from math import isqrt


def atan_inv_box(q,n=36):
    x=F(1,q)
    xs=[(-1)**j*x**(2*j+1)/F(2*j+1) for j in range(n)]
    return sum(xs),sum(xs)+x**(2*n+1)/F(2*n+1)


def pi_box():
    a,b=atan_inv_box(5); c,d=atan_inv_box(239)
    return 16*a-4*d,16*b-4*c


def sqrt_box(x,k=10**24):
    y=x*k*k
    n=isqrt(y.numerator//y.denominator)
    return F(n,k),F(n+1,k)


def phi(t,n=96):
    # Integrate Taylor bounds for exp(-x^2/2), with signed integral remainder.
    # For t>=0 the odd partial sum is below, even next term above.
    assert t>=0 and n%2==0
    p,q=pi_box()
    a,_=sqrt_box(2*p); _,b=sqrt_box(2*q)
    s=F(0)
    power=t
    for j in range(n):
        s+=(-1)**j*power/F(2*j+1)
        power*=t*t/F(2*(j+1))
    return F(1,2)+s/b,F(1,2)+(s+power/F(2*n+1))/a


def tail_box(t):
    a,b=phi(t)
    return 1-(2*b-1)**2,1-(2*a-1)**2


def certify_gaussian_controls():
    for t,lo,hi in [(F(1),F(1,2),F(3,5)),(F(2),F(8,100),F(1,10)),
                    (F(3),F(5,1000),F(6,1000)),(F(4),F(1,10000),F(2,10000)),
                    (F(5),F(1,10**6),F(2,10**6))]:
        a,b=tail_box(t)
        assert lo<a<=b<hi
        assert b-a < F(1,10**20)
    p,q=phi(F(1,2))
    c,d=sqrt_box(F(1,2))
    e,_=phi(c); _,f=phi(d)
    assert F(382,1000)<2*p-1<2*q-1<F(384,1000)
    assert F(520,1000)<2*e-1<2*f-1<F(522,1000)
    print("rigorous pair-tail intervals at t=1,…,5; nonrepeat TV in (0.382,0.384), repeat TV in (0.520,0.522)")


def nearest_options(x,h):
    k=x//h
    r=(x-h*k)/h
    return ((k,1-r),(k+1,r))


def ceil(x):
    return -(-x//1)


def decode_one(y,h,t,m,c):
    # sigma normalized to 1. True rounded grid point is within t+h on
    # the good Gaussian box event; these checks include its boundary.
    lo=ceil((y-t-h)/h)
    hi=(y+t+h)//h
    i=lo+((c-lo)%m)
    assert i<=hi and i+m>hi
    return i*h


def exact_rational_controls():
    n=0
    for x,h,t in product([F(k,37) for k in range(-81,82)],
                         [F(1,50),F(1,7),F(2,5),F(5,3)],
                         [F(1),F(2),F(3),F(4)]):
        m=(2*t/h+2)//1+1
        assert m*h>2*(t+h)
        opts=nearest_options(x,h)
        assert sum(pr for _,pr in opts)==1
        assert sum(k*h*pr for k,pr in opts)==x
        assert sum((k*h-x)**2*pr for k,pr in opts)<=h*h/4
        for (k,pr),j in product(opts,[-1,F(-1,2),0,F(1,2),1]):
            if pr:
                assert decode_one(x+j*t,h,t,m,k%m)==k*h
                n+=1
    count=0
    for a,b,c in product([F(-7,3),F(-1,2),F(0),F(1,5),F(2,7),F(4)],
                         repeat=3):
        scores=[a*z1+(b if z1==1 else c)*z2 for z1,z2 in product([-1,1],repeat=2)]
        v=sum(s*s for s in scores)/4
        assert sum(scores)==0
        assert v==a*a+(b*b+c*c)/2
        assert sum(z*z for z in scores)/4 - (a*a+(b*b+c*c)/2)==0
        count+=1
    print(f"random-round moments/modulo and endpoints: {n} exact choices; {count} predictable score algebra panels")
    print("only rational proofs/checks, no simulated or actual RF observations")


if __name__=="__main__":
    certify_gaussian_controls()
    exact_rational_controls()
