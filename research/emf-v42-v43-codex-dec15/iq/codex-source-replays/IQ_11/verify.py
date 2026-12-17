#!/usr/bin/env python3
"""Standalone integer certificate for the 11-bit, five-read parity obstruction.
Requires Python >= 3.9. No data, probability packages, network, or fitting.
"""
from fractions import Fraction as F
from math import comb, factorial, lcm
import sys
if not __debug__:
    raise RuntimeError("Leave assertions enabled")

n, M, q = 192, 2048, 88
D = 9*comb(n,2)
assert D == 165024
def quartic():
    nn=n*n
    total=zeros=0
    for i in range(n+1):
        for j in range(n-i+1):
            a=n-2*(i+j)
            for k in range(n-i-j+1):
                b=n-2*(j+k)
                c=n-2*(i+k)
                s=a*a+b*b
                diff=(5*s+8*c*c)*nn + 36*n*a*b*c - 27*s*c*c
                assert diff>=0
                total+=1
                zeros+=diff==0
    assert (total,zeros)==(comb(n+3,3),9)
    print('Fourier type count, equality count:',total,zeros)

def atan(v,r):
    return sum(F((-1)**i,(2*i+1)*v**(2*i+1)) for i in range(r))
# Machin + alternating series: even count gives lower, odd upper.
pi_lo=16*atan(5,20)-4*atan(239,11)
T=10**15
c_up=398942280401433
assert 2*pi_lo*c_up**2 > T**2

def log12(x):
    # 1 <= x <= 2. Geometric bound on discarded atanh terms.
    assert 1<=x<=2
    r=(x-1)/(x+1)
    h=12
    a=sum(2*r**(2*j+1)/(2*j+1) for j in range(h))
    return a,a+2*r**(2*h+1)/((2*h+1)*(1-r*r))
def log_bounds(w):
    k=w.bit_length()-1
    a,b=log12(F(2))
    z,t=log12(F(w,2**k))
    return k*a+z,k*b+t

# For x=u/R, integrate the even order N Taylor upper bound on exp(-z^2/2)
# from 0 to x, with integer Horner arithmetic and a common denominator.
R=10**5
N=100
assert N%2==0
den=[(2*k+1)*factorial(k) for k in range(N+1)]
common=lcm(*den)
base=2*R*R
coefs=[common//den[k]*base**(N-k) for k in range(N+1)]
bottom=R*common*base**N
def Qlo(u):
    assert 0<u<6*R
    acc=0
    for v in reversed(coefs):
        acc=v-u*u*acc
    assert acc>0
    z=(T//2*bottom-c_up*acc*u)//bottom
    assert 0<z<T//2
    return z
def ceil(x):
    return -(-x.numerator//x.denominator)
def h_lo(w):
    if w==0:return 0,0,0
    l,u=log_bounds(w)
    m0,m1=F(447213,100000),F(447214,100000)
    assert m0**2<20<m1**2
    a=ceil(R*(m1-l/(2*m1)))
    b=ceil(R*(m1+u/(2*m0)))
    return a,b,Qlo(a)+w*Qlo(b)

beta=F(338,10**11)
L=2*n//3-2+2*q
assert L==302
def gaussian(tab=False):
    if tab:print('w\tQ1_arg_up_1e-5\tQ2_arg_up_1e-5\th_lower_1e-15\tpoly_1e-15')
    ratios=[]
    for w in range(n):
        a,b,h=h_lo(w)
        target=T*beta*w*(L-w)
        assert target.denominator==1 and h>=target
        if tab:print(w,a,b,h,target,sep='\t')
        if w:ratios.append((F(h,T*w*(L-w)),w))
    ratio,w=min(ratios)
    if not tab:print('h(w)/(w(302-w)) certified minimum, limiting w:',ratio,w)

def conclusion():
    # g=d-1. Integrating sum g(L-g) over the two arms.
    A=q*q+2*(n-1)*q-(n*n//3 + 2*n//3 - 1)
    assert A==28945
    # Bonferroni factor after truncating each h to the proved polynomial.
    s_max=2*n*beta*(L//2)**2
    assert s_max<F(3,100)
    K=2*n*beta*(1-s_max/2)
    assert K*A<1
    # Mills upper bound at sqrt(24); exp(12) exceeds its positive partial sum.
    assert F(489,100)**2<24
    old=384*F(2,5)/F(489,100)/sum(F(12**k,factorial(k)) for k in range(50))
    assert old<F(194,10**6)
    V=F(M*q*q,4*n)
    failure=K*(A-V)/(1+K*A)
    labels=(A*F(99,100)-F(1,100)/K)*4*n/(q*q)
    leakage=F(99,100)-(V+F(1,100)/K)/A
    assert failure>F(10227,10**6) and 2066<labels<2067 and leakage>F(6375,10**6)
    print('D, branches:',D,D+1)
    print('A, V, K, Smax:',A,V,K,s_max)
    print('failure >=',failure,'floor in 1e-12 units:',int(failure*10**12))
    print('labels >=',labels,'ceiling:',ceil(labels))
    print('required parity error >=',leakage,'floor in 1e-12 units:',int(leakage*10**12))
    print('PASS: any encoder preserving the two parity bits requires >2048 labels.')

if __name__=='__main__':
    if sys.argv[1:]==['--tails']:gaussian(True)
    else:
        assert len(sys.argv)==1
        quartic()
        gaussian()
        conclusion()
