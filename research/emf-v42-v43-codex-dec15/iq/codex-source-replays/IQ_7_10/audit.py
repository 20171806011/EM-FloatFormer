#!/usr/bin/env python3
"""Independent finite check of two QPSK converses. Python >=3.9, stdlib only.
No files, model or network. The analytic reductions are in proof.zh.md.
The four Gaussian tail bounds use exact rationals, no floating point.
"""
from fractions import Fraction as F
from math import comb, factorial
from itertools import combinations

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
n, M, D = 384, 128, 9*comb(192, 2)
assert D == 165024

# Machin identity. Even number of alternating terms gives a lower bound.
def atan_inv(q, length):
    return sum(F((-1)**k, (2*k+1)*q**(2*k+1)) for k in range(length))

pi_lo = 16*atan_inv(5, 20) - 4*atan_inv(239, 9)
density_hi = F(398942280401433, 10**15)
assert 2*pi_lo*density_hi**2 > 1

def tail_lo(x):
    # Taylor polynomial of even order 112 bounds exp(-v) from above for v>=0.
    integral_hi = x*sum((-x*x/2)**k / ((2*k+1)*factorial(k)) for k in range(113))
    q = F(1,2) - density_hi*integral_hi
    assert 0 < q < F(1,2)
    return q

def exp_bounds(x):
    # First omitted term at 65, successive ratios below 1/2.
    assert 0 < x < 32
    p = sum(x**j/factorial(j) for j in range(65))
    return p, p+2*x**65/factorial(65)

def overlap(R, t, lo, hi, l, u, x, y):
    # mu=2 sqrt(R), h=log(t)/(2 mu). Bound the two exact arguments directly.
    lo, hi, l, u, x, y = map(F, (lo,hi,l,u,x,y))
    assert lo**2 < 4*R < hi**2
    assert exp_bounds(l)[1] < t < exp_bounds(u)[0]
    assert hi-l/(2*hi) < x and hi+u/(2*lo) < y
    return tail_lo(x) + t*tail_lo(y)

def down(x):
    return (x.numerator*10**12)//x.denominator

c3 = overlap(3,21,'3.464','3.4642','3.04','3.05','3.026','3.905')
c5 = overlap(5,432,'4.4721','4.4722','6.02','6.09','3.80','5.16')
c, t, lam, rho = F(89,40000), 21, F(21,40), F(1,80)
assert c3 > c and c5 > F(1,8000)
print('overlap lower bounds, units 1e-12:', down(c3), down(c5))

R0, G = n*c, F(D+288, M)
r0, L0 = F(199,200), F(59,100)
m0 = 1-lam*R0
assert 4*lam > m0**2
P, Q = G*(2*r0+m0*L0), G*(m0*r0+2*lam*L0)
Z0 = (P*r0+Q*L0)/2
assert P > 0 and Q > 0

def W(a,b):
    return c*((1-rho)*a+rho*b) + c*c*(t+1)*a*a/(2*t)

# u and v count symbols carrying one and two active Fourier bits.
# H's eigenvalue counts pairs of zero/nonzero character blocks directly.
# Check the 7-bit inequality via a PSD determinant, including k=0.
count=0
low7=low10=None
for u in range(193):
    for v in range(193-u):
        count+=1
        z=192-u-v
        b, d = n-2*u-4*v, 192-2*u
        a=b+d
        T=9*comb(z,2)-3*z*(u+v)+comb(u+v,2)
        k=T+288
        assert k==a*(a-2)//2 and k>=0
        top=k+16-Q*W(a,b)
        cross=k*(1-lam*c*b)
        assert top>=0 and 4*top*lam*k>=cross**2
        residual=top-16-k*(1-lam*c*b)**2/(4*lam)
        row=(residual,u+v,u+2*v)
        low7=min(low7,row) if low7 else row
        value=(b+74)*T+59*(b*b-2*d)+22*b*(d-1)
        if u+v:
            row=(value,u+v,u+2*v)
            low10=min(low10,row) if low10 else row
        else:
            constant=value
assert count==18721 and low7[0]>-16 and low7[1:]==(142,142)
assert low10==(-21548,144,191) and constant-low10[0]==85893356
print('Walsh pairs:',count,'7-bit minimum (value,w,j):',*low7)
print('10-bit nonconstant minimum (value,w,j):',*low10)

J=(P+Q*R0)/2
U=comb(n,2)*c*c/t
C0=J-Z0-Q*(t+U+W(576,384)/M)
Cs=J+Q*t-288-16
Cv=Q*t/2-J
assert Cs>0 and Cv>0
lhs=C0+Cs*F(99,100)
assert lhs==F(6624241680609252081,4000000000000000)>F(D,100)
print('C0, Cs, Cv:',C0,Cs,Cv)
print('7 bits, miss<=1%: D*FA >=', lhs, '>', F(D,100))
print('FA lower bound, exact and floor in units 1e-12:',lhs/D,down(lhs/D))

# Directed overlap must be charged on both ends. Four-bit BSC regression.
q=F(99,100)**4
root=F(99,100)**2
actual=4*F(1,100)*F(99,100)**3
bad=4*root/25-3*root*(1-q)
good=bad-6*root/(25**2*3)
assert good<=actual<bad
print('source correction, valid <= actual < invalid:',good,actual,bad)

valid=0
for mask in range(512):
    E=[divmod(i,3) for i in range(9) if (mask>>i)&1]
    if any(x!=a and y!=b for (x,y),(a,b) in combinations(E,2)):
        continue
    vertices=len({x for x,y in E})+len({y for x,y in E})
    assert 4*len(E)<=3*vertices
    valid+=1
assert valid==34 and 3*576//4==432
p=F(98,100)
A=F(constant-low10[0],1024)
B=-low10[0]+59*n+432
assert 2*A*p>B
weight=A*p*p-B*p
assert weight==F(23561787739,640000)>36815
floor=weight*(1-F(7999,8000)**n)/(n*432)
assert floor>F(103,10000)>F(1,100)
print('valid incidence patterns:',valid,'weighted incidence >=',weight)
print('10 bits, IF joint success>=99%, weighted loss lower bound in units 1e-12:',down(floor))
# Scope guard. A 10-bit syndrome works for individual branches at R=5.
# GF(4) columns (1, four base-4 digits) have 576 distinct nonzero changes.
def omega_times(v):
    return sum((0,2,3,1)[(v>>(2*j))&3]<<(2*j) for j in range(5))
changes=[d for v in range(256,256+192) for d in (v,omega_times(v),v^omega_times(v))]
assert min(changes)>0 and max(changes)<1024 and len(set(changes))==576
# Mills upper bound for Q(2 sqrt(R)). Coupling all reference noise across
# branches only in this counterexample doubles the new-side union bound.
assert F('4.89')**2<24 and F('4.47')**2<20
old=n*density_hi/(F('4.89')*exp_bounds(F(12))[0])
new=n*density_hi/(F('4.47')*exp_bounds(F(10))[0])
assert old+new<F(18,10000) and old+2*new<F(34,10000)
print('scope guard: R5 individual errors < 0.0018, shared-noise family error < 0.0034')
print('PASS both arithmetic certificates. No distribution-free or model claim.')
