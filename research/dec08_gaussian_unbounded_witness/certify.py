"""Rational-only interval check for a four-state Gaussian obstruction."""
from fractions import Fraction as F
from functools import lru_cache

S = 10**12
N = 2**16
D = F(57,40)
CLO, CHI = F(398,1000), F(400,1000)
STEP = F(1,100)

def floor(x): return x.numerator//x.denominator
def ceil(x): return -floor(-x)

@lru_cache(None)
def gaussian_bound(z, upper):
    u=z*z/2
    assert u<N
    # (1-u/N)^N <= exp(-u) <= (1+u/N)^(-N).
    if upper:
        v=ceil(S/(1+u/N))
        for _ in range(16):
            v=(v*v+S-1)//S
        return CHI*v/S
    v=floor(S*(1-u/N))
    for _ in range(16):
        v=v*v//S
    return CLO*v/S

def intervals(left,right):
    p=left
    while p<right:
        q=min(p+STEP,right)
        yield p,q
        p=q

def density_bounds(a,b,m):
    f,g=sorted((abs(a-m),abs(b-m)))
    if a<=m<=b:
        f=F(0)
    return gaussian_bound(g,False),gaussian_bound(f,True)

def integral(left,right,m,upper):
    return sum((b-a)*density_bounds(a,b,m)[upper] for a,b in intervals(left,right))

center_upper = 1-integral(F(-1),F(1),F(0),False)
offcenter_upper = integral(F(-1),F(1),D,True)
monotone_upper = F(1,2)-integral(F(0),D/2,F(0),False)

lower_full = F(0)
for a,b in intervals(F(-7),3*D+7):
    f=[density_bounds(a,b,m*D)[0] for m in range(4)]
    lower_full += (b-a)*min(f[0]+f[2],f[1]+f[3])/4

assert center_upper<F(1,3)
assert offcenter_upper<F(1,3)
assert monotone_upper<F(1,3)
assert lower_full>F(1,3)
for x in ('center_upper','offcenter_upper','monotone_upper','lower_full'):
    v=globals()[x]
    print(x, str(v), float(v))
