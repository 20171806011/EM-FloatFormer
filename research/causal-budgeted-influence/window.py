"""Exact upper comparisons, with rigorous rational normal-CDF enclosures.

No random samples, floating-point CDFs, or optional libraries.
"""
from fractions import Fraction as F
from functools import cache
from math import comb, isqrt
from mixed import majority_cap, Solver


@cache
def adjacent_tails(n,lo,hi):
    """Unnormalised fair binomial tails starting at the central count."""
    x=n//2
    mass=comb(n,x)
    base=((1<<n)+mass)//2 if n%2==0 else (1<<(n-1))+mass
    tails={x:base}
    b=mass
    for j in range(x,hi):
        tails[j+1]=tails[j]-b
        b=b*(n-j)//(j+1) if j<n else 0
    b=mass
    for j in range(x,lo,-1):
        b=b*j//(n-j+1) if j>0 else 0
        tails[j-1]=tails[j]+b
    return tails


def proxy(t,r,s,a,b):
    """Majority excess without the coordinate cap; m is largest odd <=t."""
    m=t if t%2 else t-1
    r=min(r,m)
    f=m-r
    k=(m+1)//2
    pre=[comb(r,i)*(b+a)**i*(b-a)**(r-i) for i in range(r+1)]
    post=[comb(s,i)*a**i*(b-a)**(s-i) for i in range(s+1)]
    vals=[0]*(r+s+1)
    for i,x in enumerate(pre):
        for j,y in enumerate(post): vals[i+j]+=x*y
    denom=(1<<m)*b**(r+s)
    assert sum(vals)*(1<<f)==denom
    q=adjacent_tails(f,k-r-s,k)
    return F(sum(x*q[k-i] for i,x in enumerate(vals)),denom)-F(1,2)


def atan_pair(n):
    # Alternating lower/upper bounds on arctan(1/n).
    z=sum(F((-1)**i,n**(2*i+1)*(2*i+1)) for i in range(56))
    return z,z+F(1,n**113*113)


@cache
def pi_pair():
    l,r=atan_pair(5)
    x,y=atan_pair(239)
    return 16*l-4*y,16*r-4*x


def sqrt_floor(x,b):
    """floor(b sqrt(x)) via an exact integer square root."""
    return isqrt(x.numerator*b*b//x.denominator)


def gauss(n,w,a,b):
    """Enclose 2(Phi(lambda*w/sqrt(n))-1/2)/lambda, limit at zero included."""
    assert n>0 and w>0 and 0<=a<=b and b>0
    t=F((a*w)**2,2*n*b*b)
    assert t<=16
    # J(t)=integral from 0 to 1 of exp(-t x^2) dx. The odd and even
    # Taylor polynomials are lower/upper bounds by the integral remainder.
    term=hi=F(1)
    for i in range(1,100):
        term*=-t/i
        hi+=term/(2*i+1)
    lo=hi
    hi+=-term*t/(100*201)
    pi_lo,pi_hi=pi_pair()
    B=10**50
    lower=F(sqrt_floor(2/(n*pi_hi),B),B)
    upper=F(sqrt_floor(2/(n*pi_lo),B)+1,B)
    assert 0<lo<=hi and (hi-lo)<F(1,10**23)
    return lower*lo*w,upper*hi*w


def decimal(z,digits=12,up=False):
    scale=10**digits
    y,r=divmod(z.numerator*scale,z.denominator)
    y+=int(bool(up and r))
    return ('-' if y<0 else '')+str(abs(y)//scale)+'.'+str(abs(y)%scale).zfill(digits)


def enclose(l,h=None):
    if h is None: h=l
    return [decimal(l),decimal(h,up=True)]


def window_tests():
    tests=0
    for n in range(1,10):
        for r in range(n+2):
            for s in range(n+2):
                for a,b in [(1,1),(1,2),(1,5),(1,2**20)]:
                    q=proxy(n,r,s,a,b)
                    assert min(F(a,2*b),q)==majority_cap(n,r,s,a,b)
                    tests+=1

    cases=[]
    for n in [127,2047,16383,65535]:
        for r,s in [(1,0),(0,1),(2,1)]:
            cases.append((n,r,s,1,2**80))
    for a,b,lows in [(1,2**40,[160,161]),(1,2,[172,173]),(9,10,[233,234]),
                     (1,1,[256,512]),(2**20-1,2**20,[624,640])]:
        for w in lows:
            j=w//4
            cases.append((16383,w-2*j,j,a,b))
    for r,s in [(128,0),(64,32),(0,64),(0,86),(0,87),(172,0),(173,0)]:
        cases.append((16384,r,s,1,2))
    for n,w in [(561,32),(563,32),(9003,128),(9005,128),(36013,256),(36015,256)]:
        cases.extend([(n,w,0,1,2),(n,0,w//2,1,2)])
    items=[]
    for n,r,s,a,b in cases:
        w=r+2*s
        assert r+s <= (n+1)//2  # actual optimal majority value by quorum_exact
        p=proxy(n,r,s,a,b)*F(2*b,a)
        l,h=gauss(n,w,a,b)
        assert h<1 or l>1
        v=min(p,F(1))
        assert p>=0
        if n in (561,563,9003,9005,36013,36015):
            assert p>1 if r else p<1

        items.append(dict(n=n,r=r,s=s,strength=str(F(a,b)),
            majority_over_coordinate=enclose(p),normal_over_coordinate=enclose(l,h),
            predicted_smaller='normal' if h<1 else 'coordinate',
            finite_smaller='majority' if p<1 else 'coordinate' if p>1 else 'tie',
            upper_over_M=enclose(v/min(F(1),h),v/min(F(1),l))))
    # Compare all threshold DP rows at odd majorities directly against
    # the proxy. Beyond the exact region an inequality is all we require.
    equal=weak=strict=0
    for a,b in [(1,1),(1,2),(1,3),(1,2**80)]:
        solve=Solver(10,10,a,b)
        for m in (1,3,5,7,9):
            # Build by partial counts without using the cap formula.
            V=[solve.zero if j<(m+1)//2 else solve.powers for j in range(m+1)]
            for _ in range(m):
                V=[solve.combine(x,y,None,None) for x,y in zip(V,V[1:])]
            for i,j in solve.index:
                g=solve.at(m,1<<(m-1),V[0],i,j)
                p=proxy(m,i,j,a,b)
                assert g<=p
                if i+j<=(m+1)//2 or not j:
                    assert g==p
                    equal+=1
                else:
                    weak+=1
                    if g<p: strict+=1
    return dict(small_tail_comparisons=tests,quota_equality_checked=equal,
                remaining_proxy_checks=weak,strict_for_these=strict,large_cases=items)

