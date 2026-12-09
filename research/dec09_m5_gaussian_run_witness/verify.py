#!/usr/bin/env python3
"""Rigorous rational enclosures for the four-run Gaussian example."""
from fractions import Fraction as Q
from functools import lru_cache

ONE = (Q(1),Q(1))
TOL = Q(1,10**18)


def add(a,b):
    return a[0]+b[0],a[1]+b[1]


def sub(a,b):
    return a[0]-b[1],a[1]-b[0]


def mul(a,b):
    products=[x*y for x in a for y in b]
    return min(products),max(products)


def div(a,b):
    assert 0<b[0]
    return mul(a,(1/b[1],1/b[0]))


def atan_bounds(x, n):
    z = sum(((-1)**j*x**(2*j+1)/(2*j+1) for j in range(n)),Q(0))
    nz = z + (-1)**n*x**(2*n+1)/(2*n+1)
    return min(z,nz),max(z,nz)


pi = sub(mul((Q(16),Q(16)),atan_bounds(Q(1,5),16)),
         mul((Q(4),Q(4)),atan_bounds(Q(1,239),16)))
INV = (Q(398942280401432,10**15),Q(398942280401433,10**15))
assert 2*pi[1]*INV[0]**2<1<2*pi[0]*INV[1]**2


@lru_cache(None)
def cdf(x):
    if x < 0:
        return sub(ONE,cdf(-x))
    term=partial=x
    for j in range(1,200):
        new = -term*x*x*Q(2*j-1,2*j*(2*j+1))
        following=partial+new
        if abs(new)<TOL:
            integral = (min(partial,following),max(partial,following))
            return add((Q(1,2),Q(1,2)),mul(INV,integral))
        term,partial=new,following
    raise AssertionError("integration bound exhausted")


def probability(l,u,mu,sigma):
    return sub(cdf((u-mu)/sigma),cdf((l-mu)/sigma))


def radius(l,m,r,sigma):
    c=(l+r)/2
    lower,upper=Q(0),(r-l)/2+4*sigma
    for _ in range(26):
        z=(lower+upper)/2
        sumP=add(probability(c-z,c+z,l,sigma),probability(c-z,c+z,m,sigma))
        if sumP[1]<1:
            lower=z
        elif sumP[0]>1:
            upper=z
        else:
            raise AssertionError("bisect interval lost its strict margin")
    check_lo=add(probability(c-lower,c+lower,l,sigma),probability(c-lower,c+lower,m,sigma))
    check_hi=add(probability(c-upper,c+upper,l,sigma),probability(c-upper,c+upper,m,sigma))
    assert check_lo[1] < 1 < check_hi[0]
    return lower,upper


def exp_bounds(x):
    if x<0:
        return div(ONE,exp_bounds(-x))
    t=s=Q(1)
    for n in range(1,200):
        t*=x/n
        s+=t
        if n+2>x:
            remainder=(t*x/(n+1))/(1-x/(n+2))
            if remainder<TOL:
                return s,s+remainder
    raise AssertionError("exponential bound exhausted")


def isolate_close_bracket(fn,lo,hi,n=28):
    assert fn(lo)[0]>1>fn(hi)[1]  # strictly decreasing objective
    for _ in range(n):
        m=(lo+hi)/2
        interval=fn(m)
        if interval[0]>1:
            lo=m
        elif interval[1]<1:
            hi=m
        else:
            raise AssertionError("nondirected risk enclosure")
    assert fn(lo)[0]>1>fn(hi)[1]
    return lo,hi


def symmetric_four(a,b):
    def acceptance(w,mu):
        return add(cdf(-mu),sub(cdf(w+mu),cdf(w-mu)))
    def total(w):
        return add(acceptance(w,a),acceptance(w,b))
    lo,hi=isolate_close_bracket(total,Q(0),b+4)
    R=acceptance(hi,a)[0],acceptance(lo,a)[1]
    z0,z1=radius(-b,-a,a,Q(1))  # exact nearest-flanks rule on one triple
    mid=(a-b)/2
    R3=(probability(mid-z0,mid+z0,-b,Q(1))[0],
        probability(mid-z1,mid+z1,-b,Q(1))[1])
    R2=cdf(-(b-a)/2)  # other two triples are one-change cells
    assert R2[1]<R3[0] and R3[1]<R[0]<R[1]<Q(1,2)

    # Independent normalized mixture sign evaluation for a rational width
    # in the bracket. Its signs must match the asymmetric-in-y three cuts.
    w=(lo+hi)/2
    def signed_peak(d,y):
        return mul(exp_bounds(-d*d/2),sub(exp_bounds(d*y),exp_bounds(-d*y)))
    A=signed_peak(b,w)
    B=signed_peak(a,w)
    assert A[0]>0 and B[0]>0
    for y in (-w-1,-w/2,w/2,w+1):
        out=sub(mul(B,signed_peak(b,y)),mul(A,signed_peak(a,y)))
        expect_plus=(-w<y<0) or w<y
        assert out[0]>0 if expect_plus else out[1]<0
    return R2,R3,R


def million(a):
    scale=10**6
    return f"[{int(a[0]*scale)},{-int((-a[1]*scale)//1)}]/10^6"


def polynomial_crossing_control():
    roots=(Q(1,2),Q(1),Q(2))
    small=(-2,7,-7,2)
    def product_coeff(k):
        return (-2*k,7*k-2,7-7*k,2*k-7,Q(2))
    def at(coeff,x):
        return sum(c*x**i for i,c in enumerate(coeff))
    five=product_coeff(Q(1,2))
    sparse=product_coeff(Q(1))
    assert [x>0 for x in five]==[False,True,True,False,True]
    assert [i for i,x in enumerate(sparse) if x]==[0,1,3,4]
    for x in roots:
        assert at(five,x)==0==at(sparse,x)
    for j,x in enumerate((Q(1,4),Q(3,4),Q(3,2),Q(3))):
        p=at(small,x)
        assert at(five,x)==p*(x+Q(1,2))
        assert at(sparse,x)==p*(x+Q(1))
        assert (p>0)==bool(j%2)


def main():
    for a,b in ((Q(1,2),Q(3,2)),(Q(3,4),Q(2)),(Q(1),Q(3,2))):
        pair,tri,four=symmetric_four(a,b)
        print(f"a={a}, b={b}: monotone triple {million(pair)}, worst triple {million(tri)}, full {million(four)}")
        if a==Q(1,2):
            assert tri[1]<Q(43,100)<four[0]
    polynomial_crossing_control()
    print("3 rigorous rational CDF panels; 12 independent mixture-sign point checks")
    print("active-boundary algebra control: 5 alternating-run terms to 4, all 3 roots and orientation retained")
    print("scope: exact analytic/synthetic probabilities, no data or hosted model")


if __name__ == "__main__":
    main()
