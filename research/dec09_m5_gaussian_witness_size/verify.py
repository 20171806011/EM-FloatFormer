#!/usr/bin/env python3
"""Rigorous rational enclosures for the continuous Gaussian examples."""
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


def bayes_crossing_oracle(l,m,r,sigma,low,high):
    def g(x, mu):
        return exp_bounds((mu-m)*(x-(mu+m)/2)/sigma**2)
    A1,A2=g(low,l),g(high,l)
    B1,B2=g(low,r),g(high,r)
    den=sub(mul(A1,B2),mul(A2,B1))
    alpha=div(sub(B2,B1),den)
    beta=div(sub(A1,A2),den)
    assert min(alpha[0],beta[0])>0
    for y in [low-Q(1,8),low-Q(1,2), (3*low+high)/4,(low+high)/2,
              (low+3*high)/4, high+Q(1,8),high+Q(1,2)]:
        ratio=add(mul(alpha,g(y,l)),mul(beta,g(y,r)))
        if low<y<high:
            assert ratio[1]<1
        else:
            assert 1<ratio[0]


def main():
    # Favor the farther middle endpoint in both directions, also ties/asymmetry.
    panels=[
        (-1,0,0,1,1),
        (Q(-5,4),Q(-3,4),Q(5,8),Q(7,4),1),
        (Q(-7,4),Q(-5,8),Q(3,4),Q(5,4),1),
        (-2,Q(-3,2),Q(3,2),2,Q(5,4)),
        (-1,Q(-9,10),Q(1,10),2,Q(3,2)),
        (-3,-2,-1,1,2),
        (Q(1,2),1,2,3,Q(3,4)),
        (-4,-2,-1,3,Q(3,2)),
    ]
    for j, panel in enumerate(panels):
        l,a,b,r,s=map(Q,panel)
        c=(l+r)/2
        m=max((a,b),key=lambda x:abs(x-c))
        other=b if m==a else a
        wlo,whi=radius(l,m,r,s)
        cl,cu=c-(wlo+whi)/2,c+(wlo+whi)/2
        R=(probability(c-wlo,c+wlo,l,s)[0],probability(c-whi,c+whi,l,s)[1])
        unclipped=probability(cl,cu,l,s)
        assert R[0]<=unclipped[0]<=unclipped[1]<=R[1]
        assert unclipped==probability(cl,cu,r,s)
        pair=cdf(-min(a-l,r-b)/(2*s))
        assert pair[1]<R[0]<R[1]<Q(1,2)
        if abs(m-c)>abs(other-c):
            zlo,zhi=radius(l,other,r,s)
            assert zhi<wlo
        # Check raw interval probabilities independent of the endpoint-distance reduction.
        for k in range(1,8):
            u=a+(b-a)*Q(k,8)
            if abs(u-c)<abs(m-c):
                assert probability(cl,cu,u,s)[0]>probability(cl,cu,m,s)[1]
            for x in (l-Q(k,8),r+Q(k,8)):
                assert probability(cl,cu,x,s)[1]<unclipped[0]
        bayes_crossing_oracle(l,m,r,s,cl,cu)
        if j==0:
            assert pair[1]<Q(1,3)<R[0]
        scale=10**6
        lower=int(R[0]*scale)
        upper=-int((-R[1]*scale)//1)
        assert upper-lower<=2
        print(f"panel {j+1}: witness middle {m}; minimax risk in [{lower},{upper}]/10^6")
    print("8 exact rational CDF enclosures; 56 likelihood sign checks; nearest-pair risk strictly lower in every panel")
    print("symmetric fixture: all pairs pass 1/3, full cell fails; no data, trials, or host measurement")


if __name__=="__main__":
    main()
