from fractions import Fraction as F
from itertools import product
from math import ceil, log, pi, sqrt
from statistics import NormalDist


def tridiagonal(p, lo, hi, pay, step=0):
    # Independent exact absorbing-chain solve, no pre-assumed
    # gambler's-ruin or stopped-moment formula.
    m = lo+hi-1
    left,right = -(1-p),-p
    c, d = [F(0)]*m,[F(0)]*m
    for row in range(m):
        prev = c[row-1] if row else 0
        rhs = step
        if row == 0:
            rhs -= left*pay[0]
        if row == m-1:
            rhs -= right*pay[1]
        denom = 1-left*prev
        c[row] = (right if row<m-1 else 0)/denom
        d[row] = (rhs-left*(d[row-1] if row else 0))/denom
    for row in range(m-2,-1,-1):
        d[row] -= c[row]*d[row+1]
    return d


exact_checks = 0
for ell,a in product(range(1,11),range(1,17)):
    n = ell+a
    prob0 = tridiagonal(F(1,4),ell,a,(0,1))
    prob1wrong = tridiagonal(F(3,4),ell,a,(1,0))
    times0 = tridiagonal(F(1,4),ell,a,(0,0),1)
    times1 = tridiagonal(F(3,4),ell,a,(0,0),1)
    D = 3**n-1
    for j in range(1,n):
        pv = F(3**j-1,D)
        ev = F(3**(n-j)-1,D)
        assert prob0[j-1] == pv
        assert prob1wrong[j-1] == ev
        assert times0[j-1] == 2*(j-n*pv) <= 2*j
        assert times1[j-1] == 2*(n-j-n*ev) <= 2*(n-j)
        exact_checks += 4
    assert prob0[ell-1] <= F(1,3**a)
    assert prob1wrong[ell-1] <= F(1,3**ell)


def finite_walk(p, ell, a, rounds):
    live={0:F(1)}
    hit_low,hit_high,draws=F(0),F(0),F(0)
    for t in range(1,rounds+1):
        next_live={}
        draws += sum(live.values())
        for pos,prob in live.items():
            for change,w in ((1,p),(-1,1-p)):
                index=pos+change
                out=prob*w
                if index == a:
                    hit_high+=out
                elif index == -ell:
                    hit_low+=out
                else:
                    next_live[index]=next_live.get(index,0)+out
        live=next_live
    assert hit_low+hit_high+sum(live.values()) == 1
    return hit_low,hit_high,sum(live.values()),draws


def exponent(threshold):
    a=1
    while F(1,3**a)>threshold:
        a+=1
    return a


eps = F(1,20)
print(f"finite independent exact absorption and duration cases={exact_checks}")
for K in (1,2,8,32,128,512):
    a=exponent(eps/(2*K))
    ell=exponent(eps/4)
    # Timeout in the finite fixture is chosen by exact progression,
    # not the Gaussian tail formula.
    m=1
    while finite_walk(F(3,4),ell,a,m)[2]>eps/4:
        m*=2
    low1,high1,timeout1,mean1=finite_walk(F(3,4),ell,a,m)
    low0,high0,timeout0,mean0=finite_walk(F(1,4),ell,a,m)
    assert low1 <= eps/4 and timeout1 <= eps/4
    assert high0 <= eps/(2*K)
    nochange_survival=(1-high0)**K
    assert 1-nochange_survival<=eps/2
    assert (1-high0)**(K-1)*high1>=1-eps
    assert mean0<=tridiagonal(F(1,4),ell,a,(0,0),1)[ell-1] <= 2*ell
    assert mean1<=tridiagonal(F(3,4),ell,a,(0,0),1)[ell-1] <= 2*a
    # Expected null cost divided by number of scheduled epochs, stopping
    # at first issued alarm; exact geometric pulse-selection identity.
    avg0 = mean0*(F(K) if not high0 else (1-nochange_survival)/high0)/K
    assert avg0<=2*ell
    print(f"binary conformance K={K}: bounds -{ell},+{a}, cap={m}, "
          f"null avg={float(avg0):.5f}, changed per checkpoint={float(mean1):.5f}")

# Illustrative Gaussian bounds only; not a stochastic trial.
I,K,delta=.5,128,.05
A,b=log(2*K/delta),log(4/delta)
c=I+2*sqrt(I/pi)
M=ceil(max(2*A,16*log(4/delta))/I)
z=lambda p:NormalDist().inv_cdf(p)
fixed_lower=(z(1-delta/K)+z(1-delta))**2/(2*I)
print(f"Gaussian bound illustration I={I}, K={K}, delta={delta}: "
      f"null/checkpoint <= {(b+c)/I:.5f}, changed <= {(A+c)/I:.5f}, "
      f"hard cap={M}, fixed lower/checkpoint={fixed_lower:.5f}")
