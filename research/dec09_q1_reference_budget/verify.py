#!/usr/bin/env python3
"""Independent exact arithmetic checks, plus optional numerical planning examples."""

import argparse
from fractions import Fraction as Q
from itertools import product
from math import comb, exp, expm1, factorial, inf, log, log1p, prod
from functools import lru_cache


@lru_cache(None)
def raw_tail(n, b, u, v):
    if b == 0:
        return (u + v)**n
    if n == 0:
        return 0
    return u*raw_tail(n-1, b, u, v) + v*raw_tail(n-1, b-1, u, v)


def positive_coeffs(r, b, v, energy):
    p, g0, h0 = Q(1), Q(0), Q(0)
    A = energy*v*(1-v)
    seq = []
    for k in range(b):
        seq.append(p)
        g = p + v*g0
        h = g + v*h0
        p = (r*v*g + A*h)/(k+1)
        g0, h0 = g, h
    return seq


def check():
    raw_cases = beta_cases = coeff_cases = tilt_cases = 0
    for n in range(11):
        for u, v in product(range(4), repeat=2):
            w = [0]*(n+1)
            for bs in product((0, 1), repeat=n):
                w[sum(bs)] += prod(v if a else u for a in bs)
            for b in range(n+2):
                val = raw_tail(n, b, u, v)
                assert val == sum(w[b:])
                if b <= n:
                    assert comb(n,b)*v**b*u**(n-b) <= val <= comb(n,b)*v**b*(u+v)**(n-b)
                else:
                    assert val == 0
                raw_cases += 1

    for r, b in product(range(1,10), repeat=2):
        n = r+b-1
        for v in (Q(1,100), Q(1,10), Q(2,7), Q(1,2), Q(5,7), Q(9,10), Q(99,100)):
            # Expanded beta density integrated term-by-term, versus
            # independent sum over binomial counts at least b.
            C = Q(factorial(n), factorial(b-1)*factorial(r-1))
            beta = C*sum((-1)**j*comb(r-1,j)*v**(b+j)/(b+j) for j in range(r))
            tail = sum(comb(n,j)*v**j*(1-v)**(n-j) for j in range(b,n+1))
            assert beta == tail
            assert comb(n,b)*v**b*(1-v)**(r-1) <= beta <= comb(n,b)*v**b
            beta_cases += 1
            for energy in (Q(0), Q(1,3), Q(2), Q(37,2), Q(100)):
                A = energy*v*(1-v)
                for k, value in enumerate(positive_coeffs(r,b,v,energy)):
                    # Direct formal-series expansion of the normalized
                    # NB times compound Poisson generating function.
                    expanded = sum(A**j * v**(k-j)*comb(r+k-1,k-j)/factorial(j)
                                   for j in range(k+1))
                    assert expanded == value
                    coeff_cases += 1
        R = r+b
        for d in (Q(0),Q(1,17),Q(1),Q(r,2),Q(b),Q(r+b),Q(1000)):
            t = r+d
            u = b*d/(t*R)
            s = r/(1-u)
            z = b/(1+u*t/b)
            assert 0 <= u < 1 and s == t*z/b and s+z == R
            assert s/r-1 == u*s/r and 1-z/b == u*s/b
            Jprime = Q(R,R+d)-Q(r,r+d)
            assert Jprime == b*d/((R+d)*(r+d))
            tilt_cases += 1

    print(f"PASS raw Bernoulli tails and both same-power brackets: {raw_cases:,}")
    print(f"PASS independent integrated beta tails: {beta_cases:,}")
    print(f"PASS positive ROC recursion vs independent formal coefficient expansion: {coeff_cases:,}")
    print(f"PASS exact rational two-Gamma tilt identities: {tilt_cases:,}")


def lse(a, b):
    if a < b:
        a,b = b,a
    return a if b == -inf else a + log1p(exp(b-a))


def log_miss(r, b, v, energy):
    lv = log(v)
    A = energy*v*(1-v)
    lA = log(A) if A else -inf
    lrv = log(r*v)
    # Work with coefficients divided by p0.
    p,g,h,ss = 0.,-inf,-inf,-inf
    for k in range(b):
        ss = lse(ss,p)
        g = lse(p,lv+g)
        h = lse(g,lv+h)
        p = lse(lrv+g,lA+h) - log(k+1)
    return min(0.,r*log1p(-v)-energy*v+ss)


def numeric():
    import scipy
    from scipy.optimize import brentq
    from scipy.special import betaincinv, gammainccinv
    from scipy.stats import ncx2, ncf
    p = .80
    print(f"SciPy {scipy.__version__}, local power={p:.2f}; purely numerical, no recordings")
    cells = ((16,log(10000),(1,4,16,25,64)),
             (4096,20.,(20,64,512,4096,16384)),
             (2,60.,(1,4,15,60,180)))
    for r,L,bs in cells:
        a = exp(-L)
        th = gammainccinv(r,a)
        def invert(f, initial):
            upper=max(1.,initial)
            while f(upper) < 0:
                upper*=2
            return brentq(f,0.,upper,xtol=1e-8)
        known = invert(lambda lam: ncx2.sf(2*th,2*r,2*lam)-p,th)
        print(f"r={r}, L={L:.6f}, known-scale energy={known:.6g}")
        for b in bs:
            v = betaincinv(b,r,a)
            t = b*(1-v)/v
            lam = invert(lambda x: -expm1(log_miss(r,b,v,x))-p,t)
            if b>=4 and lam<1e6:
                assert abs(ncf.sf(t/r,2*r,2*b,2*lam)-p)<2e-7
            if b==1:
                # 1-(1-a)*exp(-lambda*v), evaluated without subtractive cancellation.
                assert abs(lam*v-(log1p(-a)-log1p(-p)))<2e-8
            print(f"  b={b:5d}  energy={lam:.6g}  /known={lam/known:.6g}")


if __name__ == '__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--numeric', action='store_true')
    if ap.parse_args().numeric:
        numeric()
    else:
        check()
