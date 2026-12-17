#!/usr/bin/env python3
"""Exact rational checks for a synthetic common-I/Q-offset update, no field data."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product


def ceil(q):
    return -((-q.numerator)//q.denominator)


def gain(a, t):
    return a*a-(a-t)**2


def power_delta(c, b, t, u):
    return (c-t)**2+(b+u)**2-c*c-b*b


def pair_error(c, b, t, u):
    return max(abs(power_delta(c, b, t, u)),
               abs(power_delta(c, -b, t, u)))


def test_transverse_and_sham():
    R, A, W = 5, 4, 6
    count = 0
    for alpha in (Q(i,16) for i in range(-16,17)):
        c = R*(1-alpha*alpha)/(1+alpha*alpha)
        b = abs(2*R*alpha/(1+alpha*alpha))
        if not 1 <= c <= 2:
            continue
        assert c*c+b*b == 25 and W <= 2*b
        for c_sgn, t, u in product((-1,1), range(-6,7), range(-6,7)):
            if t*t+u*u > W*W:
                continue
            z = c_sgn*c
            err = pair_error(z,b,t,u)
            assert err == abs(t*t+u*u-2*z*t)+2*b*abs(u)
            assert err >= pair_error(z,b,t,0)
            assert (err == 0) == (u == 0 and t in (0,2*z))
            count += 1
    assert count > 100
    c, b = Q(25,13), Q(60,13)
    t, u = c, R-b
    assert t*t+u*u <= W*W
    assert power_delta(c,b,t,u) == 0
    assert gain(A,t) == Q(1975,169) > 7
    assert power_delta(c,-b,t,u) == -Q(1200,169)
    assert pair_error(c,b,t,u) == Q(1200,169)
    print(f"rational fixed-power paired offsets: {count} checks; "
          "single-held sham gains 1975/169, monitor deviations (0,-1200/169)")


def test_band():
    A, W = 4, 6
    count = 0
    alphabet = [Q(i,8) for i in range(8,17)]
    dense = {Q(i,24) for i in range(145)}
    for m, l, h in product((Q(1,2),Q(1),Q(3,2),Q(2)),alphabet,alphabet):
        if l > h:
            continue
        G = gain(A,m)
        c_values = [v for v in alphabet if l <= v <= h]
        # Evaluate the actual maximum over c values, not the analytic pieces.
        candidates = dense | {m,l+h,2*A-m}
        got = min(max(abs((c-t)**2-c**2) for c in c_values)
                  for t in candidates if 0 <= t <= W and gain(A,t)>=G)
        expected = min(m*(2*h-m),h*h-l*l)
        assert got == expected
        for D in (Q(i,32) for i in range(201)):
            if D < m*(m+2):
                assert (got <= D) == (h*h-l*l <= D)
        count += 1
    print(f"positive calibration bands: {count} independently minimized")
    return alphabet


def test_guard():
    L, U, m, A, W = Q(1),Q(2),Q(1),4,6
    count = 0
    for eta in (Q(i,64) for i in range(64)):
        risks = []
        for y in {Q(k,64) for k in range(2,192)} | {U-eta}:
            l,h = max(L,y-eta),min(U,y+eta)
            if l > h:
                continue
            raw = min(max(abs((c-t)**2-c*c) for c in (l,h))
                      for t in {m,l+h,Q(W),2*A-m,2*l,2*h}
                      if 0 <= t <= W and gain(A,t)>=gain(A,m))
            risks.append(raw)
            count += 1
        lo = max(L,U-2*eta)
        assert max(risks) == min(m*(2*U-m),U*U-lo*lo)
    assert U**2-(U-2*Q(1,8))**2 == Q(15,16) < 1
    assert U**2-(U-2*Q(1,4))**2 == Q(7,4) > 1
    for eta in (Q(0),Q(1,8),Q(7,8),Q(1),Q(3,2)):
        plus = (-eta+L,eta+L)
        minus = (-eta-L,eta-L)
        assert (max(plus[0],minus[0]) <= min(plus[1],minus[1])) == (eta >= L)
    print(f"guard noise: {count} report fibers; cap 1 passes at eta=1/8 and fails at eta=1/4")


def test_cache():
    A,W,m = 4,6,Q(1)
    pos = [Q(1),Q(5,4),Q(3,2),Q(7,4),Q(2)]
    cal = pos+[-x for x in pos]
    n = len(cal)
    values = {Q(i,8) for i in range(49)} | {x+y for x in pos for y in pos}
    raw_axes = {sgn: [sgn*t for t in values
                       if 0<=t<=W and gain(A,t)>=gain(A,m)] for sgn in [-1,1]}
    checks = 0
    for D in (Q(0),Q(1,2),Q(1),Q(3,2),Q(5,2)):
        valid = set()
        for s in range(1,1<<n):
            cell = [x for i,x in enumerate(cal) if s&(1<<i)]
            okay = all(any(max(abs((x-t)**2-x*x) for x in cell)<=D
                           for t in raw_axes[sgn])
                       for sgn in (-1,1) if any(sgn*x>0 for x in cell))
            assert okay == (min(cell)*max(cell)>0
                            and max(x*x for x in cell)-min(x*x for x in cell)<=D)
            if okay:
                valid.add(s)
            checks += 1

        @lru_cache(None)
        def cover(s):
            if not s:
                return 0
            anchor = s&(-s)
            return 1+min(cover(s^k) for k in valid if k&anchor and k&s==k)

        def greedy(powers):
            count = 0
            while powers:
                top = powers[0]+D
                powers = [p for p in powers if p>top]
                count += 1
            return count
        assert cover((1<<n)-1) == 2*greedy([x*x for x in pos])
    assert 2*ceil(Q(2)**2-Q(1)**2) == 6
    # Two equally sized voltage bins fail while three equal power bins work.
    assert Q(2)**2-Q(5,3)**2 == Q(11,9) > 1
    assert Q(2)**2-Q(7,4)**2 == Q(15,16) < 1
    print(f"finite cache oracle: {checks} viable-cell checks plus unrestricted partition DP")
    print("continuous fixture at cap 1: 6 labels (3 bits); no finite zero-damage cache")
    print("scope: exact synthetic arithmetic; no physical acquisition or model run")


if __name__ == "__main__":
    test_transverse_and_sham()
    test_band()
    test_guard()
    test_cache()
