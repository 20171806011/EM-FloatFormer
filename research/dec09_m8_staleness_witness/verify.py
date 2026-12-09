from fractions import Fraction as F
from itertools import product
from math import ceil
from statistics import NormalDist


def mean(t, jump, clock, gap, bias):
    return gap*(t>=jump)+bias*(t>=clock)


# Independent enumerated finite audit of exact passive knowledge sets.
mean_checks = 0
T = 6
for gap,B in product(range(1,5),range(9)):
    possible = {}
    for jump,clock,bias in product(range(1,T+2),range(1,T+2),range(-B,1)):
        obs = tuple(mean(t,jump,clock,gap,bias) for t in range(T+1))
        possible.setdefault(obs,set()).add(jump)
        mean_checks += 1
    for obs, truth_set in possible.items():
        diffs = [(t,obs[t]-obs[t-1]) for t in range(1,T+1) if obs[t]!=obs[t-1]]
        if not diffs:
            allowed = set(range(1,T+2)) if B>=gap else {T+1}
        elif any(d>0 for t,d in diffs):
            t, = [t for t,d in diffs if d>0]
            allowed = {t}
        else:
            (t,d), = diffs
            allowed = {T+1}
            if d>=gap-B:
                allowed.add(t)
        assert allowed == truth_set


profile_checks, projection_checks = 0,0
for gap,B,vY,vR in product(range(1,7),range(9),map(F,(1,2,3,5,8)),map(F,(1,2,3,5,8))):
    D2 = lambda d:(gap-d)**2/vY+d*d/vR
    root = F(gap)*vR/(vY+vR)
    a = min(F(B),root)
    q = D2(a)
    assert q > 0
    assert all(q<=D2(s) for s in {F(j,4) for j in range(-4*B,4*B+1)}|{a})
    assert q == (F(gap)**2/(vY+vR) if root<=B else (gap-B)**2/vY+F(B*B)/vR)
    wY,wR = (gap-a)/vY,-a/vR
    assert wY+wR >= 0
    assert wY*wY*vY+wR*wR*vR == q
    for b in range(-B,1):
        assert (wY+wR)*b <= 0
        assert wY*gap + (wY+wR)*b >= q
        projection_checks += 1
    assert wY*(gap-a)+wR*(-a) == q
    assert (B>=gap) == bool(set(range(-B,1))&set(range(gap-B,gap+1)))
    profile_checks += 1


cover_checks = 0
minimum_attested = 0
for T in range(1,12):
    # Enumerate exact coverage sets rather than assume gaps.
    all_schedules = [tuple(t for t in range(1,T+1) if mask>>(t-1)&1)
                     for mask in range(1<<T)]
    for d in range(T+1):
        feasible = []
        for Q in all_schedules:
            ok = all(any(s<=a<=min(T,s+d) for a in Q) for s in range(1,T+1))
            if ok:
                feasible.append(len(Q))
            cover_checks += 1
        k = (T+d)//(d+1)
        assert min(feasible) == k
        schedule = [min((i+1)*(d+1),T) for i in range(k)]
        assert all(any(s<=a<=min(T,s+d) for a in schedule) for s in range(1,T+1))
        minimum_attested += 1


def binary_search(T, tau):
    lo,hi,n = 1,T+1,0
    while lo<hi:
        t = (lo+hi)//2
        n += 1
        if tau<=t:
            hi=t
        else:
            lo=t+1
    return lo,n


binary_checks = 0
for T in range(1,65):
    one_round = [binary_search(T,tau) for tau in range(1,T+2)]
    assert [a for a,_ in one_round] == list(range(1,T+2))
    assert max(n for _,n in one_round) == T.bit_length()
    for i in range(1,T+1):
        assert [t for t in range(1,T+1) if (i<=t) != (i+1<=t)] == [i]
        binary_checks += 1
    binary_checks += len(one_round)


def tail(x):
    return NormalDist().cdf(-x)


def endpoint(gap,B,sY,sR,n,m):
    if not n:
        return .5
    vY=sY*sY/n
    if not m:
        return tail(max(0,gap-B)/(2*vY**.5))
    vR=sR*sR/m
    x=min(B,gap*vR/(vR+vY))
    D=((gap-x)**2/vY+x*x/vR)**.5
    return tail(D/2)


print(f"passive finite case checks={mean_checks}")
print(f"matched minimax geometry (rational): profiles={profile_checks}; projections={projection_checks}")
print(f"exact delay schedule checks={cover_checks}; matched optima={minimum_attested}")
print(f"historical threshold and adjacent-lifetime checks={binary_checks}")
for n,m in ((1000,0),(1,1),(4,1),(1000,1),(4,4)):
    print(f"Gaussian illustration Delta=1 B=1.2 sigma_y=sigma_r=.2 n={n} m={m}: "
          f"worst risk={endpoint(1,1.2,.2,.2,n,m):.8f}")
