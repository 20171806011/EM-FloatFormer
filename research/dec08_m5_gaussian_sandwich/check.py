from math import acosh, erf, exp, pi, sqrt

def Phi(x):
    return (1 + erf(x/sqrt(2))) / 2

def center(c):
    return 2*Phi(-c)
def outer(c,a):
    return Phi(c-a)-Phi(-c-a)

def solve(a):
    lo, hi = 0.0, a + 12
    for _ in range(65):
        c = (lo+hi)/2
        if center(c) > outer(c,a):
            lo = c
        else:
            hi = c
    c = (lo+hi)/2
    assert abs(center(c)-outer(c,a)) < 1e-13
    return c, max(center(c), outer(c,a))

for a in [0.05, 0.25, 0.5, 1.0, 1.25, 2.0, 3.0, 5.0, 8.0]:
    c, risk = solve(a)
    tv_crossing = acosh(exp(a*a/2))/a
    equal_prior = (center(tv_crossing) + outer(tv_crossing,a))/2
    assert equal_prior - 1e-13 <= risk
    assert Phi(-a/2) <= risk + 1e-13
    assert 0.5 - a*a*exp(-.5)/(2*sqrt(2*pi)) <= risk + 1e-13
    for j in range(10001):
        t = j/1000
        assert max(center(t), outer(t,a)) >= risk-1e-13
    if a == 1.0:
        print(f"pair={Phi(-.5):.9f} radius={c:.9f} triple={risk:.9f} equal_prior={equal_prior:.9f}")
print("PASS: 9 separations, 90009 interval-radius comparisons")

from itertools import combinations, product
for n in range(1, 4):
    world = list(product(range(3), repeat=n))
    full = (1 << len(world)) - 1
    boxes = [sum(1 << i for i, x in enumerate(world) if all(a != b for a,b in zip(x,j)))
             for j in world]
    lo = (3**n + 2**n - 1) // 2**n
    for k in range(lo, len(world) + 1):
        covered = False
        for combo in combinations(boxes, k):
            union = 0
            for b in combo:
                union |= b
            if union == full:
                covered = True
                break
        if covered:
            print(f"n={n}: exact product-box cover K={k}, cardinal lower={lo}")
            break
    else:
        raise AssertionError(n)
