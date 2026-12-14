"""Exact posterior-price stability audit, no floating point."""
from fractions import Fraction as Q
from random import Random
import json


def huber(rho, theta):
    if abs(theta) <= rho:
        return theta**2/rho
    return 2*abs(theta)-rho


def gate(rho, b, r, theta, masses, means):
    s = min(b, Q(r, r+1))
    a = s/r
    lam = rho*((1-s)**2-a*a)/4
    V = Q(1, 2)-rho*(1+s-s*s+s**3/3-s*a*a/3)/4
    assert sum(masses) == 1 and len(masses) == r+2
    assert len(means) == r and all(-1 <= x <= 1 for x in means)
    hs = [Q(-1)]+means+[Q(1)]
    def parts(i):
        h = hs[i]
        cost = Q(0) if i in (0, r+1) else lam
        return (theta*h + rho*(1-h*h)/2 - 2*cost,
                h + theta*rho*(1-h*h)/2 - 2*theta*cost)
    def sorted_cost(weights, order):
        y, total = Q(-1), Q(0)
        for i in order:
            u = weights[i]
            A, B = parts(i)
            total += u*(A + rho*(y+u)*B)
            y += 2*u
        assert y == 1
        return (1-total)/2-lam*b
    any_order = sorted(range(r+2), key=lambda i: parts(i)[1])
    cost = sorted_cost(masses, any_order)
    assert V-cost <= 2*huber(rho, theta)
    zeroed = 0
    if abs(theta) <= Q(1, 2):
        m = list(masses)
        for j in range(1, r+1):
            A, B = parts(j)
            if abs(B) > 1:
                k = 0 if B < 0 else r+1
                a0, b0 = parts(k)
                assert A-a0 + rho*abs(B-b0) <= 0
                m[k] += m[j]
                m[j] = Q(0)
                zeroed += 1
        order = [0]+sorted(range(1, r+1), key=lambda i: hs[i])+[r+1]
        better = sorted_cost(m, order)
        assert better <= cost
        z, c = sum(m[1:-1]), m[0]-m[-1]
        center, deviation = (1-z)*c*c, Q(0)
        gap = (z-s)**2*(1-s-(z-s)/3)
        cubic, weighted, rem = Q(0), Q(0), Q(0)
        y = c-z
        T = -c-2*lam*rho*z*c
        fluct = Q(0)
        for j in order[1:-1]:
            t, h = m[j], hs[j]
            mu = y+t
            y += 2*t
            deviation += t*(h-mu)**2
            cubic += (t-a)**2*(t+2*a)/3
            weighted += t*mu*(t*t-a*a)
            T += t*(h+rho*rho*mu*(1-h*h)/2)
            fluct += t*(h-mu)*(1-rho*rho*mu*(h+mu)/2)
        L = center+deviation+gap+cubic
        lin = -(1-z)*c+rho*rho*z*c*(1-c*c-z*z+2*a*a-(1-s)**2)/2
        rem = rho*rho*weighted/2
        assert y == c+z and T == lin+rem+fluct
        assert lin*lin <= Q(21, 8)*(center+gap)
        assert rem*rem <= cubic and fluct*fluct <= 4*deviation
        assert T*T <= 8*L
        assert better-V == rho*L/4-theta*T/2
    return zeroed


def main():
    if not __debug__:
        raise ValueError("assertions required")
    rand = Random(141241)
    tested = dominated = 0
    for i in range(4608):
        r = 1+rand.randrange(7)
        b = [Q(0), Q(1, 3), Q(1, 2), Q(3, 5), Q(1), Q(rand.randrange(101), 100)][i%6]
        rho = [Q(1, 100), Q(3, 4), Q(999, 1000), Q(rand.randrange(1, 100), 100)][(i//6)%4]
        theta = Q(rand.randrange(-100, 101), 100)
        raw = [rand.randrange(9) for _ in range(r+2)]
        if not sum(raw):
            raw[0] = 1
        masses = [Q(k, sum(raw)) for k in raw]
        hs = [Q(rand.randrange(-20, 21), 20) for _ in range(r)]
        if i % 5 == 0:
            hs[0] = Q(1 if theta < 0 else -1)
        dominated += gate(rho, b, r, theta, masses, hs)
        tested += 1
    assert dominated > 0
    print(json.dumps(dict(cases=tested, price_dominated=dominated), sort_keys=True))


if __name__ == "__main__":
    main()
