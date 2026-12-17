#!/usr/bin/env python3
"""Deterministic exact-rational audits for the M2 proof (stdlib only)."""
from fractions import Fraction as Q
from itertools import product


def union_moments(cells, n):
    p = Q(len(cells), n)
    i1 = [Q((a + 1) ** 2 - a ** 2, 2 * n**2) for a in cells]
    i2 = [Q((a + 1) ** 3 - a ** 3, 3 * n**3) for a in cells]
    return p, i1, i2


def check_projection():
    n = 10
    sets = projections = sharp = 0
    for mask in range(1, 1 << n):
        cells = [i for i in range(n) if mask >> i & 1]
        p, firsts, seconds = union_moments(cells, n)
        mu = sum(firsts) / p
        variance = sum(seconds) / p - mu * mu
        assert variance >= p * p / 12
        contiguous = cells == list(range(cells[0], cells[-1] + 1))
        assert (variance == p * p / 12) == contiguous
        sets += 1
        sharp += contiguous
        for f in ([Q((-1)**i * (i+1), 9) for i in cells],
                  [Q(i*i+1, 21) for i in cells]):
            mean_f = sum(f) / n / p
            cov_tf = sum(u*g for u, g in zip(firsts, f)) / p - mu*mean_f
            slope = cov_tf / variance
            remainder = (sum(g*g for g in f) / n / p
                         - mean_f*mean_f - variance*slope*slope)
            assert remainder >= 0
            for z, w in product((Q(-2, 3), Q(0), Q(3, 5)), repeat=2):
                risk = sum((g-z)**2/n + 2*(g-z)*w*u + w*w*v
                           for g, u, v in zip(f, firsts, seconds)) / p
                rhs = (mean_f-z+mu*w)**2 + variance*(slope+w)**2
                assert risk == rhs + remainder
                projections += 1
    assert sharp == n*(n+1)//2
    return sets, sharp, projections


def check_density_comparison():
    count = 0
    for cap in (Q(1, 3), Q(1), Q(2), Q(5)):
        for i, j in product(range(-16, 17), repeat=2):
            u, d = i*cap/16, Q(j, 16)
            exponent = ((u+d)**2-u*u)/2
            assert exponent == u*d+d*d/2
            assert exponent <= cap + Q(1, 2)
            count += 1
    return count


def check_balance():
    count = 0
    for g, c, rr in product((Q(1, 37), Q(1, 2), Q(1), Q(17, 3)), repeat=3):
        h2 = 2*rr/g
        critical = g*g/(4*c*rr)
        for n in (critical/2, critical, critical*2):
            assert (g <= rr/h2+c*n*h2) == (n >= critical)
            count += 1
    return count


if __name__ == "__main__":
    groups, sharp, proj = check_projection()
    likelihood, balance = check_density_comparison(), check_balance()
    print(f"{groups} query unions checked; {sharp} contiguous equality cases")
    print(f"{proj} exact projection decompositions")
    print(f"{likelihood} exact log-density-ratio checks")
    print(f"{balance} exact cutoff/balance checks")
