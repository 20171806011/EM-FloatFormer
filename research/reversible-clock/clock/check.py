#!/usr/bin/env python3
"""Independent floating-point regressions of M1/M2, with rational identity checks.

The inequalities and sharpness are proved in theory.md. This script exercises
the formulas and their degenerate cases. It does not prove real arithmetic.
"""
from fractions import Fraction as Q
from itertools import product
from math import inf, isclose, sqrt


def fixed(alpha, power, deadline):
    """Evaluate a nonempty path at a finite, positive deadline."""
    def periods(price):
        return [sqrt(a / (p + price)) if p + price else inf
                for a, p in zip(alpha, power)]

    price = 0.
    ts = periods(price)
    if sum(ts) > deadline:
        lo = 0.
        hi = (sum(sqrt(a) for a in alpha) / deadline) ** 2
        for _ in range(90):
            mid = (lo + hi) / 2
            if sum(periods(mid)) > deadline:
                lo = mid
            else:
                hi = mid
        price = hi
        ts = periods(price)
    return price, ts, sum(a / t + p * t for a, p, t in zip(alpha, power, ts))


def check(alpha, power, deadline):
    price, periods, value = fixed(alpha, power, deadline)
    n, a_sum, p_sum = len(alpha), sum(alpha), sum(power)
    u = min(deadline / n, sqrt(a_sum / p_sum) if p_sum else inf)
    mu = max(0., (a_sum / u**2 - p_sum) / n)
    uniform = a_sum / u + p_sum * u
    upper = 2 * (sqrt(a_sum * (p_sum + n * mu))
                 - sum(sqrt(a * (p + mu)) for a, p in zip(alpha, power)))
    tol = 1e-10 * max(1., uniform)
    assert sum(periods) <= deadline + tol
    assert abs(price * (deadline - sum(periods))) <= tol
    assert -tol <= uniform - value <= upper + tol
    gap = sum((p + price) * (u - t)**2 / u for p, t in zip(power, periods))
    gap += price * (deadline - n * u)
    assert abs(gap - (uniform - value)) <= tol
    if len(set(alpha)) == 1 and p_sum > 0:
        bound = sqrt(n * p_sum) / sum(sqrt(p) for p in power)
        assert uniform <= value * bound + tol


def main():
    count = 0
    for a in product((0.25, 1., 4.), repeat=3):
        for p in product((0., 0.5, 4.), repeat=3):
            for d in (0.5, 3., 30.):
                check(a, p, d)
                count += 1

    # A binding nonconstant power/alpha example with uniform optimal periods.
    lam, s = Q(3, 2), Q(2, 3)
    power = [Q(0), Q(1), Q(5)]
    alpha = [(p + lam) * s**2 for p in power]
    ts = [Q(1, 3), Q(1, 2), Q(3, 4)]
    energy = lambda periods: sum(a / t + p * t for a, p, t in zip(alpha, power, periods))
    gap = sum((p + lam) * (t - s)**2 / t for t, p in zip(ts, power))
    gap += lam * (3 * s - sum(ts))
    assert gap == energy(ts) - energy([s] * 3) > 0
    assert isclose(fixed(alpha, power, 2.)[0], float(lam))

    # Zero retention, with unequal coefficients and a finite deadline.
    price, times, value = fixed([1., 4.], [0., 0.], 3.)
    assert isclose(price, 1.) and isclose(value, 3.)
    assert all(isclose(x, y) for x, y in zip(times, [1., 2.]))
    assert fixed([1.], [4.], 0.5) == (0., [0.5], 4.)
    print(f"M1/M2 {count} deterministic numerical cases and exact rational identity passed.")


if __name__ == "__main__":
    main()
