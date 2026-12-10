"""Replay the Gaussian enclosure plus the rational constants of MULTIPOINT.md."""
from fractions import Fraction as F
from itertools import product
from math import exp, factorial, pi, sqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "m2_stein_closure"))
from verify import overlap_encloser, pair_barrier


def exact_check():
    cover = pair_barrier(overlap_encloser())
    a2h = F(cover["upper_times_1e6_ceil"], 10**6)
    assert a2h / 2 < F(7, 10)**2
    suffix, box = F(12, 4095), F(1, 10**6)
    assert 12 * (1 - F(1, 4095)) > 11 > 2 * (5 + box)
    soft = F(7, 10) + 36 * (suffix + box) + suffix
    assert soft < F(81, 100)
    assert 2 * box + 12 + suffix < 14
    assert (2 + F(14, 5))**2 < 24
    exp_lower = sum(F(25, 2)**j / factorial(j) for j in range(23))
    assert exp_lower > 10**5
    tail = F(24 * 11, 10**5)
    assert F(81, 100)**2 + tail < F(82, 100)**2
    assert F(27, 19) < F(6, 5)**2  # (3/D)^2
    assert F(82, 100) * F(6, 5) + F(4, 10**7) < 1
    for b in (2, 8, 1024):
        k = 256*b
        width = 2*b*k
        delta = F(4, width**2 + 4)
        assert 144*b**2*105*F(5, k)**6 < delta/4
        assert (1+delta/16)**2*(1-delta/2) <= 1-delta/4
        assert 2*F(1, 256) < F(1, 64)
        print(f"general radix: b={b} K={k} W={width} delta={delta}")
    print("sup x^2 H(x) <=", a2h)
    print("oracle RMS upper =", soft, "; tail second moment upper =", tail)


def posterior(a, y):
    e = a * (y - a/2)
    if e < 0:
        w = exp(e)
        return a*w/(1+w)
    return a/(1+exp(-e))


def finite_diagnostic():
    # Dimensionless projected means, including the all-coarse and all-fine cases.
    words = list(product((0, 1), repeat=3))
    values = [sum(b * 4096**j for j, b in enumerate(word)) for word in words]
    worst, pairs = 0., 0
    for amp in (0., 1e-8, 1e-6, 0.001, 0.003, 0.01, 0.5, 2.5, 11.99, 12., 17.):
        amplitudes = [amp * 4096**j for j in range(3)]
        a = max((v for v in amplitudes if v < 12), default=0.)
        points = [amp * n for n in values]
        prefixes = [sum(b*v for b, v in zip(word, amplitudes) if v >= 12)
                    for word in words]
        for point in points:
            moment = 0.
            for j in range(1200):
                g = (j + .5)/100 - 6
                y = point + 1.e-6 + g
                near = min(range(len(points)), key=lambda i: abs(points[i]-y))
                c = prefixes[near]
                loss = (c + posterior(a, y-c) - point)**2
                moment += loss * exp(-g*g/2) / (100*sqrt(2*pi))
            worst = max(worst, moment)
            pairs += 1
    assert worst < .82**2
    print(f"midpoint diagnostic: {pairs} state-scale pairs, maximum squared error {worst:.9f}")


if __name__ == "__main__":
    exact_check()
    finite_diagnostic()
