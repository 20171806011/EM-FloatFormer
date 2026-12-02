"""Exact lower enclosure of the flat-profile tent moment at physical bin width eta*sigma."""

import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "m2_stein_closure"))
from verify import SCALE, overlap_encloser, upper_sqrt


def lower_moment(d, eta, n, enclose):
    step = d / n
    # H(x) = exp(-x^2/8) E[sech(xG/2)]/2. On [0, d+eta],
    # |H''| <= (x^2/16+1/4+x/4+1/4)/2 < 2, from |sech'|,|sech''|<=1.
    radius = d + eta
    assert (radius**2 / 16 + radius / 4 + Fraction(1, 2)) / 2 < 2
    error = step**2 / 4  # usual two-point interpolation error: sup |H''| step^2/8
    heights = [Fraction(enclose(j * step + eta)[0], SCALE) - error for j in range(n + 1)]
    assert min(heights) > 0
    # Antiderivative of x^p (d-x).
    def primitive(x, p):
        return d * x**(p+1) / (p+1) - x**(p+2) / (p+2)

    total = Fraction(0)
    for j, (left, right) in enumerate(zip(heights, heights[1:])):
        a = j * step
        b = a + step
        slope = (right - left) / step
        area = primitive(b, 2) - primitive(a, 2)
        first = primitive(b, 3) - primitive(a, 3)
        total += left * area + slope * (first - a * area)
    return total


if __name__ == "__main__":
    enclose = overlap_encloser()
    d = Fraction(11, 2)
    eta = Fraction(1, 100000)
    n = 1024
    moment = lower_moment(d, eta, n, enclose)
    threshold = Fraction(1933, 1000)
    upper = upper_sqrt(d**2 / moment)
    print(f"d={d}, eta={eta}, subintervals={n}")
    print(f"J_eta >= {moment}")
    print(f"d/sqrt(J_eta) < {upper}")
    print(f"(1933/1000)^2 * J_eta - d^2 >= {threshold**2 * moment - d**2}")
    assert upper < threshold
