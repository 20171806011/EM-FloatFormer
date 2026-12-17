"""Rational upper bound on the risk cost of inverse-overlap weighting."""
from fractions import Fraction as F
from math import ceil
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "m2_stein_closure"))
from verify import SCALE, overlap_encloser, upper_sqrt


def check():
    d = F(171, 50)
    eta = F(1, 100000)
    layers = 256
    step = d / layers
    # Twice differentiating H(x)=exp(-x^2/8) E[sech(xG/2)] / 2 and
    # using |sech'|, |sech''| <= 1 bounds |H''| by the following expression.
    radius = d + eta
    assert (radius**2 / 16 + radius / 4 + F(1, 2)) / 2 < 2
    correction = step**2 / 4
    bounds = overlap_encloser()
    inverse = []
    for j in range(layers + 1):
        lo, _ = bounds(eta + j * step)
        height = F(lo, SCALE) - correction
        assert height > 0
        # H dominates the chord of corrected heights. Convexity of 1/x
        # then bounds 1/H by the chord of their reciprocals.
        inverse.append(F(ceil(SCALE / height), SCALE))
    cost = step * ((inverse[0] + inverse[-1]) / 2 + sum(inverse[1:-1]))
    threshold = F(16213, 10000)
    gap = threshold**2 * d**3 - 6 * cost
    assert gap > 0
    print(f"radius={d}  eta={eta}  quadrature_layers={layers}")
    print(f"integral_0^d 1/H(x+eta) dx <= {cost}")
    print(f"sqrt(6*integral/d^3) < {upper_sqrt(6 * cost / d**3)}")
    print(f"(16213/10000)^2*d^3 - 6*integral >= {gap} > 0")


if __name__ == "__main__":
    check()
