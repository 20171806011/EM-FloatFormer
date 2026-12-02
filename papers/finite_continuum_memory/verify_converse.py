"""Replay the rational high-noise certificate in Appendix A using Python 3.

Adapted from research/m2_stein_closure/verify.py at repository commit
a5de4085c5e3e9613225421c58bed5d60c198231. This version extracts the
threshold computation and checks its unrounded upper bound.
"""

from fractions import Fraction as F
from math import ceil, floor, isqrt

SCALE = 10**18
RADIUS = F(21, 5)
LAYERS = 1536
MESH = 384


def ceildiv(x, y):
    return -(-x // y)


def exp_bounds(y):
    """Enclose exp(-y) in integer units, via alternating series and squaring."""
    z = y / 256
    assert 0 <= z <= 1
    term = partial = F(1)
    for k in range(1, 10):
        term *= -z / k
        partial += term
    lo = floor(SCALE * partial)
    hi = ceil(SCALE * (partial - term * z / 10))
    for _ in range(8):
        lo = lo * lo // SCALE
        hi = ceildiv(hi * hi, SCALE)
    return lo, hi


def normalization():
    """Bounds for 1/sqrt(2*pi), using Machin's arctangent identity."""
    def atan(inv):
        x = F(1, inv)
        lo = sum((-1)**j * x**(2*j+1) / (2*j+1) for j in range(12))
        return lo, lo + x**25 / 25
    a, b = atan(5)
    c, d = atan(239)
    low_pi, high_pi = 16*a-4*d, 16*b-4*c
    lo = isqrt(floor(SCALE**2 / (2*high_pi)))
    hi = isqrt(floor(SCALE**2 / (2*low_pi))) + 1
    return lo, hi


def overlap_encloser():
    """Simultaneous trapezoid enclosures of the Gaussian binary overlap."""
    mesh = MESH
    base = [exp_bounds(F(k*k, 2*mesh**2)) for k in range(8*mesh+1)]
    norm_lo, norm_hi = normalization()
    # integral_8^infty exp(-x^2/2) dx <= exp(-32)/8.
    tail = F(exp_bounds(F(32))[1], 8*SCALE)

    def bounds(radius):
        assert 0 <= radius <= 6
        pref_lo, pref_hi = exp_bounds(radius**2 / 8)
        step_lo, step_hi = exp_bounds(radius / (2*mesh))
        # h(x) = exp(-x^2/2)*2u/(1+u^2), u=exp(-radius*x/2).
        # 2u/(1+u^2) is increasing on [0,1].
        u_lo = u_hi = SCALE
        sum_lo = sum_hi = SCALE  # twice the composite trapezoid numerator at x=0
        for k, (g_lo, g_hi) in enumerate(base[1:], 1):
            u_lo = u_lo * step_lo // SCALE
            u_hi = min(SCALE, ceildiv(u_hi * step_hi, SCALE))
            f_lo = (2*g_lo*u_lo*SCALE) // (SCALE**2 + u_lo*u_lo)
            f_hi = ceildiv(2*g_hi*u_hi*SCALE, SCALE**2 + u_hi*u_hi)
            weight = 1 if k == 8*mesh else 2
            sum_lo += weight * f_lo
            sum_hi += weight * f_hi
        # |h''| <= 1 + radius + radius^2/4: both |(x^2-1) exp(-x^2/2)|
        # and x exp(-x^2/2) are <=1, |sech'| and |sech''| are <=1.
        err = F(8, 12*mesh**2) * (1 + radius + radius**2/4)
        integral_lo = F(sum_lo, 2*mesh*SCALE) - err
        integral_hi = F(sum_hi, 2*mesh*SCALE) + err + tail
        lo = floor(integral_lo * pref_lo * norm_lo / SCALE)
        hi = ceil(integral_hi * pref_hi * norm_hi / SCALE)
        assert 0 < lo < hi
        return lo, hi

    return bounds


def upper_sqrt(value):
    """A rational upper enclosure, including exact square arguments."""
    return F(isqrt(floor(SCALE**2 * value)) + 1, SCALE)


def ray_check(enclose):
    delta = RADIUS / LAYERS
    # For V(x)=(d-x)H(x), |V''|<8 on [0,4.2]. Subtract delta^2
    # at nonterminal nodes. On the final cell |H'|<1 handles its zero endpoint.
    heights = []
    for j in range(LAYERS):
        x = j * delta
        lo, _ = enclose(x)
        heights.append((RADIUS-x) * F(lo, SCALE) - delta**2)
    heights.append(F(0))
    slopes = [(a-b)/delta for a, b in zip(heights, heights[1:])]
    assert min(slopes) > 0
    n = max(range(1, LAYERS+1), key=lambda k: (heights[0]-heights[k])/k)
    pooled = (heights[0]-heights[n])/(n*delta)
    assert all(heights[0]-heights[k] <= pooled*k*delta for k in range(1, n+1))
    slopes[:n] = [pooled] * n
    upper = delta/RADIUS**2 * sum(upper_sqrt(24/slope) for slope in slopes)

    return n, upper


if __name__ == "__main__":
    pooled_layers, upper = ray_check(overlap_encloser())
    threshold = F("2.289981080")
    assert pooled_layers == 495
    assert upper == F(923320371072429930289, 403200000000000000000)
    assert upper < threshold
    print(f"Pooled radial layers: {pooled_layers} of {LAYERS}")
    print(f"Rational upper enclosure: {upper}")
    print(f"Strict margin below {float(threshold):.9f}: {threshold - upper}")
