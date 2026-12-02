"""Independent checks of the common-denominator code. Python 3, standard library."""

from fractions import Fraction as F
from math import erfc, exp, factorial, floor, pi, sqrt


def nearest(x):
    """Nearest integer, resolving every half-integer tie upward."""
    return floor(x + F(1, 2))


def nearest_member(center, period, x):
    return center + period * nearest((x - center) / period)


def check_cosets():
    count = 0
    for radix in (7, 602):
        for p in (1, 2, 7, 19):
            for j in range(p + 1):
                t = F(j, p)
                for nz, nf in ((-31, 24), (23, -45), (-1, -1), (0, 0),
                               (3 * radix + 5, -2 * p * radix + 3)):
                    original = nz - t * nf
                    canonical = nz % radix - t * (nf % (p * radix))
                    translation = (original - canonical) / radix
                    assert translation.denominator == 1
                    assert translation == nz // radix - j * (nf // (p * radix))
                    for offset in (-F(3, 2), -F(1, 2), F(1, 3), F(1, 2), F(7, 2)):
                        x = original + offset * radix
                        actual = nearest_member(canonical, radix, x)
                        candidates = [original + k * radix for k in range(-3, 6)]
                        # Independent distance enumeration; larger lattice point wins a tie.
                        assert actual == min(candidates, key=lambda y: (abs(x - y), -y))
                        count += 1
    return count


def sample():
    r, p, j, radix = F(1, 1024), 7, 5, 602
    s, v, z = F(3, 8), F(4, 9), F(2, 9)  # affine target F(s) = s
    t, h = F(j, p), r / 8
    nz, nf = nearest(z / h), nearest(s / h)
    representative = h * (nz - t * nf)
    canonical = h * (nz % radix - t * (nf % (p * radix)))
    target = z - t * s
    q = r * nearest((z - v) / r)
    pilot = q + v - t * s  # fixed sample with G=0
    assert nearest_member(canonical, radix * h, pilot) == representative
    assert abs(representative - target) <= h
    return nz % radix, nf % (p * radix), (representative - target) / r


def check_risk():
    # At kappa=3, A=3/2+9|G|. Radix 602 puts the failure bound at |G| >= 4.
    radix, kappa = 602, 3
    c = (F(radix, 16) - F(13, 8)) / (3 * kappa)
    assert c == 4
    a, b = F(25, 8), 6 * kappa
    # Tail moments: integral_c^inf [1,x,x²] phi = [Q,phi,Q+c*phi].
    q = erfc(float(c) / sqrt(2)) / 2
    phi = exp(-float(c**2 / 2)) / sqrt(2 * pi)
    closed_form = 1 / 64 + 2 * ((float(a*a + b*b)) * q + float(2*a*b + b*b*c) * phi)
    # Independent exact-rational certificate via Q(c) <= phi(c)/c,
    # 2/sqrt(2*pi) < 1, and exp(8) > its degree-16 positive Taylor sum.
    exp_lower = sum(F(8**k, factorial(k)) for k in range(17))
    rational_upper = F(1, 64) + ((a*a + b*b) / c + 2*a*b + b*b*c) / exp_lower
    assert rational_upper < F(53, 100)
    assert closed_form < float(rational_upper)
    return closed_form, rational_upper


if __name__ == "__main__":
    print(f"Exact nearest-coset comparisons: {check_cosets()}")
    nz, nf, error = sample()
    print(f"Affine example: residues ({nz}, {nf}), signed error / r = {error}")
    closed_form, bound = check_risk()
    print(f"Uniform normalized risk upper bound (Gaussian formula): {closed_form:.12f}")
    print(f"Exact rational majorant: {bound} < 53/100")
