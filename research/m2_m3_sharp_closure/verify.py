"""Recompute the integer ray certificate and the finite numerical checks."""

import argparse
import json
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

import numpy as np
from scipy.integrate import quad
from scipy.optimize import linprog
from scipy.special import erfc

HERE = Path(__file__).resolve().parent
SCALE = 10**15
EXP_MESH = 4096
RADII_PER_UNIT = 64
INTEGRATION_MESH = 384
KAPPA_D = Fraction(409, 100)


def ceildiv(a, b):
    return -(-a // b)


def exponential_table(last):
    """Outward-rounded geometric enclosure at arguments k / EXP_MESH."""
    b = EXP_MESH
    den = 24 * b**4
    # Third and fourth alternating Taylor sums bound exp(-1/b).
    low_base = SCALE * (den - 24 * b**3 + 12 * b * b - 4 * b) // den
    high_base = ceildiv(SCALE * (den - 24 * b**3 + 12 * b * b - 4 * b + 1), den)
    low, high = [SCALE], [SCALE]
    for _ in range(last):
        low.append(low[-1] * low_base // SCALE)
        high.append(ceildiv(high[-1] * high_base, SCALE))
    return low, high


def gaussian_staircase():
    """Monotone strict lower bounds for H(j/R), at integer scale SCALE."""
    radii, mesh = RADII_PER_UNIT, INTEGRATION_MESH
    low, high = exponential_table(60 * EXP_MESH)
    values = []
    for j in range(1, 4 * radii + 1):
        total = 0
        for k in range(1, 8 * mesh + 1):
            # At x=k/mesh, numerator exp(-(x*x + d*x)/2), denominator 1+exp(-d*x).
            top_arg = ceildiv(
                EXP_MESH * (k * k * radii + j * k * mesh), 2 * mesh * mesh * radii
            )
            bottom_arg = EXP_MESH * j * k // (mesh * radii)
            total += 2 * SCALE * low[top_arg] // (SCALE + high[bottom_arg])
        pref = low[ceildiv(EXP_MESH * j * j, 8 * radii * radii)]
        # sqrt(2*pi) < 627/250 follows from pi < 22/7.
        values.append(250 * pref * total // (627 * SCALE * mesh))
    assert all(x >= y > 0 for x, y in zip(values, values[1:]))
    return values


def nested_certificate(weights):
    """Exclude all nonnegative cumulative masses using integer cubic minorants."""
    scale = SCALE
    mass_scale = 10**8
    c_num, c_den = KAPPA_D.numerator**2, 72 * KAPPA_D.denominator**2
    previous_mass = 0
    history = 0
    for j, weight in enumerate(weights, 1):
        if j > 1:
            history += (weights[j - 2] - weight) * previous_mass**3
        # M >= b+c*M^3 where b=2*d/3+c_num*history/(c_den*SCALE*mass_scale^3).
        # For c>0 the supremum of M-c*M^3 on M>=0 is 2/(3 sqrt(3c)).
        c = Fraction(c_num * weight, c_den * scale)
        b = Fraction(2 * j, 3 * RADII_PER_UNIT) + Fraction(
            c_num * history, c_den * scale * mass_scale**3
        )
        obstruction = 27 * c * b * b
        if obstruction > 4:
            return {
                "ray_product": str(KAPPA_D),
                "first_excluded_index": j,
                "radius": str(Fraction(j, RADII_PER_UNIT)),
                "strict_margin_times_1e9_floor": int((obstruction - 4) * 10**9),
                "last_mass_lower_times_1e8": previous_mass,
                "overlap_lower_times_1e15": weight,
            }
        # All feasible M obey each fixed-point iterate from a known lower bound.
        # Round down, so loop truncation can only weaken the conclusion.
        m = previous_mass
        for _ in range(400):
            next_m = int(mass_scale * (b + c * Fraction(m, mass_scale) ** 3))
            if next_m <= m:
                break
            m = next_m
        previous_mass = m
    raise ArithmeticError("the finite inequalities were not excluded")


def constellation_optima():
    """Find maximum separated subsets by the exact include/exclude recurrence."""
    records = []
    for p, gap in [(2, 2), (3, 2), (5, 1), (7, 2)]:
        us = sorted({0, 1, p * gap - 1, p * gap, 2 * p * gap})
        zs = list(range(2 * gap + 1))
        centers = [(u, z) for u in us for z in zs]
        neighbors = [0] * len(centers)
        for i, (u, z) in enumerate(centers):
            for k in range(i):
                v, w = centers[k]
                if any(
                    0 < abs(p * (z - w) - j * (u - v)) < p * gap for j in range(p + 1)
                ):
                    neighbors[i] |= 1 << k
                    neighbors[k] |= 1 << i

        @lru_cache(maxsize=None)
        def maximum(mask):
            if not mask:
                return 0
            bit = mask & -mask
            rest = mask ^ bit
            i = bit.bit_length() - 1
            return max(maximum(rest), 1 + maximum(rest & ~neighbors[i]))

        optimum = maximum((1 << len(centers)) - 1)
        cap = (1 + max(us) // (p * gap)) * (1 + max(zs) // gap)
        # The Cartesian progression with increments (p*gap, gap) realizes the cap.
        assert optimum == cap
        records.append(
            {
                "P": p,
                "gap": gap,
                "candidates": len(centers),
                "exact_maximum": optimum,
                "slab_bound": cap,
            }
        )
        maximum.cache_clear()
    return records


def score_identities():
    """Check the tangent oracle and the edges of its Fourier frequency cone."""
    count = 0
    for h in [Fraction(1, 8), Fraction(1, 32)]:
        for radius in [1, 3]:
            for bandwidth in [Fraction(1, 10), Fraction(1, 17)]:
                edge = 8 * h * radius / bandwidth
                for xi in [-edge, edge]:
                    for eta in [-2 * radius / bandwidth, 2 * radius / bandwidth]:
                        for derivative in [-2 * h, 2 * h]:
                            assert abs(xi + eta * derivative) >= abs(xi) / 2
                            count += 1
    s, v, z = Fraction(1, 3), Fraction(2, 5), Fraction(3, 7)
    d, intercept, remainder = Fraction(8, 3), Fraction(4, 5), Fraction(1, 31)
    for j in range(24):
        t = Fraction(j, 23)
        q = z - d * v - t * remainder
        assert q + d * (v - t * s) - t * intercept == z - t * (
            d * s + intercept + remainder
        )
        slope = Fraction(j + 1, 25)
        c, xi, eta = d / slope, Fraction(3, 7), Fraction(8, 13)
        assert slope * (xi - c * eta) + d * eta == slope * xi
    # A discontinuous affine-by-pieces readout exercises both hinges and jumps.
    # Gaussian smoothing of a translated hinge has derivative Phi; a jump gives phi.
    sigma = 0.7
    knots = (-1.1, 0.4)
    jumps = (0.5, -0.3)
    hinges = (0.8, -1.3)
    for mean in (-1.1, -0.7, 0.0, 0.4, 1.7):
        cuts = [-np.inf, *[(a - mean) / sigma for a in knots], np.inf]

        def moment(order, score=False):
            def integrand(g):
                x = mean + sigma * g
                value = 0.2 * x + sum(
                    v * max(0, x - a) + b * (x >= a)
                    for a, v, b in zip(knots, hinges, jumps)
                )
                return (
                    value**order
                    * (g if score else 1)
                    * np.exp(-g * g / 2)
                    / np.sqrt(2 * np.pi)
                )

            return sum(
                quad(integrand, left, right, epsabs=1e-12)[0]
                for left, right in zip(cuts, cuts[1:])
            )

        derivative = 0.2
        for a, v, b in zip(knots, hinges, jumps):
            x = (mean - a) / sigma
            derivative += v * erfc(-x / np.sqrt(2)) / 2 + b * np.exp(-x * x / 2) / (
                sigma * np.sqrt(2 * np.pi)
            )
        assert abs(moment(1, score=True) - sigma * derivative) < 1e-10
        assert moment(2) - moment(1) ** 2 >= (sigma * derivative) ** 2 - 1e-12
    return {
        "frequency_cone_corners": count,
        "oracle_and_jacobian_identities": 24,
        "piecewise_score_checks": 5,
    }


def diagnostic_checks(weights):
    # Independent floating quadrature for the certified Gaussian lower staircase.
    margins = []
    for j, w in enumerate(weights, 1):
        d = j / RADII_PER_UNIT
        val = (
            np.exp(-d * d / 8)
            / np.sqrt(2 * np.pi)
            * quad(
                lambda x: np.exp(-x * x / 2) / np.cosh(d * x / 2), 0, 12, epsabs=1e-12
            )[0]
        )
        margins.append(val - w / SCALE)
    assert 0 < min(margins) <= max(margins) < 0.003
    d2 = quad(lambda s: np.exp(s) * (1 + np.exp(s)) ** 2, 0, np.log(2))[0]
    assert abs(d2 - 19 / 3) < 1e-12

    # For arbitrary k of P query indices, minimize squared centered dispersion.
    # A minimum is attained at the sample mean, on the lattice (P*k)^(-1) Z.
    # For fixed center, selecting the k smallest coefficients solves the subset LP.
    variance_tests = []
    for p, k in [(7, 3), (11, 5), (16, 8), (19, 12)]:
        indices = np.arange(p)
        scores = (k * indices - np.arange(k * (p - 1) + 1)[:, None]) ** 2
        optimal = int(np.min(np.sum(np.sort(scores, axis=1)[:, :k], axis=1)))
        verified = Fraction(optimal, p * p * k**3)
        assert verified == Fraction(k * k - 1, 12 * p * p)
        test_center = int(k * (k - 1) // 2)
        lp = linprog(
            scores[test_center],
            A_eq=np.ones((1, p)),
            b_eq=[k],
            bounds=(0, 1),
            method="highs",
        )
        assert lp.success and abs(lp.fun - optimal) < 1e-7
        variance_tests.append([p, k, str(verified)])

    # Exact midpoint/residue lift for every tested query, including negative aliases.
    residue_count = 0
    for p in [3, 8, 17, 29]:
        for modulus in [5, 16]:
            for j in range(p + 1):
                for z in [-37, 0, 26]:
                    for u in [-101, 0, 443]:
                        residual = (
                            p * z
                            - j * u
                            - (p * (z % modulus) - j * (u % (p * modulus)))
                        )
                        assert residual % (p * modulus) == 0
                        residue_count += 1

    # Critical window count from the unique intersection of the two exponents.
    balances = {}
    for case, exponent, cost in [
        ("curved", Fraction(3, 2), Fraction(3, 4)),
        ("affine", Fraction(1), Fraction(1, 2)),
    ]:
        gamma = (2 - exponent) / (1 + cost)
        n = 2 - gamma
        assert n == exponent + cost * gamma
        balances[case] = {"strip_exponent": str(gamma), "bit_slope": str(n / 2)}
    for r in [2.0**-n for n in [16, 32, 64, 128]]:
        for e in [0, min(0.25, r**0.2), 0.125, 0.25]:
            p = max(2 * e, r ** (2 / 7))
            assert p / 2 + (1 - p) * (1 + e) <= 1 + 1e-14

    grids = []
    for k in [Fraction(1, 32), Fraction(1, 8), Fraction(3, 16), Fraction(1, 4)]:
        lower = Fraction(7, 8) + k / 2
        upper = min(Fraction(1), Fraction(7, 8) + k)
        assert lower <= upper
        grids.append([str(k), str(lower), str(upper)])
    # W=sigma*sqrt(log(1/r))/4. These are exactly the two exponential losses
    # in the midpoint transfer and in extension of the coarse rectangles.
    assert 1 - Fraction(1, 2 * 16) == Fraction(31, 32) > Fraction(1, 2)
    assert 1 - Fraction(2, 16) == Fraction(7, 8) > Fraction(1, 2)
    guard_checks = 0
    for exponent in [16, 32, 64, 128, 256, 512]:
        r = 2.0**-exponent
        delta = r / 32
        guard = np.sqrt(8 * np.log(np.e / r))
        period_lower = 128 * np.sqrt(r) * np.sqrt(np.log(np.e / r))
        err_fraction = 1 / 16 + 1 / 64 + (delta + 3 * np.sqrt(r) * guard) / period_lower
        assert err_fraction < 0.5
        assert (delta / r) ** 2 + 16 * (erfc(guard / np.sqrt(2)) / r) / r < 1
        guard_checks += 1
    return {
        "pinned_D1_squared": "19/3",
        "variance_minima": variance_tests,
        "residue_identities": residue_count,
        "critical_window": balances,
        "grid_exponents": grids,
        "guard_scales": guard_checks,
        "constellations": constellation_optima(),
        "score": score_identities(),
        "quadrature_above_every_certified_lower": True,
    }


def compute():
    weights = gaussian_staircase()
    return {
        "certificate": nested_certificate(weights),
        "checks": diagnostic_checks(weights),
        "ray_mesh": {
            "radius_denominator": RADII_PER_UNIT,
            "radius_count": len(weights),
            "quadrature_denominator": INTEGRATION_MESH,
            "quadrature_end": 8,
            "exp_mesh": EXP_MESH,
            "rounding_scale": SCALE,
        },
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare without writing")
    args = parser.parse_args()
    result = compute()
    path = HERE / "results.json"
    if args.check:
        if json.loads(path.read_text(encoding="utf-8")) != result:
            raise SystemExit("results.json differs from the recomputation")
        print("PASS: integer certificate and numerical checks")
    else:
        path.write_text(
            json.dumps(result, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
        )
        print("Wrote results.json")
    print(json.dumps(result["certificate"], sort_keys=True))


if __name__ == "__main__":
    main()
