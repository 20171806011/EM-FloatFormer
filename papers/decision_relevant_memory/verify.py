"""Reproduce the finite-mixture decisions and the wrapped-sensor risk calculations.

Usage: python -B verify.py [--fresh 3/8]
No external packages or data files are required. Probabilities in the finite
model use rational arithmetic. Gaussian integrals use deterministic quadrature.
"""

import argparse
from fractions import Fraction
import json
from itertools import combinations, product
from math import erfc, exp, fsum, inf, isclose, isfinite, log, pi, sqrt


def check(condition, message):
    if not condition:
        raise ValueError(message)


def channel(correct, state, report):
    return correct if state == report else (1 - correct) / 3


def enumerate_mixture(fresh):
    """Enumerate P(theta,y,z), optimizing the action separately for each (y,z)."""
    first = Fraction(7, 10)
    second = Fraction(17, 20)
    copy = Fraction(1, 4)
    unrelated = 1 - copy - fresh
    check(0 <= fresh <= 1 - copy, "fresh fraction must lie between 0 and 3/4")
    total = Fraction(0)
    accuracy = Fraction(0)
    loss_terms = []
    for y in range(4):
        for z in range(4):
            joint = []
            for theta in range(4):
                late = (copy * (z == y) + unrelated / 4
                        + fresh * channel(second, theta, z))
                joint.append(channel(first, theta, y) * late / 4)
            mass = sum(joint)
            total += mass
            accuracy += max(joint)
            loss_terms.extend(-float(p) * log(float(p / mass)) for p in joint if p)
    check(total == 1, "enumerated joint masses do not sum to one")
    margin = fresh / 5 - Fraction(9, 80)
    check(accuracy == first + 3 * max(0, margin), "accuracy and hinge disagree")
    return {"fresh": str(fresh), "accuracy": str(accuracy), "nll_nats": fsum(loss_terms)}


def normal_density(z):
    return exp(-0.5 * z * z) / sqrt(2 * pi)


def normal_mass(lo, hi):
    """Probability in an interval, using survival probabilities in the right tail."""
    if lo > 0:
        return (erfc(lo / sqrt(2)) - erfc(hi / sqrt(2))) / 2
    return (erfc(-hi / sqrt(2)) - erfc(-lo / sqrt(2))) / 2


def endpoint_moment(z):
    return z * normal_density(z) if isfinite(z) else 0.0


def gaussian_moments(lo, hi):
    """Unnormalized zeroth, first, second standard normal moments on [lo,hi]."""
    mass = normal_mass(lo, hi)
    first = normal_density(lo) - normal_density(hi)
    second = mass + endpoint_moment(lo) - endpoint_moment(hi)
    return mass, first, second


def simpson(fn, lo, hi, panels):
    check(panels > 0 and panels % 2 == 0, "Simpson's rule needs even panel count")
    step = (hi - lo) / panels
    interior = fsum((4 if j % 2 else 2) * fn(lo + j * step) for j in range(1, panels))
    return (fn(lo) + fn(hi) + interior) * step / 3


def zero_bit_mmse(shift, sd, panels):
    """Integrate observation density times conditional variance, with uniform X.

    U=frac(X+shift) is uniform. At observed y, X is y-shift + sd*z + I{U<shift}
    with z=(U-y)/sd integrated between -y/sd and (1-y)/sd. Integrating
    the conditional variance directly avoids subtracting the final answer
    from E[X^2]. Outside the integration span the omitted contribution is
    bounded by P(|G|>10), since the target belongs to [0,1].
    """
    def variance_density(y):
        lo, split, hi = -y / sd, (shift - y) / sd, (1 - y) / sd
        density, z_first, z_second = gaussian_moments(lo, hi)
        wrapped_mass = normal_mass(lo, split)
        wrapped_first = normal_density(lo) - normal_density(split)
        first = sd * z_first + wrapped_mass
        second = sd**2 * z_second + 2 * sd * wrapped_first + wrapped_mass
        return second - first**2 / density

    knots = [-10 * sd, 0, shift, 1, 1 + 10 * sd]
    return fsum(simpson(variance_density, lo, hi, panels)
                for lo, hi in zip(knots, knots[1:]))


def one_bit_decoder_risk(sd, panels):
    """Achieved risk of the stated threshold bit plus clipped branch decoder.

    For a fixed source point, the first-channel bit and the return noise
    are independent. Integrate the squared error of each affine piece of
    the clipped return exactly in Gaussian moments, then integrate over X.
    This evaluates a particular code, not the optimal one-bit risk.
    """
    c = sd**3

    def conditional(x, initial_offset, return_offset):
        y0_mean = x + initial_offset
        y1_mean = x + return_offset
        p_one = erfc((0.5 - y0_mean) / (sd * sqrt(2))) / 2

        def piece(lo, hi, slope, intercept):
            # Write the decoded value as slope*y + intercept over this piece.
            mass, first, second = gaussian_moments((lo - y1_mean) / sd,
                                                   (hi - y1_mean) / sd)
            bias = slope * y1_mean + intercept - x
            noise = slope * sd
            return bias**2 * mass + 2 * bias * noise * first + noise**2 * second

        # On the two outside tails Uhat=clip(Y1) gives the same estimate 1/2.
        common = (piece(-inf, 0, 0, 0.5) + piece(0, 0.25, 1, 0.5)
                  + piece(0.75, 1, 1, -0.5) + piece(1, inf, 0, 0.5))
        middle_zero = piece(0.25, 0.5, 0, 0) + piece(0.5, 0.75, 1, -0.5)
        middle_one = piece(0.25, 0.5, 1, 0.5) + piece(0.5, 0.75, 0, 1)
        return common + (1 - p_one) * middle_zero + p_one * middle_one

    # At jumps, integrate each continuous one-sided formula on its own cell.
    cells = [(0, 0.5, c, 0.5), (0.5, 1 - c, c, -0.5), (1 - c, 1, c - 1, -0.5)]
    return fsum(simpson(lambda x: conditional(x, init, ret), lo, hi, panels)
                for lo, hi, init, ret in cells)


def wrapped_risks():
    # Published continuous-source optimal zero-bit risks at commit 06534bc.
    references = [(1/8, 0.0515096485559, 0.0135839827258),
                  (1/16, 0.0309145847925, 0.00368098927667),
                  (1/32, 0.0165992351984, 0.000950204233185)]
    rows = []
    for sd, half_ref, small_ref in references:
        def evaluate(panels):
            return (zero_bit_mmse(0.5, sd, panels), zero_bit_mmse(sd**3, sd, panels),
                    one_bit_decoder_risk(sd, panels))
        coarse = evaluate(512)
        half, small, one_bit = fine = evaluate(1024)
        check(max(abs(a - b) for a, b in zip(coarse, fine)) < 2e-10,
              "quadrature refinement changed an MSE by more than tolerance")
        check(abs(half - half_ref) < 1e-10 and abs(small - small_ref) < 1e-10,
              "zero-bit MMSE differs from the published continuous-prior benchmark")
        check(0 <= small <= sd**2 + sd**3 and 0 < one_bit < half, "risk bounds failed")
        rows.append({"s": sd, "zero_bit_half_shift": half, "zero_bit_small_shift": small,
                     "zero_bit_ratio": half / small, "one_bit_half_shift_achieved": one_bit})
    return rows


def check_shared_plans():
    """Exhaust the label sets in the three-history example."""
    half = Fraction(1, 2)
    posteriors = [(half, half, 0), (0, half, half), (half, 0, half)]
    best = []
    for budget in range(1, 4):
        accuracies = [sum(max(row[j] for j in labels) for row in posteriors) / 3
                      for labels in combinations(range(3), budget)]
        best.append(max(accuracies))
    check(best == [Fraction(1, 3), half, half], "decision-table cover example")
    return [str(x) for x in best]


def bessel_zero(x):
    """I0(x) via its positive series; only small arguments are used here."""
    term = value = 1.0
    for k in range(1, 100):
        term *= (x / (2*k))**2
        value += term
        if term < 1e-16 * value:
            return value
    raise ArithmeticError("Bessel series failed to converge")


def phase_rows():
    cases = [((0.05, 0.05, -1.), -0.679503861), ((1., 1., -0.05), 1.669289424)]
    rows = []
    for observations, expected_sum in cases:
        signs = list(product((-1, 1), repeat=3))
        masses = [bessel_zero(2 * abs(1 + sum(s*z for s, z in zip(row, observations))))
                  for row in signs]
        means = [fsum(row[j]*mass for row, mass in zip(signs, masses)) / fsum(masses)
                 for j in range(3)]
        check(tuple(x > 0 for x in means) == (True, True, False), "phase hard votes")
        check(isclose(fsum(means), expected_sum, abs_tol=1e-8), "phase likelihood")
        rows.append({"observations": observations, "posterior_means": means,
                     "sum": fsum(means)})
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fresh", type=Fraction, help="additional rational fresh fraction")
    args = parser.parse_args()
    base = enumerate_mixture(Fraction(0))
    threshold = enumerate_mixture(Fraction(9, 16))
    above = enumerate_mixture(Fraction(5, 8))
    check(base["accuracy"] == threshold["accuracy"] == "7/10" and above["accuracy"] == "59/80",
          "accuracy at reference fractions failed")
    check(isclose(base["nll_nats"], 0.940448, abs_tol=5e-7)
          and isclose(threshold["nll_nats"], 0.765407, abs_tol=5e-7),
          "NLL at reference fractions failed")
    mixture = [base, threshold, above]
    if args.fresh is not None:
        mixture.append(enumerate_mixture(args.fresh))
    print(json.dumps({"three_history_accuracy": check_shared_plans(), "phase_rows": phase_rows(),
                      "finite_mixture": mixture, "wrapped_sensor": wrapped_risks()}, indent=2))


if __name__ == "__main__":
    main()
