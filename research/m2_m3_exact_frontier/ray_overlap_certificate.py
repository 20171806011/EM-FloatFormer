"""Integer-only lower Riemann certificate for the two-Gaussian overlap at d=5/2."""

SCALE = 10**24
HALVINGS = 24


def ceil_div(a, b):
    return (a + b - 1) // b


def exp_bounds(numerator, denominator):
    """Bound SCALE*exp(-numerator/denominator) using 1-x <= exp(-x) <= 1/(1+x)."""
    denom = denominator * 2**HALVINGS
    assert 0 <= numerator <= denom
    lower = SCALE * (denom - numerator) // denom
    upper = ceil_div(SCALE * denom, denom + numerator)
    for _ in range(HALVINGS):
        lower = lower * lower // SCALE
        upper = ceil_div(upper * upper, SCALE)
    return lower, upper


def certificate():
    steps = 2048
    total = 0
    for k in range(1, 8 * steps + 1):
        # x=k/steps. Both numerator exponent and denominator exponent are nonnegative.
        numerator_lower, _ = exp_bounds(2*k*k + 5*k*steps, 4*steps*steps)
        _, denominator_exp_upper = exp_bounds(5*k, 2*steps)
        total += (2 * SCALE * numerator_lower) // (SCALE + denominator_exp_upper)
    prefactor_lower, _ = exp_bounds(25, 32)
    # sqrt(2*pi) < sqrt(44/7) < 627/250. The integrand is positive and decreasing.
    overlap_lower = 250 * prefactor_lower * total // (627 * SCALE * steps)
    # H(5/2) > 24 / ((5/2)^2 * (501/100)^2).
    assert overlap_lower * 25 * 501**2 > SCALE * 24 * 4 * 100**2
    print(f"H(5/2) >= {overlap_lower}/{SCALE}")
    print("sqrt(24)/((5/2)*sqrt(H(5/2))) < 501/100")


if __name__ == "__main__":
    certificate()
