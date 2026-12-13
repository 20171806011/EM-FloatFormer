"""Independent exact tests of the permutation-invariance refinements."""
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt
import json

if not __debug__:
    raise RuntimeError("Run verification with assertions enabled.")


def distribution(t):
    """Integer masses under the high coin. Reverse to obtain the low-coin masses."""
    high = [1]
    for i in range(1, t + 1):
        a, b = divmod(high[-1] * 3 * (t - i + 1), i)
        assert b == 0
        high.append(a)
    assert sum(high) == 4 ** t
    return high


def forced_classes(t, w, i, j):
    # Direct equality graph on the *readouts*, allowing arbitrary extra hidden state.
    # A collision at cut w gives one edge for each suffix count, even for a rare word.
    root = list(range(t + 1))
    for u in range(t - w + 1):
        a, b = i + u, j + u
        assert root[b] == b
        root[b] = root[a]
    return root


def envelope(high, w, i, j):
    # Supremum of E_H f - E_L f over all [0,1] functions of the forced classes.
    t = len(high) - 1
    classes = forced_classes(t, w, i, j)
    totals = [0] * len(high)
    for k, group in enumerate(classes):
        totals[group] += high[k] - high[t - k]
    return sum(x for x in totals if x > 0)


def upper_ppm(num, den):
    # Conservative displayed upper endpoint in millionths. Every test uses the raw integer pair.
    return -((-num * 10**6) // den)


def averaged_collisions():
    rows = []
    for w in range(1, 4):
        t = 386 * w * w
        high = distribution(t)
        signals = [envelope(high, w, i, j) for i, j in combinations(range(w + 1), 2)]
        assert 3 * max(signals) <= 4 ** t
        rows.append(dict(T=t, width=w, collisions=len(signals),
                         max_report_gap_upper_ppm=upper_ppm(max(signals), 4 ** t)))
    return rows


def resonances():
    rows = []
    # Independently compare the shifted laws, then optimize all tests on the collision graph.
    for w in (1, 4, 9, 16):
        d = 4 * (isqrt(w) + 1) + 1024
        choices = {}
        for gap in range(1, w + 1):
            a = (w + d) // gap * gap
            assert a >= 1024 and 12 * a <= d * d and w + d <= a + gap
            choices.setdefault(a, []).extend((i, i + gap) for i in range(w + 1 - gap))
        largest, reflected, count = 0, 0, 0
        for a, pairs in choices.items():
            t = 4 * a
            high = distribution(t)
            low = high[::-1]
            den = 4 ** t
            shifted = [0] * (2 * a) + low
            delta = sum(max(0, y - shifted[k]) for k, y in enumerate(high))
            reflected = max(reflected, upper_ppm(delta, den))
            assert 4 * delta <= den
            for i, j in pairs:
                classes = forced_classes(t, w, i, j)
                for k in range(max(0, a - d), min(2 * a, a + d) + 1):
                    assert classes[k] == classes[k + 2 * a]
                signal = envelope(high, w, i, j)
                largest = max(largest, upper_ppm(signal, den))
                assert 3 * signal <= den
                count += 1
        assert count == w * (w + 1) // 2
        rows.append(dict(width=w, distinct_times=len(choices), collisions=count,
                         max_t=4 * max(choices), reflected_TV_upper_ppm=reflected,
                         largest_report_gap_upper_ppm=largest))
    return rows


def symmetric_prices(N):
    rows = []
    for t in range(N + 1):
        # Compute next conditional directly by compound counts, then cap the prefix count.
        a = distribution(t)
        h = [Q(3 * u + v, 4 * (u + v)) for u, v in zip(a, a[::-1])]
        prices = []
        for w in range(1, t + 2):
            labels = [min(k, w - 1) for k in range(t + 1)]
            read = h[:w - 1] + [(h[-1] + h[w - 1]) / 2]
            err = max(abs(h[k] - read[i]) for k, i in enumerate(labels))
            assert err == (h[-1] - h[w - 1]) / 2
            if t <= 8:
                prices.append(str(err))
        if t <= 8:
            rows.append(prices)
    return rows


def endpoint_risk(high, guesses):
    t = len(high) - 1
    # Reports are the endpoints 1/4 and 3/4. Direct evaluation eliminates conditional denominators.
    total = sum(abs((high[k] + high[t - k]) * (1 + 2 * g) -
                    (3 * high[k] + high[t - k])) for k, g in enumerate(guesses))
    return Q(total, 8 * 4 ** t)


def upper_checks():
    rows = []
    costs = []
    cases = list(range(36, 721)) + [899, 900, 1024, 1599, 1600, 2500, 4096, 6400, 10000]
    for t in cases:
        high = distribution(t)
        u = isqrt(t) + 1
        # At cut t the smallest capacity from this construction occurs at horizon T=t.
        cap = t // 4 + 2 * u + 37
        threshold = t + 5 * u
        guesses = [int(4 * min(k, cap - 1) >= threshold) for k in range(t + 1)]
        assert guesses == [int(4 * k >= threshold) for k in range(t + 1)]
        cost = endpoint_risk(high, guesses)
        assert cost <= Q(1, 16)
        costs.append(cost)
        if u < 20:
            continue
        g = t // (2 * (u // 20) + 1) + 1
        assert 0 < g <= 20 * u
        low = {k % g for k in range(t + 1) if abs(4 * k - t) < 5 * u}
        hi = {k % g for k in range(t + 1) if abs(4 * k - 3 * t) < 5 * u}
        assert not (low & hi)
        calls = [int((k % g) not in low) for k in range(t + 1)]
        modcost = endpoint_risk(high, calls)
        assert modcost <= Q(1, 16)
        if t in (361, 399, 400, 625, 1024, 1599, 1600, 2500, 4096, 10000):
            rows.append(dict(T=t, terminal_modulus=g, terminal_width=3 * g, every_cut_width=cap,
                             modulo_risk_upper_ppm=upper_ppm(modcost.numerator, modcost.denominator),
                             threshold_risk_upper_ppm=upper_ppm(cost.numerator, cost.denominator)))
    return {"checked_t": len(cases), "every_t_36_to_720": True,
            "max_threshold_loss": str(max(costs)), "rows": rows}


def polynomial_checks():
    # Coefficients in ascending powers of the formal variable.
    p = distribution(4)
    difference = [x - y for x, y in zip(p + [0, 0], [0, 0] + p[::-1])]
    factored = [0] * 7
    for i, x in enumerate([1, -3, 3, -1]):
        for j, y in enumerate([1, 15, 15, 1]):
            factored[i + j] += x * y
    assert difference == factored
    # Test the finite-difference identity on a full basis, not on sampled real functions.
    checks = 0
    for h in (0, 1):
        for t in range(1, 121):
            v, u = distribution(t), distribution(t - 1)
            if h == 0:
                v, u = v[::-1], u[::-1]
            for i in range(t + 1):
                delta = (u[i - 1] if i else 0) - (u[i] if i < t else 0)
                assert (4 * i - (1 + 2 * h) * t) * v[i] == 3 * t * delta
                checks += 1
            assert sum((4 * i - (1 + 2 * h) * t) ** 2 * a for i, a in enumerate(v)) == 3 * t * 4 ** t
    return {"four_bits_numerator": difference, "basis_identities": checks}


if __name__ == "__main__":
    print(json.dumps({"smooth": polynomial_checks(), "analytic_upper": upper_checks(),
                      "resonances": resonances(), "square_scale": averaged_collisions(),
                      "saturation_t0_to_8": symmetric_prices(48)}, sort_keys=True, indent=2))
