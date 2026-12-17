"""Two explicit clean line traversals. Run with Python 3.9+ (standard library)."""
from collections import Counter
from fractions import Fraction as F
from math import isqrt, sqrt

GRID = 10**14


def moves(n):
    if n < 4:
        raise ValueError("the stated family uses N >= 4")
    up = list(range(3, n + 1))
    down = list(range(n - 1, 2, -1))
    return ([1, 2] + up + down + [2, 1],
            [1, 2, 1] + up + down + [1, 2, 1])


def replay(n, path):
    live = set()
    peak = 0
    costs = []
    for j in path:
        assert 1 <= j <= n and (j == 1 or j - 1 in live)
        old = len(live)
        live.symmetric_difference_update([j])
        peak = max(peak, len(live))
        costs.append(F(old + len(live), 2))
    assert live == {n}
    return peak, costs


def sqrt_bounds(x):
    """Outward exact rational bounds by the integer square root."""
    x = F(x)
    k = isqrt((x.numerator * GRID**2) // x.denominator)
    lower, upper = F(k, GRID), F(k + 1, GRID)
    assert lower**2 <= x <= upper**2
    return lower, upper


def slack_time(costs):
    pairs = [sqrt_bounds(1 / m) for m in costs]
    return sum(lo for lo, hi in pairs), sum(hi for lo, hi in pairs)


def energy_bounds(costs, deadline):
    """Dual lower and feasible primal upper at any rational price guess."""
    deadline = F(deadline)
    # Floating point proposes a price only. Neither bound trusts its accuracy.
    p = [float(m) for m in costs]

    def time(lam):
        return sum(1 / sqrt(m + lam) for m in p)

    lower, upper = 0.0, 1.0
    while time(upper) > deadline:
        upper *= 2
    for _ in range(65):
        mid = (lower + upper) / 2
        if time(mid) > deadline:
            lower = mid
        else:
            upper = mid
    lam = F(round(lower * GRID), GRID)
    dual = 2 * sum(sqrt_bounds(m + lam)[0] for m in costs) - lam * deadline
    times = [sqrt_bounds(1 / (m + lam))[0] for m in costs]
    scale = min(F(1), deadline / sum(times))
    times = [t * scale for t in times]
    assert min(times) > 0 and sum(times) <= deadline
    primal = sum(1 / t + m * t for t, m in zip(times, costs))
    assert dual <= primal
    return dual, primal


def check():
    for n in range(4, 81):
        a, b = moves(n)
        pa, ma = replay(n, a)
        pb, mb = replay(n, b)
        assert (len(a), len(b), pa, pb) == (2*n-1, 2*n+1, n, n-1)
        counts = Counter(ma)
        counts.update({F(3, 2): 2, F(5, 2): 2, F(2*n-1, 2): -2})
        assert +counts == Counter(mb)
        negative = (2*n-9 > 0 and (2*n-9)**2 > 60)
        assert negative == (n >= 9)

    n = 9
    a, b = moves(n)
    costs = [replay(n, path)[1] for path in (a, b)]
    for name, path, ms, time_reported, energy_reported in zip(
        "AB", (a, b), costs, (9378, 11589), (70802, 70363)
    ):
        tt = slack_time(ms)
        ee = energy_bounds(ms, 12)
        for bounds, reported in ((tt, time_reported), (ee, energy_reported)):
            assert F(2*reported-1, 2000) < bounds[0] <= bounds[1] < F(2*reported+1, 2000)
        assert tt[1] < 12
        length = len(ms)
        total_power = sum(ms)
        assert length**3 < 12**2 * total_power
        uniform_square = 4 * length * total_power
        assert uniform_square == {"A": 5474, "B": 5434}[name]
        gain_fraction = 1 - float(ee[1]) / sqrt(float(uniform_square))
        print(f"{name}: best uniform E=sqrt({uniform_square}); adaptive saving={100*gain_fraction:.6f}%")
        print(f"{name}: {len(path)} steps, peak {replay(n,path)[0]}, "
              f"T={float(tt[0]):.10f}, E={float(ee[0]):.10f}")

    for deadline, winner in (("10.05076726", "A"), ("10.05076727", "B")):
        x, y = [energy_bounds(ms, F(deadline)) for ms in costs]
        assert x[1] < y[0] if winner == "A" else y[1] < x[0]
        print(f"D={deadline}: {winner} wins by disjoint rational energy intervals")


if __name__ == "__main__":
    check()
