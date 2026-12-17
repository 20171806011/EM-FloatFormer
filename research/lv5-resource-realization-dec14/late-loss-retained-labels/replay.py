#!/usr/bin/env python3
"""Exact synthetic tests for late-loss retained-label budgets (standard library)."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
import json
from random import Random

ZERO, HALF, ONE = F(0), F(1, 2), F(1)


def pos(x):
    return max(ZERO, x)


def call(law, t):
    return sum((w * pos(x - t) for x, w in law), ZERO)


def prior(law):
    return sum((w * x for x, w in law), ZERO)


def checksum(law):
    assert all(ZERO <= x <= ONE and ZERO < w <= ONE for x, w in law)
    assert sum(w for _, w in law) == ONE


def gap_knots(raw_call, law):
    return sorted((t, raw_call(t) - call(law, t))
                  for t in ({ZERO, ONE} | {x for x, _ in law}))


def primal(knots):
    vals = [v / max(t, ONE - t) for t, v in knots]
    for (a, va), (b, vb) in combinations(knots, 2):
        if a < HALF < b:
            la, lb = 2 * (b - HALF) / (b - a), 2 * (HALF - a) / (b - a)
            assert la * a + lb * b == la * (ONE - a) + lb * (ONE - b) == ONE
            vals.append(la * va + lb * vb)
    return max(vals)


def dual(knots):
    # Independent vertex oracle for the nonnegative affine majorant.
    ineqs = [(ONE, ZERO, ZERO), (ZERO, ONE, ZERO)]
    ineqs += [(ONE - t, t, v) for t, v in knots]
    vals = []
    for (a, b, c), (d, e, f) in combinations(ineqs, 2):
        det = a * e - b * d
        if det:
            x, y = (c * e - b * f) / det, (a * f - c * d) / det
            if all(r * x + s * y >= v for r, s, v in ineqs):
                vals.append(x + y)
    return min(vals)


def metrics(raw_call, law):
    checksum(law)
    knots = gap_knots(raw_call, law)
    h, d = max(v for _, v in knots), primal(knots)
    assert min(v for _, v in knots) >= ZERO and h <= d <= 2 * h
    assert d == dual(knots), (knots, d, dual(knots))
    return h, d


def grid(n, spacing, center=HALF):
    return [(center + spacing * (i - F(n - 1, 2)), F(1, n)) for i in range(n)]


def binfactory(law):
    law = sorted(law)
    left, bands = ZERO, []
    for x, w in law:
        bands.append((left, left + w, x))
        left += w
    assert left == ONE

    @lru_cache(maxsize=None)
    def sub(u, v):
        return tuple((x, pos(min(v, b) - max(u, a))) for a, b, x in bands
                     if max(u, a) < min(v, b))

    return sub


def binmean(sub, u, v):
    assert u < v
    return prior(sub(u, v)) / (v-u)


def quantile_from_cuts(law, cuts):
    sub = binfactory(law)
    return [(binmean(sub, u, v), v-u) for u, v in zip(cuts, cuts[1:]) if u < v]


def matrix_quantize(law, matrix):
    assert len(law) == len(matrix)
    assert all(sum(row) == ONE and min(row) >= ZERO for row in matrix)
    out = []
    for probs in zip(*matrix):
        q = tuple((x, w * z) for (x, w), z in zip(law, probs))
        w = sum(v for _, v in q)
        if w:
            out.append((prior(q) / w, w))
    assert prior(out) == prior(law)
    return sorted(out)


def uniform_call(a, b, t):
    if t <= a:
        return (a + b) / 2 - t
    if t >= b:
        return ZERO
    return (b - t)**2 / (2 * (b - a))


def allocate(rng, rows, cols, draws):
    counts = [[0] * cols for _ in range(rows)]
    for row in counts:
        for _ in range(draws):
            row[rng.randrange(cols)] += 1
    return [[F(x, draws) for x in row] for row in counts]


def psi(x):
    return max(r * (x - r) for r in range(int(x) + 2))


def run():
    rng = Random(1261215)
    counts = dict(continuous_equal=0, continuous_stochastic=0,
                  divisible_grid=0, arbitrary_grid_stochastic=0,
                  quantile_dominance=0, greedy_caps=0, ternary_stochastic=0,
                  ternary_deterministic=0, density_rational=0)

    for span, m in product([F(1, 6), F(3, 5), F(1)], range(1, 13)):
        a, b = HALF - span / 2, HALF + span / 2
        enc = [(a + span * F(2*j + 1, 2*m), F(1, m)) for j in range(m)]
        assert metrics(lambda t: uniform_call(a, b, t), enc) == (span / (8*m*m), span / (4*m*m))
        counts["continuous_equal"] += 1

    for _ in range(124):
        span, n, m = rng.choice([F(1, 6), F(3, 5), F(1)]), rng.randrange(2, 19), rng.randrange(1, 10)
        a, b = HALF - span / 2, HALF + span / 2
        # Kernel constant on each of n equal input slices. Their exact conditional means
        # determine the posterior of a label; raw benchmark remains continuous.
        slices = [(a + span * F(2*j + 1, 2*n), F(1, n)) for j in range(n)]
        enc = matrix_quantize(slices, allocate(rng, n, m, rng.randrange(1, 12)))
        h, d = metrics(lambda t: uniform_call(a, b, t), enc)
        assert h >= span / (8*m*m) and d >= span / (4*m*m)
        counts["continuous_stochastic"] += 1

    for m, k in product(range(1, 10), range(1, 10)):
        n = m*k
        step = F(1, n+2)
        law = grid(n, step)
        enc = quantile_from_cuts(law, [F(i, m) for i in range(m+1)])
        h0 = step * (k*k//4) / (2*n)
        assert metrics(lambda t: call(law, t), enc) == (h0, 2*h0)
        counts["divisible_grid"] += 1

    for i in range(144):
        n, m = rng.randrange(2, 13), rng.randrange(1, 9)
        step = F(1, n+3)
        law = grid(n, step)
        enc = matrix_quantize(law, allocate(rng, n, m, rng.randrange(1, 12)))
        h, d = metrics(lambda t: call(law, t), enc)
        h0 = step * psi(F(n, m)) / (2*n)
        assert h >= h0 and d >= 2*h0
        counts["arbitrary_grid_stochastic"] += 1

        # Additional off-center and irregular atomic world: evaluate complete call
        # dominance at all breakpoints of both encoded laws, before checking D and H.
        values = sorted(rng.sample(range(1, 49), n))
        masses = [rng.randrange(1, 10) for _ in values]
        world = [(F(x, 50), F(q, sum(masses))) for x, q in zip(values, masses)]
        old = matrix_quantize(world, allocate(rng, n, m, rng.randrange(1, 12)))
        cuts = [ZERO]
        for _, w in old:
            cuts.append(cuts[-1] + w)
        new = quantile_from_cuts(world, cuts)
        assert sorted(w for _, w in old) == sorted(w for _, w in new)
        assert prior(old) == prior(new) == prior(world)
        for t in {ZERO, ONE} | {x for x, _ in old + new}:
            assert call(new, t) >= call(old, t)
        h0, d0 = metrics(lambda t: call(world, t), old)
        h1, d1 = metrics(lambda t: call(world, t), new)
        assert h0 >= h1 and d0 >= d1
        counts["quantile_dominance"] += 1

    for _ in range(72):
        n = rng.randrange(2, 8)
        values = sorted(rng.sample(range(1, 24), n))
        masses = [rng.randrange(1, 4) for x in values]
        q = sum(masses)
        world = [(F(x, 24), F(m, q)) for x, m in zip(values, masses)]
        sub = binfactory(world)

        # Each sampled cap creates an independent directed acyclic shortest-path
        # problem over all lattice cuts. Check greedy against its true path optimum.
        for mode in range(4):
            d = F(rng.randrange(0, 20), 96)
            slope = d * F(mode - 1, 2)

            @lru_cache(maxsize=None)
            def fits(i, j):
                if i == j:
                    return True
                u, v = F(i, q), F(j, q)
                m = binmean(sub, u, v)
                return call(sub(u, v), m) <= d / 2 + slope * (m - HALF)

            costs = [0] + [q + 1] * q
            for j in range(1, q + 1):
                costs[j] = min([costs[i] + 1 for i in range(j) if fits(i, j)] + [q + 1])
            greedy = [0]
            while greedy[-1] < q:
                i = greedy[-1]
                j = max(j for j in range(i, q + 1) if fits(i, j))
                if j == i:
                    break
                greedy.append(j)
            assert greedy[-1] == q and len(greedy) - 1 == costs[q]

            code = quantile_from_cuts(world, [F(i, q) for i in greedy])
            gknots = gap_knots(lambda t: call(world, t), code)
            assert all(v <= d / 2 + slope * (t - HALF) for t, v in gknots)
            assert primal(gknots) <= d
            counts["greedy_caps"] += 1

    for step in [F(1, 12), F(1, 5), F(2, 5), HALF]:
        law = grid(3, step)
        obj = lambda enc: metrics(lambda t: call(law, t), enc)
        for i in range(73):
            cut = F(i, 72)
            h, d = obj(quantile_from_cuts(law, [ZERO, cut, ONE]))
            assert h >= step / 9 and d >= 2 * step / 9
            if i == 36:
                assert (h, d) == (step / 9, 2 * step / 9)
            counts["ternary_stochastic"] += 1
        out = []
        for an in product([0, 1], repeat=3):
            matrix = [([ONE, ZERO] if a == 0 else [ZERO, ONE]) for a in an]
            out.append(obj(matrix_quantize(law, matrix)))
            counts["ternary_deterministic"] += 1
        assert tuple(map(min, zip(*out))) == (step / 6, step / (3 * (ONE + step)))
        assert step / (3 * (ONE + step)) >= 2 * step / 9
        assert (step / (3 * (ONE + step)) == 2 * step / 9) == (step == HALF)

    # Continuously biased world f(p)=C p, with rational moments and exact LP.
    a, b = F(9, 16), F(49, 64)
    c = 2 / (b*b - a*a)
    asymptotic = (b-a)**2 * c / 8
    assert asymptotic == (b-a) / (4 * (a+b))

    def biased_call(t):
        u = max(a, t)
        if u >= b:
            return ZERO
        return c * ((b**3 - u**3) / 3 - t * (b*b - u*u) / 2)

    for m in range(1, 25):
        w = (b-a) / m
        law = []
        for j in range(m):
            x, y = a + j*w, a + (j+1)*w
            mass = c * (y*y - x*x) / 2
            law.append((c * (y**3 - x**3) / (3 * mass), mass))
        _, d = metrics(biased_call, law)
        assert d == max(v/t for t, v in gap_knots(biased_call, law) if t)
        assert asymptotic * a/(a+w) <= m*m*d <= asymptotic * (a+w)/a
        counts["density_rational"] += 1

    result = {"exact_arithmetic": "fractions.Fraction (decimal-free)",
              "seed": 1261215, "suite_counts": counts, "status": "PASS"}
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    run()
