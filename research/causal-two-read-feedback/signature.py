"""Independent checks of signed mixed moments and seven score probes."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import isqrt

from raw import Frame, SIGNS, circle, dot


def system(a, b):
    """Exact Gaussian elimination. The input is not assumed symmetric."""
    n = len(a)
    rows = [list(map(Q, row)) + [Q(y)] for row, y in zip(a, b)]
    assert all(len(row) == n+1 for row in rows)
    for j in range(n):
        p = next((i for i in range(j, n) if rows[i][j]), None)
        if p is None:
            return None
        rows[j], rows[p] = rows[p], rows[j]
        rows[j] = [v/rows[j][j] for v in rows[j]]
        for i in range(n):
            if i != j:
                rows[i] = [s-rows[i][j]*t for s, t in zip(rows[i], rows[j])]
    return tuple(r[-1] for r in rows)


def sqrt_q(y):
    x = Q(isqrt(y.numerator), isqrt(y.denominator))
    assert x*x == y
    return x


def recover(rows, squares):
    """The signs are unknown. Recover every compatible real table."""
    assert len(rows) == len(squares)
    roots = [sqrt_q(y) for y in squares[:4]]
    candidates = set()
    for signs in product(SIGNS, repeat=4):
        p = system(rows[:4], [x*s for x, s in zip(roots, signs)])
        assert p is not None
        if all(dot(row, p)**2 == y for row, y in zip(rows, squares)):
            candidates.add(p)
    return candidates


def expansion(frame):
    vx, vy = frame.v
    u, v, w = frame.d
    r, s, z = frame.h
    return ((u*vx-r*vy, u*vy+r*vx), frame.g[1:],
            (v*vx-s*vy, v*vy+s*vx, w*vx-z*vy, w*vy+z*vx))


def check_signature():
    original = Frame(circle(Q(1, 2)), (0, 3, -2), (6, 2, 1), (1, -2, -2))
    flipped = Frame(original.v, original.g, (6, -2, -1), (1, 2, 2))
    mu, g, coeff = expansion(original)
    assert expansion(flipped) == (mu, g, tuple(-c for c in coeff))
    rows, squares, weights = [], [], []
    exact_rows, exact_squares = [], []
    raw_cases = 0
    for t in range(7):
        row = (1, t, t*t, t**3)
        den = (1+t*t)*(1+t**4)
        u, v = (1, t), (1, t*t)
        marginal = dot(mu, u)**2/(1+t*t) + dot(g, v)**2/(1+t**4)
        bayes = 1-(marginal+dot(row, coeff)**2/den)/2048
        exact_rows.append(row)
        exact_squares.append((2048*(1-bayes)-marginal)*den)
        # A second rational design has exact unit components.
        a, b = circle(Q(t+1, 8)), circle(Q((t+1)**2, 64))
        weight = (a[0]*b[0], a[1]*b[0], a[0]*b[1], a[1]*b[1])
        old = original.fixed(a, b, Q(1, 2))
        new = flipped.fixed(a, b, Q(1, 2))
        raw_cases += 2
        assert old[:3] == new[:3] and old[3] == -new[3]
        value = 2048*(1-old[0])-dot(a, mu)**2-dot(b, g)**2
        assert value == (32*old[3])**2 == dot(weight, coeff)**2
        rows.append(weight)
        squares.append(value)
        weights.append(old[3])
    checks = 0
    for design, values in ((rows, squares), (exact_rows, exact_squares)):
        for subset in combinations(design, 4):
            assert system(subset, (0, 0, 0, 0)) == (0, 0, 0, 0)
            checks += 1
        candidates = recover(design, values)
        assert candidates == {coeff, tuple(-c for c in coeff)}
    anchor = max(range(7), key=squares.__getitem__)
    sign = weights[anchor] >= 0
    oriented = {p for p in recover(rows, squares) if (dot(rows[anchor], p) >= 0) == sign}
    assert oriented == {coeff}
    # Six probes t = 0,...,5 are fooled by different factorizations.
    left, right = (0, 2, -3, 1), (-60, 47, -12, 1)
    p = tuple(Q(x+y, 512) for x, y in zip(left, right))
    q = tuple(Q(x-y, 512) for x, y in zip(left, right))
    assert p != q and p != tuple(-x for x in q)
    assert max(map(abs, p+q)) <= Q(1, 4)
    sp, sq = [[dot(a, table)**2 for a in exact_rows] for table in (p, q)]
    assert sp[:6] == sq[:6] and sp[6] != sq[6]
    assert {p, q}.issubset(recover(exact_rows[:6], sp[:6]))
    extra = {}
    for i in range(3):
        a = circle(Q(i+1, 4))
        b = {z: circle(Q(1+2*z, i+4)) for z in SIGNS}
        reports = {(z, y): (2*z+3*y, 3*y-z) for z, y in product(SIGNS, repeat=2)}
        fees = []
        for f in (original, flipped):
            out = f.run(a, b, reports, Q(1, 2))
            fees.append(out[2])
            raw_cases += 1
        assert fees[0] != fees[1]
        assert (fees[0]+fees[1])/2 >= 4
        extra[str(i)] = fees
    return {"mixed_matrix_columns": coeff, "rational_design": rows,
            "squared_from_raw": squares, "anchor_zero_based": anchor,
            "one_bit_nonnegative": sign, "four_by_four_exact_rank_checks": checks,
            "six_ambiguity": [p, q], "seventh_squares": [sp[6], sq[6]],
            "adaptive_fees": extra, "raw_cases": raw_cases}
