"""Exact tests only. Theorem proofs are in Lean; no sources read by this code."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt
from collections import Counter
from hashlib import sha256
import json

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def tiny():
    """The high/low writer: exact upper envelope and the two-name obstruction."""
    cap = Q(9, 100)
    audited = []
    for j in range(8):
        high = Q(2, 3)**j
        for d in (1, 4):
            # E[(Z-x)^2] = c - b/sqrt(y), at x = 1/sqrt(y).
            y = j+d
            c = Q(1, y)+Q(1, 16)+high/2
            b = Q(1, 2)+high
            bound = Q(3, 40)
            assert c <= bound or (c-bound)**2*y <= b*b
            audited.append([j, d, c, b])
    tail = Q(1, 16)+Q(2, 3)**8/2
    assert Q(3, 40) < cap and tail < cap
    # Deterministic centers at run lengths 0, 1, >=2.
    centers = (Q(3, 4), Q(1, 2), Q(3, 10))
    for c, lo, hi in zip(centers, (Q(1, 4), Q(1, 5), Q(0)),
                         (Q(1), Q(1, 2), Q(1, 3))):
        assert max(0, c-Q(3, 10))**2 <= lo and hi <= (c+Q(3, 10))**2
    # Two upper loads ensure z >= 3/4, then one idle still gives z >= 3/7.
    z = Q(0)
    for _ in range(2):
        z = z/2+Q(1, 2)
    assert z == Q(3, 4)
    z /= 1+z
    early = 4*z/(4+z)
    assert early == Q(12, 31) and early > Q(61, 100)**2
    H = 10_000
    assert Q(1, 1+H) < Q(1, 100)**2
    # Enumerate all one- or two-state conditional modal maps and possible starts.
    paths = 0
    for m in (1, 2):
        for f in product(range(m), repeat=m):
            for i in range(m):
                j = i
                for _ in range(H):
                    j = f[j]
                assert j in (i, f[i])
                paths += 1
    return dict(p=2, delta=Q(3, 10), fixed_word_names=2, simultaneous_names=3,
                deterministic_centers=centers, excess_budget=cap/32,
                convex_endpoint_checks=len(audited), early_mse_bound=Q(3, 40),
                from_j8_mse_bound=tail, skeleton_paths=paths, idle_length=H,
                lower_chord_sq_to_zero=early, upper_late_x=Q(1, 100))


def flow_trial(P, start, q, horizon, powers):
    """Columns are terminal labels; entries recomputed from the full count table."""
    m = len(P)
    v = [Q(x, 2) for x in start]
    hist = [v]
    for _ in range(horizon):
        v = [sum(x*r[k] for x, r in zip(v, P))/2 for k in range(m)]
        hist.append(v)
    assert sum(hist[-1]) == 1
    moments = [[sum(dist[i]*powers[j*n] for n, dist in enumerate(hist[:-1]))
                for i in range(m)] for j in (1, 2, 3)]
    W, J, H = moments
    # Test the mass-zero convention too.
    y = [v/w if w else Q(0) for w, v in zip(W, J)]
    assert all(0 <= x <= 1 for x in y)
    assert all(w*x == v for w, x, v in zip(W, y, J))

    def err(n):
        return sum(v*(powers[n]-x)**2 for v, x in zip(hist[n], y))

    def move(factor):
        return sum(W[i]*P[i][j]*(factor*y[i]-y[j])**2
                   for i, j in product(range(m), repeat=2))/2

    risk = sum(z-w*x*x for z, w, x in zip(H, W, y))
    assert err(0)+q*move(q) == (1-q**3)*risk+powers[horizon]*err(horizon)
    bill = err(0)+q*move(1)
    # Direct summation over the distinct descending levels.
    levels = sorted(set(y+[Q(1)]), reverse=True)
    rail = {Q(1): Q(0)}
    for x, z in zip(levels, levels[1:]):
        rail[z] = rail[x]+(x-z)**2
    mid = (1-q)*sum(w*rail[x] for w, x in zip(W, y))
    floor = (1-q)*sum(w*(1-x)**2 for w, x in zip(W, y))/m
    assert Q(1, 64*m) <= floor <= mid <= bill <= 6*(1-q)*risk+4*(1-q)
    return bill*m, sum(w == 0 for w in W)


def flow_checks():
    checks = []
    for q in (Q(1, 2), Q(3, 4), Q(7, 8), Q(15, 16)):
        horizon = 0
        while q**horizon > min(1-q, Q(1, 8)):
            horizon += 1
        powers = [q**k for k in range(3*horizon+1)]
        for m in (1, 2, 3):
            rows = [r for r in product(range(3), repeat=m) if sum(r) == 2]
            total, nulls, smallest = 0, 0, None
            for kernel in product(rows, repeat=m):
                for initial in rows:
                    val, zero = flow_trial(kernel, initial, q, horizon, powers)
                    total += 1
                    nulls += zero
                    smallest = val if smallest is None else min(smallest, val)
            checks.append(dict(m=m, q=q, horizon=horizon, kernels_and_roots=total,
                               zero_mass_columns=nulls, min_scaled_bill=smallest))
    return checks


def graph(s):
    """p=2, delta=1/s^2. No approximation of a root or probability by floats."""
    delta, border, A = Q(1, s*s), Q(1, s), s*s
    r = delta/16
    n = 64*A
    D = n*s  # low mesh is the reciprocal of D
    assert Q(1, D)*border == delta*delta/64 and Q(1, D) <= r
    # (2b/3+2r)^2 <= (3/2)*(2b/3)^2 + 3*(2r)^2
    assert 12*r*r+border/D <= delta*delta/3

    def safe(left, width):
        return left > 0 and width*width <= r*r*left**3

    def cell(age):
        width = Q(1)
        while True:
            left = (age//width)*width
            if safe(left, width):
                assert left <= age < left+width
                return left, width
            width /= 2

    # Every aligned, maximal high record, including the left boundary cell.
    legal = {}
    width = Q(1)
    while 32*width >= r:
        multiple = max(1, 1//width-1)
        while multiple*width <= A:
            left = multiple*width
            if width < 1 and safe(left-width, 2*width):
                break
            if safe(left, width):
                parent = left if multiple % 2 == 0 else left-width
                if width == 1 or not safe(parent, 2*width):
                    assert left+width >= 1 and left >= Q(1, 2)
                    if width == 1:
                        key = ("cap", int(left))
                    else:
                        assert r*r*left**3 <= 64*width*width
                        key = ("value", isqrt((32/r)**2//left))
                        assert key[1] <= 64/r
                    assert key not in legal
                    legal[key] = (left, width)
            multiple += 1
        width /= 2
    indices = {x: i for i, x in enumerate(legal.values(), n+1)}
    assert len(indices) == len(legal)

    def adopt(age):
        left, width = cell(age)
        if left <= A:
            return indices[left, width]
        # One conversion into the low grid. Bound the distance to the center.
        j = isqrt((D*D)//left)
        assert j <= n and j*j*left <= D*D < (j+1)**2*left
        return j

    def jumps(j):
        """Conditional mean and variance of the two adjacent levels, scaled by D."""
        if not j:
            return (0,), False
        # X = D*glide(j/D) = D*j/sqrt(R); next index k or k+1.
        R = D*D+j*j
        Xsq = Q((D*j)**2, R)
        k = isqrt(Xsq.numerator//Xsq.denominator)
        assert k*k <= Xsq < (k+1)**2 and k+1 <= j
        # E[next] = X by weights k+1-X, X-k. Direct second moment:
        # Var = (2k+1)X-k(k+1)-X^2. Check Var <= j-X exactly.
        assert (2*k+2)**2 * Xsq <= (j+k*(k+1)+Xsq)**2
        return ((k,) if k*k == Xsq else (k, k+1)), isqrt(R)**2 != R

    total = len(indices)+n+1
    assert total <= (69+512*2)*A
    rows = [None]*total
    demotions = irrational = 0
    for j in range(n+1):
        nxt, is_irrational = jumps(j)
        irrational += int(is_irrational)
        z = Q(j*j, D*D)
        rows[j] = (nxt, nxt, (adopt(1/(z/2+Q(1, 4))),), (adopt(1/(z/2+Q(1, 2))),))
    for (left, width), i in indices.items():
        z = 1/max(Q(1), left)
        new, size = cell(left+1)
        assert new <= left+1 and left+1+width <= new+size
        low, high = 1/(left+width), z
        # Nominal interval propagation, in z=x^2; direct endpoint check.
        assert 1/(new+size) <= low/(1+low) <= high/(1+high) <= 1/new
        nxt = adopt(left+1)
        demotions += int(nxt <= n)
        rows[i] = ((nxt,), (nxt,), (adopt(1/(z/2+Q(1, 4))),), (adopt(1/(z/2+Q(1, 2))),))
    root = adopt(Q(1))
    support = 0
    dig = sha256()
    dig.update((str(root)+"\n").encode())
    for i, row in enumerate(rows):
        for targets in row:
            assert targets and all(0 <= j < total for j in targets)
            support += len(targets)
        dig.update((repr((i, row))+"\n").encode("ascii"))
    seen, order = {root}, [root]
    for i in order:
        for opts in rows[i]:
            for j in opts:
                if j not in seen:
                    seen.add(j)
                    order.append(j)
    assert sum(j <= n for j in seen) and sum(j > n for j in seen)
    return dict(p=2, delta=delta, names=total, high=len(indices), low=n+1,
                reachable=len(seen), rows=4*total, support_edges=support,
                high_to_low_rows=2*demotions, irrational_rows=2*irrational,
                support_sha256=dig.hexdigest())


def main():
    costs = flow_checks()
    charts = [graph(s) for s in (2, 3, 4, 6, 8, 12)]
    total = {key: sum(d[key] for d in charts) for key in
             ("names", "rows", "support_edges", "reachable", "high_to_low_rows",
              "irrational_rows")}
    total["discounted_systems"] = sum(d["kernels_and_roots"] for d in costs)
    print(json.dumps(dict(two_vs_three=tiny(), totals=total, finite_markov=costs,
                          calibrated_charts=charts), sort_keys=True, indent=2, default=str))


if __name__ == "__main__":
    main()
