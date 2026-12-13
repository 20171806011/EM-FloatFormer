"""Offline exact checks: rational Bellman, labelled orbits, and scalar certificates."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
from itertools import combinations_with_replacement as multisets, product
from math import comb, factorial, prod
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("The checks require assertions. Do not use -O or PYTHONOPTIMIZE.")

FORECAST_SHA = "f96b483b7978ebd28e22fdce012db65ad9aa177a9432ff3bf689c83d042eb429"
FAIR = F(1, 3)
LETTERS = range(3)
GRID = tuple(product(range(5), repeat=2))
INDEX = {pair: i for i, pair in enumerate(GRID)}


def fan(k):
    assert 0 <= k <= 3
    return tuple(int(i < k) for i in LETTERS)


def row(*counts):
    assert len(counts) == 3
    return tuple(map(fan, counts))


e0, e1, e4, e5 = row(0, 0, 0), row(0, 0, 1), row(0, 2, 2), row(0, 2, 3)
e6, e7, e8 = row(2, 2, 2), row(2, 2, 3), row(2, 3, 3)
COBALT, AMBER = (e1, e4, e4), (e0, e4, e5)
b5, b6, b8 = (e0, e1, e4), (e1, e1, e4), (e0, e4, e4)
b11, b15, b16 = (e1, e4, e6), (e4, e4, e7), (e4, e4, e8)
L, M, R = (b8, b8, b11), (b6, b6, b15), (b5, b6, b16)
TWIN = (b8, b8, (e0, e5, row(0, 3, 3)))
PAD = (COBALT,) * 3


@cache
def prices(t):
    """Raw mass and full-strength one-opportunity prices; no stochastic DP."""
    if isinstance(t, int):
        return t, t, t
    m, p, q = zip(*map(prices, t))
    h = max(m)
    return sum(m), max(sum(p), 3*h), sum(max(h, v) for v in q)


def all_orbits():
    """All labelled events modulo independent letter permutations at every prefix."""
    out = [{0: 1, 1: 1}]
    for n in (1, 2, 3):
        old = out[-1]
        layer = {}
        by_size = Counter()
        for t in multisets(old, 3):
            factor = 6 // prod(factorial(v) for v in Counter(t).values())
            layer[t] = factor * prod(old[u] for u in t)
            by_size[prices(t)[0]] += layer[t]
        assert [by_size[k] for k in range(3**n + 1)] == [
            comb(3**n, k) for k in range(3**n + 1)
        ]
        out.append(layer)
    assert list(map(len, out)) == [2, 4, 20, 1540]
    return out


def pareto(rows):
    """Minimization. A later lexicographic row cannot dominate an earlier one."""
    keep = []
    for row in sorted(set(rows)):
        if not any(all(x <= y for x, y in zip(u, row)) for u in keep):
            keep.append(row)
    return keep


def split_sizes():
    for i in range(10):
        for j in range(i, (27-i)//2+1):
            yield i, j, 27-i-j


def pair_audit(layers):
    """Do not assume attainment of both separate child lower bounds."""
    prev = {}
    summary = []
    for n, layer in enumerate(layers):
        cells = [set() for _ in range(3**n + 1)]
        for tree in layer:
            m, p, q = prices(tree)
            cells[m].add((p, q))
        lower = [tuple(map(min, zip(*group))) for group in cells]
        if n:
            for i, j, k in product(range(3**(n-1) + 1), repeat=3):
                p, q = zip(prev[i], prev[j], prev[k])
                a, b = lower[i+j+k]
                h = max(i, j, k)
                assert a <= max(sum(p), 3*h)
                assert b <= sum(max(h, v) for v in q)
            p, q = lower[3**(n-1)]
            assert (p, q) in cells[3**(n-1)]
            summary.append([p, q, str(F(q-3**(n-1), p-3**(n-1)))])
        prev = lower
    post_shapes = [(tuple(tuple(prices(kid)[0] for kid in child) for child in t), w)
                   for t, w in layers[3].items() if prices(t)[0::2] == (9, 21)]
    assert post_shapes == [(((0, 0, 1), (0, 2, 2), (0, 2, 2)), 19683)]
    # Compare all root section lower bounds with all real price pairs separately.
    bounds, actual, strict = set(), set(), []
    for v in split_sizes():
        h = max(v)
        p, q = zip(*(prev[i] for i in v))
        forced = sum(max(h, x) for x in q)
        bounds.add((max(sum(p), 3*h), forced))
        if forced <= 60:
            strict.append(list(v))
        for choices in product(*(cells[i] for i in v)):
            p, q = zip(*choices)
            actual.add((max(sum(p), 3*h), sum(max(h, x) for x in q)))
    frontier = [(42, 63), (45, 61), (48, 60)]
    assert pareto(actual) == pareto(bounds) == frontier
    assert list(map(prices, (L, M, R, TWIN))) == [
        (27, 42, 63), (27, 45, 61), (27, 48, 60), (27, 42, 64)
    ]
    assert strict == [[4, 7, 16], [5, 5, 17], [5, 6, 16]]
    assert all(2*(p-42)+3*(q-60) >= 9 for p, q in actual)
    regrets = [(p-42, q-60) for p, q in frontier]
    assert min(max(pair) for pair in regrets) == 3
    assert [F(2*x+3*y, 5) for x, y in zip(*regrets[:2])] == [F(9, 5)] * 2
    summary.append([42, 60, str(F(60-27, 42-27))])
    return {
        "one_pre_post_counts_and_gain_ratio_depths_1_to_4": summary,
        "depth3_post_optimal_shape_and_multiplicity": post_shapes,
        "depth4_all_distinct_pairs": len(actual),
        "depth4_frontier": frontier,
        "depth4_post_optimal_possible_root_splits": strict,
        "regret_coefficients_of_lambda_lottery_early_late": ["1/45", "1/27"]
    }


class Grid:
    """Each entry has implicit denominator 3**depth * b**(r+s)."""

    def __init__(self, u):
        self.a, self.b = u.numerator, u.denominator
        self.scale = tuple(self.b**(r+s) for r, s in GRID)
        self.memo = {0: (0,)*len(GRID), 1: self.scale}

    def combine(self, kids):
        a, c = self.a, self.b-self.a
        row = []
        for k, (r, s) in enumerate(GRID):
            peek = sum(child[k] for child in kids)
            if s:
                old = INDEX[r, s-1]
                aim = a * max(child[old] for child in kids)
                peek = sum(max(child[k], c*child[old] + aim) for child in kids)
            if r:
                paid = [child[INDEX[r-1, s]] for child in kids]
                peek = max(peek, c*sum(paid) + 3*a*max(paid))
            row.append(peek)
        return tuple(row)

    def score(self, tree):
        if tree not in self.memo:
            self.memo[tree] = self.combine(tuple(map(self.score, tree)))
        return self.memo[tree]

    def at(self, n, row, r, s):
        k = INDEX[r, s]
        return F(row[k], 3**n * self.scale[k])


def direct(u):
    """Normalized Fraction recursion; loop over target letters, not table coefficients."""
    @cache
    def eval_tree(t, r, s):
        if isinstance(t, int):
            return F(t)
        seen = F(0)
        for i in LETTERS:
            options = [eval_tree(t[i], r, s)]
            if s:
                for j in LETTERS:
                    options.append(u*eval_tree(t[j], r, s-1) +
                                   (1-u)*eval_tree(t[i], r, s-1))
            seen += max(options)/3
        before = [seen]
        if r:
            for j in LETTERS:
                total = F(0)
                for i in LETTERS:
                    total += ((1-u)/3+u*(i == j))*eval_tree(t[i], r-1, s)
                before.append(total)
        return max(before)
    return eval_tree


def check_rational(u, grid, orbits):
    ev = direct(u)
    count = 0
    def compare(n, t):
        nonlocal count
        score = grid.score(t)
        for r, s in product(range(n+1), repeat=2):
            assert ev(t, r, s) == grid.at(n, score, r, s)
            count += 1
    for bits in product((0, 1), repeat=9):
        compare(2, (bits[:3], bits[3:6], bits[6:]))
    if u == F(1, 2):
        for t in orbits:
            compare(3, t)
    for t in (COBALT, AMBER):
        compare(3, t)
    for t in (L, M, R, TWIN, PAD):
        compare(4, t)
    ev.cache_clear()
    return count


def depth3_formula(u, r, s):
    D = 9+12*u+6*u*u
    X, Y, Z = 9+15*u, 9+14*u+4*u*u, 9+15*u+2*u*u
    saturated = 9+15*u+6*u*u-3*u**3
    table = {
        (0, 0): F(9), (1, 0): 9+6*u, (0, 1): 9+12*u,
        (2, 0): D, (1, 1): max(D, min(X, Y)), (0, 2): max(D, Z)
    }
    return table.get((r, s), saturated) / 27


def stripe(grid, n, row):
    return [[str(grid.at(n, row, r, s)) for s in range(n+1)] for r in range(n+1)]


def checkpoint(u, orbits):
    grid = Grid(u)
    cross = check_rational(u, grid, orbits)
    cells = [set() for _ in range(28)]
    masses = Counter()
    orbit_count = 0
    for t, weight in orbits.items():
        vec = grid.score(t)
        m, p, q = prices(t)
        assert m == vec[0]
        assert grid.at(3, vec, 1, 0)*27 == m+u*(p-m)
        assert grid.at(3, vec, 0, 1)*27 == m+u*(q-m)
        cells[m].add(vec)
        if m == 9:
            orbit_count += 1
            masses[vec] += weight
    assert sum(masses.values()) == comb(27, 9)
    best3 = tuple(map(min, zip(*cells[9])))
    for r, s in GRID:
        assert grid.at(3, best3, r, s) == depth3_formula(u, r, s)
    cobalt, amber = grid.score(COBALT), grid.score(AMBER)
    assert (cobalt == best3) == (best3 in cells[9]) == (u == 0 or u >= F(1, 4))
    if 0 < u < F(1, 4):
        assert amber[INDEX[1, 1]] == best3[INDEX[1, 1]] < cobalt[INDEX[1, 1]]
        assert not any(all(t[INDEX[c]] == best3[INDEX[c]] for c in [(0, 1), (1, 1)])
                       for t in cells[9])

    # Full row monotonicity: replacing a child by a coordinatewise no-larger
    # same-size row cannot increase any parent entry or destroy a common minimum.
    small = [pareto(group) for group in cells]
    parents = set()
    count = 0
    for split in split_sizes():
        for kids in product(*(small[i] for i in split)):
            v = grid.combine(kids)
            parents.add(v)
            count += 1
    assert all(v[0] == 27 for v in parents)
    best4 = tuple(map(min, zip(*parents)))
    common3 = any(all(row[INDEX[c]] == best4[INDEX[c]] for c in [(1, 0), (0, 1), (4, 0)])
                  for row in parents)
    assert common3 == (best4 in parents) == (u == 0)
    for r, s in GRID:
        if r+s >= 4:
            assert grid.at(4, best4, r, s) == depth3_formula(u, 3, 0)
    def at(t, r, s):
        return grid.at(4, grid.score(t), r, s)
    pre = grid.at(4, best4, 1, 0)
    post = grid.at(4, best4, 0, 1)
    two = grid.at(4, best4, 2, 0)
    assert pre == FAIR+15*u/81 == at(L, 1, 0) == at(TWIN, 1, 0)
    assert post == FAIR+33*u/81 == at(R, 0, 1)
    assert two == (27+30*u+6*u*u)/81 == at(L, 2, 0) == at(TWIN, 2, 0)
    assert two-post == u*(2*u-1)/27
    assert at(TWIN, 0, 1)-at(L, 0, 1) == u/81
    assert at(PAD, 4, 0) == grid.at(4, best4, 4, 0)
    if u > 0:
        assert at(TWIN, 2, 0) < at(TWIN, 0, 1)
        assert at(R, 0, 1) < at(R, 2, 0)
        assert (post-FAIR)/(pre-FAIR) == F(11, 5)
        for row in parents:
            if grid.at(4, row, 0, 1) == post:
                assert grid.at(4, row, 2, 0) >= (27+39*u+6*u*u)/81 > two
        projected = pareto((27+(81*grid.at(4, v, 1, 0)-27)/u,
                            27+(81*grid.at(4, v, 0, 1)-27)/u) for v in parents)
        assert projected == [(42, 63), (45, 61), (48, 60)]
    return {
        "literal_fraction_checks": cross,
        "depth3_mass9_orbits": orbit_count,
        "depth3_mass9_labelled_events": sum(masses.values()),
        "depth3_labelled_simultaneous_optima": masses[best3],
        "depth3_cobalt_all": cobalt == best3,
        "depth3_cobalt_pre1_post1_pre3": all(cobalt[INDEX[c]] == best3[INDEX[c]] for c in [(1, 0), (0, 1), (3, 0)]),
        "depth3_coordinatewise_minimum": stripe(grid, 3, best3),
        "depth3_surviving_rows_all_masses": sum(map(len, small)),
        "depth4_mass27_child_combinations": count,
        "depth4_mass27_distinct_result_rows": len(parents),
        "depth4_common_pre1_post1_pre4": common3,
        "depth4_common_all": best4 in parents,
        "depth4_coordinatewise_minimum": stripe(grid, 4, best4),
        "depth4_fixed_event_pre2_post1": {
            label: [str(at(t, 2, 0)), str(at(t, 0, 1))]
            for label, t in (("L", L), ("twin", TWIN), ("R", R))
        }
    }


def full_half():
    # At half strength the saturated objective on depth n has denominator 6**n.
    # Scalar monotonicity allows independent minimization of the three children.
    prev = [0, 1]
    log = []
    for n in range(1, 6):
        layer = [None]*(3**n+1)
        triples = 0
        for i, j, k in multisets(range(len(prev)), 3):
            children = prev[i], prev[j], prev[k]
            val = sum(children)+3*max(children)
            m = i+j+k
            if layer[m] is None or layer[m] > val:
                layer[m] = val
            triples += 1
        assert None not in layer
        log.append({"depth": n, "unordered_splits_all_masses": triples,
                    "one_third_minimum": str(F(layer[3**(n-1)], 6**n))})
        prev = layer
    assert [v["one_third_minimum"] for v in log] == [
        "2/3", "2/3", "47/72", "47/72", "211/324"
    ]
    return log


def main():
    assert sha256(Path(__file__).with_name("FORECAST.md").read_bytes()).hexdigest() == FORECAST_SHA
    layers = all_orbits()
    audit = pair_audit(layers)
    grid = [F(0), F(1, 10), F(1, 4), F(49, 100), F(1, 2), F(51, 100), F(3, 4), F(1)]
    rows = {str(u): checkpoint(u, layers[3]) for u in grid}
    half = rows["1/2"]
    best = half["depth3_coordinatewise_minimum"]
    fourth = half["depth4_coordinatewise_minimum"]
    assert [fourth[i][j] for i, j in [(1, 0), (0, 1), (4, 0)]] == ["23/54", "29/54", "47/72"]
    D = rows["1"]["depth4_coordinatewise_minimum"]
    assert (D[1][0], D[0][1]) == ("14/27", "20/27")
    F1 = all(best[i][j] == x for i, j, x in [(1, 0, "4/9"), (0, 1, "5/9"), (3, 0, "47/72")])
    F1 = F1 and half["depth3_cobalt_pre1_post1_pre3"] and F(best[3][0]) < F(2, 3)
    outcomes = {
        "F1": F1, "F2": half["depth3_cobalt_all"],
        "F3": not half["depth4_common_pre1_post1_pre4"],
        "F4": rows["1"]["depth4_common_all"],
        "F5": audit["one_pre_post_counts_and_gain_ratio_depths_1_to_4"][-1][-1] != "2"
    }
    assert outcomes == {"F1": True, "F2": True, "F3": True, "F4": False, "F5": True}
    report = {
        "forecast_sha256": FORECAST_SHA, "forecasts_matched": outcomes,
        "normalization": "Probability; rows r=0..n (pre), columns s=0..n (post).",
        "orbits_by_depth_0_to_3": list(map(len, layers)),
        "labelled_totals_depth_0_to_3": [sum(v.values()) for v in layers],
        "pair_audit": audit, "saturated_half_all_mass_scalar_dp": full_half(),
        "strengths": rows
    }
    print(json.dumps(report, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()

