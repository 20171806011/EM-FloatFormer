"""Exact finite suffix tests and integer-width experiments. No third-party dependencies."""
from fractions import Fraction as F
from math import comb
import json

from profiles import ZERO, ONE, pair, phi, coin, gate, two
from frontier import optimize_plan, optimize_path
from suffix import (compress, premium, parameters, prices, predict, bracket, install, walk,
                    blocks, deficit_width)
from integers import symmetric, solve, realize

if not __debug__:
    raise RuntimeError("enable assertions")


RED = coin("4/5", "2/5")
BLUE = coin("3/5", "1/5")
BASIC = coin("2/3", "1/3")
DAG = {"r": RED, "b": BLUE, "v": coin("1", "1/4"),
       "a": pair(["3/4", 0, "1/4"], ["1/4", "1/2", "1/4"]), "s": BASIC}
BOTH = [[], [("r", 0), ("b", 0)]]


def probes(B):
    edges = sorted([ZERO, *prices(B)])
    return sorted(edges+[(x+y)/2 for x, y in zip(edges, edges[1:])]+[edges[-1]+1])


def marked(boxes, dag, n, slow=True, *, tests=None):
    menu, root = dag.__getitem__, len(dag)-1
    toll = {k: 1 for k in boxes}
    row = compress(boxes, root, menu)
    B = row["box"]
    points = probes(B)
    for u in points:
        result = gate(boxes, root, menu, toll, u=u)
        assert result["value"] == sum(max(u*x-y, ZERO) for x, y in zip(*B))
    q = (F(1, n),)*n
    c = list(range(n))
    y = optimize_path(q, c, 0, n, prices(B), caps=tests)
    info = {}
    if slow:
        z = optimize_plan(q, c, 0, n, boxes, root, menu, toll, caps=tests)
        assert y["frontier"] == z["frontier"]
        info = {a: z[a] for a in ("oracle_queries", "suffix_states")}
    kappa, l, r, _ = parameters(B)
    s = min(1-l, 1-r)/2
    A = coin(F(1, 2)+s, F(1, 2))
    assert premium(A, B)["extra"] == kappa*s
    return dict(dag=dag, n=n, effective=B, parameters=parameters(B), points=len(points),
                checked=row["cells"], frontier=y["frontier"], caps=tests or {}, **info)


def menus():
    pool = [[[]], BOTH, [[], [("s", 0)]], [[], [("v", 0)]],
            BOTH+[[("s", 1), ("a", 0)], [("b", 2), ("r", 1)]],
            [[], [("v", 0), ("a", 0)], [("r", 1), ("b", 1)]],
            BOTH+[[("a", 1), ("r", 0)], [("a", 2), ("v", 1)]],
            BOTH+[[("r", i), ("b", i)] for i in range(1, 5)]]
    data = [marked(DAG, dag, 7+(i % 2)) for i, dag in enumerate(pool)]
    return dict(boxes=DAG, rows=data)


def switches():
    both = {"r": RED, "b": BLUE}
    out = []
    for k in (2, 3, 4):
        n = 3*(2**k-1)
        d = marked(both, BOTH, n, tests={F(1, 2): F(1, 2), F(2): ZERO})
        assert d["effective"] == symmetric(3, True)
        f = d["frontier"]
        assert f[2*k-2] is None and f[2*k-1] == F(7, 15)
        assert f[-2] > F(2, 5) == f[-1]
        out.append(d)
    return out


def repetitions():
    out = []
    for j in range(17):
        B = compress({"s": BASIC}, j, lambda h: [("s", h-1)] if h else [])["box"]
        kappa, l, r, w = parameters(B)
        widths = [bracket(3*(2**k-1), B, ZERO) for k in range(1, 16)]
        expected = [2*k if j % 2 else 3*(2**k-1) for k in range(1, 16)]
        assert widths == [(x, x) for x in expected]
        if j % 2:
            assert kappa == 0 and l == r == F(1, 2)
        else:
            assert kappa == comb(j, j//2)*F(2, 9)**(j//2)
        out.append(dict(calls=j, parameters=[kappa, l, r, w], width=expected, base=phi(B)))
    return out


def smaller():
    rows, splits, realized = [], 0, 0
    for n in range(1, 13):
        q = (F(1, n),)*n
        for b in range(2, 7):
            for tied in (False, True):
                B = symmetric(b, tied)
                denom = n*(b+1+int(tied))
                f = optimize_path(q, range(n), 0, n, prices(B))["frontier"]
                units = [(x-phi(B))*denom for x in f]
                assert all(x.denominator == 1 for x in units)
                units = list(map(int, units))
                assert units[-1] == 0
                for h in range(denom+1):
                    e = F(h, denom)
                    ans = solve(n, b, tied, e)
                    want = next(j+1 for j, s in enumerate(units) if s <= h)
                    assert ans["names"] == want
                    if h in {0, denom//3, units[0]//2}:
                        realize(ans)
                        realized += 1
                    pp = predict(n, B, e)
                    assert pp["lower"] <= want <= pp["names"] <= want+pp["guaranteed_excess"]
                    splits += 1
                rows.append(dict(n=n, b=b, tied=tied, units=units))
    return dict(rows=rows, splits=splits, realized=realized)


def general(menus_cache):
    boxes = [compress(DAG, len(row["dag"])-1, row["dag"].__getitem__)["box"]
             for row in menus_cache["rows"]]
    sizes = (1, 2, 5, 8, 13, 21, 34)
    eps = [ZERO, F(1, 97), F(1, 16), F(1, 8), F(1, 3), ONE]
    count, count2 = 0, 0
    grid = []
    for B in boxes:
        _, l, r, _ = parameters(B)
        data = []
        for n in sizes:
            q = (F(1, n),)*n
            f = optimize_path(q, range(n), 0, n, prices(B))["frontier"]
            targets = []
            for e in eps:
                want = next(i+1 for i, x in enumerate(f) if x <= phi(B)+e)
                proof = install(n, B, e)
                p = proof["proof"]
                lo, hi = bracket(n, B, e)
                assert lo <= want <= hi
                assert p["lower"] <= want <= p["names"] <= want+p["guaranteed_excess"]
                assert list(walk(n, l, r, p["t"], p["d"])) == [x+1 for x in proof["code"]["hit"]]
                targets.append((want, p["names"], p["lower"], lo, hi))
                count += 1
            data.append(dict(n=n, results=targets))
        grid.append(data)
    for n in [1, 5, 19, 101, 4096]:
        for l, r in [(0, 0), (0, F(7, 9)), (F(3, 4), 0), (F(4, 5), F(6, 7))]:
            for d in eps:
                deficit_width(n, l, r, d)
                for g in {1, 2*n//3+1, n}:
                    v = list(blocks(n, l, r, g, n*d))
                    x = list(walk(n, l, r, F(g-1, n), d))
                    assert x == [a+s*i for a, s, m in v for i in range(1, m+1)]
                    count2 += 1
    return dict(eps=eps, cases=count, runs=count2, rows=grid)


def twins():
    """Minimize two TV costs over one common randomized reader."""
    boxes = [coin("3/11", "1/11"), coin("9/11", "6/11")]
    rows = ((F(2, 3), F(1, 4)), (F(1, 3), F(3, 4)))

    def joint(p):
        return pair([w*h for w, q in rows for h in (p, 1-p)],
                    [w*h for w, q in rows for h in (q, 1-q)])

    def values(p):
        a, b = [two(joint(p), B) for B in boxes]
        return a, b, max(a, b)

    # Add every kink in a marked cell, then all crossings inside the cells.
    cuts = {ZERO, ONE}
    for B in boxes:
        for u, v in zip(*B):
            for _, q in rows:
                cuts.update(z for z in (q*v/u, 1-(1-q)*v/u) if 0 < z < 1)
    knots = sorted(cuts)
    for lo, hi in zip(knots, knots[1:]):
        x, y, _ = values(lo)
        r, s, _ = values(hi)
        if (x-y)*(r-s) < 0:
            cuts.add(lo + (hi-lo)*(x-y)/((x-y)-(r-s)))
    table = [(p, values(p)) for p in sorted(cuts)]
    mins = []
    for j in range(3):
        fee = min(a[j] for p, a in table)
        arg, = [p for p, a in table if a[j] == fee]
        mins.append((arg, fee))
    assert mins == [(F(5, 16), F(3, 11)), (F(1, 2), F(3, 11)), (F(7, 17), F(111, 374))]
    assert mins[-1][1]-mins[0][1] == F(9, 374)

    def losses(row):
        return row[0]/2, row[3]
    before = losses(joint(ZERO)[1])
    after = [(p, losses(joint(p)[0])) for p in (ZERO, F(1, 2), ONE)]
    assert before == (F(1, 12),)*2 and max(after[1][1]) == F(1, 6)
    return dict(boxes=boxes, knots=knots, table=table, mins=mins, before=before, after=after)


def enormous():
    n = 10**16
    e = F(1, 10**6)
    results = []
    for b, t in ((2, False), (3, True)):
        z = solve(n, b, t, e)
        B = symmetric(b, t)
        results.append(dict(exact=z, generic=predict(n, B, e), bracket=bracket(n, B, e)))
    assert [z["exact"]["names"] for z in results] == [37, 200024]
    return results


def jsonize(x):
    if isinstance(x, F):
        return str(x)
    if isinstance(x, (list, tuple)):
        return [jsonize(v) for v in x]
    if isinstance(x, dict):
        return {str(k): jsonize(v) for k, v in x.items()}
    return x


if __name__ == "__main__":
    menus_cache = menus()
    data = dict(twins=twins(), menus=menus_cache, switch=switches(), repeat=repetitions(),
                integers=smaller(), general=general(menus_cache), enormous=enormous())
    print(json.dumps(jsonize(data), sort_keys=True, indent=2))
