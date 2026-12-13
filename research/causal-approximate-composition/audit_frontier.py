"""Independent audit of records/frontier.json, using only the Python standard library.

On small instances enumerate subsets of price thresholds, never stochastic
channels. On the larger uniform instances work in the dual profile directly.
Each price gets its own lower bound on the remaining support. Those bounds
prune the joint search. No segment interpolation, energy solver or shared
routine with frontier.py or menus.py is used.
"""
from fractions import Fraction as F
from functools import cache
from itertools import accumulate, combinations
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("enable assertions")

DATA = Path(__file__).resolve().parent / "records" / "frontier.json"
ZERO, ONE = F(0), F(1)


def unpack(x):
    if isinstance(x, str):
        return F(x)
    if isinstance(x, list):
        return [unpack(v) for v in x]
    if isinstance(x, dict):
        return {k: unpack(v) for k, v in x.items()}
    return x


def thresholds(n):
    for size in range(1, n+1):
        for x in combinations(range(n-1), size-1):
            yield x+(n-1,)


def dual(q, c, b, hit):
    Q = list(accumulate(q))
    assert Q[-1] == 1
    # Only the maximal cumulative source mass that each output prefix
    # could possibly collect matters here.
    points = {(ONE, ONE)}
    for i, y in enumerate(Q):
        x = max((Q[j] for j in hit if c[j] <= c[i]+b), default=ZERO)
        points.add((1-x, 1-y))
    return lambda z: max(a-z*t for a, t in points)


def limits(goal):
    if "tv" in goal:
        return {ONE: goal["tv"]}
    if "caps" in goal:
        return {F(z): v for z, v in goal["caps"].items()}
    p, q = goal["box"]
    return {z: sum(max(x-z*y, ZERO) for x, y in zip(p, q))
            for z in {ZERO} | {x/y for x, y in zip(p, q) if y}}


def possible(row, hit):
    q, c, b, goal = row
    line = dual(q, c, b, hit)
    return all(line(z) <= v for z, v in limits(goal).items())


def audit_menus(data):
    count = 0
    for row in data["late"]:
        rows = row["inputs"]
        shared = [[*rows[0][:3], r[3]] for r in rows]
        n = len(rows[0][0])
        best = [n+1]*len(rows)
        joint = same = n+1
        for h in thresholds(n):
            count += 1
            per = [possible(r, h) for r in rows]
            best = [min(x, len(h)) if v else x for x, v in zip(best, per)]
            if all(per):
                joint = min(joint, len(h))
            if len(h) < same and all(possible(r, h) for r in shared):
                same = len(h)
        assert row["common"] == joint == len(row["hit"]) == len(row["packing"])
        assert all(possible(r, row["hit"]) for r in rows)
        assert row["individual"] == best and row["same_row_goals"] == same
    return count


def audit_small(data):
    count = 0
    for r in data["paths"]:
        q, c, b = r["q"], r["cost"], r["b"]
        w = {F(z): v for z, v in r["weights"].items()}
        caps = {F(z): v for z, v in r["caps"].items()}
        n = len(q)
        opt = [None]*n
        for h in thresholds(n):
            count += 1
            curve = dual(q, c, b, h)
            if not all(curve(z) <= v for z, v in caps.items()):
                continue
            price = sum(weight*curve(z) for z, weight in w.items())
            for j in range(len(h)-1, n):
                if opt[j] is None or opt[j] > price:
                    opt[j] = price
        assert opt == r["frontier"]
        selected, a = opt[r["selected"]-1], r["witness"]
        if selected is None:
            assert a is None
            continue
        hit, p = a["hit"], a["output"]
        assert 1 <= len(hit) <= r["selected"] and sum(p) == 1 and min(p) >= 0
        line = dual(q, c, b, hit)
        for z in set(w) | set(caps) | {x/y for x, y in zip(p, q)}:
            assert line(z) == sum(max(ZERO, x-z*y) for x, y in zip(p, q))
        assert sum(w[z]*line(z) for z in w) == selected
    return count


def audit_visibility(data):
    for row in data["three_prices"]:
        c, eps = row["cost"], row["tolerance"]
        n = len(c)
        assert row["single"] == 2 and row["hidden"] == n
        assert row["late"] == len(set(c))
        assert c[-1] > c[-2] and 0 < eps < F(1, 2)
        a = min(eps, (F(1, 2)-eps)/2)
        for t in range(n-1):
            q = [a/n+(1-a)*(i == t) for i in range(n)]
            # The decoder can send the designated atom or send the
            # sentinel, and both choices are affordable pointwise.
            assert all(ci <= c[-1] for ci in c)
            p = [q[i] if i == t else ZERO for i in range(n)]
            p[-1] = 1-q[t]
            assert sum(abs(x-y) for x, y in zip(q, p))/2 <= eps
            assert q[t]-eps > F(1, 2)
            assert not possible((q, c, 0, {"tv": eps}), (n-1,))
            for j in range(n):
                level = [i for i in range(n) if c[i] == c[j]]
                msg = sum(q[i] for i in level)
                assert sum(q[i]/msg for i in level) == 1 and msg*(q[j]/msg) == q[j]
            if t == 0:
                assert row["sample_old"] == q == row["sample_new"]


def uniform_audit(r):
    n = r["n"]
    if "prices" in r:
        den = r["prices"]
        args = list(range(1, 2*den, 2))
        weights = [1]*den
    else:
        args, den, weights = [1, 4], 2, [2, 1]
    assert n % 3 == 0
    jump = n//3+1
    unit = n*den*sum(weights)
    base = tuple(max(0, (den-z)*n) for z in args)
    def cost(v):
        return sum(x*y for x, y in zip(v, weights))

    @cache
    def line(h, j):
        # A gap h < i < j forces Q[h] to cover all the mass up to j-1.
        return tuple((n-h)*den-z*(n-j+1) for z in args)

    def next_rank(h, slots):
        # TV <= 1/3 is exactly the maximum gap constraint j-h <= jump.
        lower = max(h+1, n-(slots-1)*jump)
        upper = min(n-slots+1, h+jump)
        return range(lower, upper+1)

    @cache
    def tail(h, slots):
        if not slots:
            assert h == n
            return base
        # The prices may choose different continuations for this lower bound.
        best = [n*den]*len(args)
        for j in next_rank(h, slots):
            here, rest = line(h, j), tail(j, slots-1)
            for i, (x, y) in enumerate(zip(here, rest)):
                if max(x, y) < best[i]:
                    best[i] = max(x, y)
        return tuple(best)

    visits = cuts = leaves = 0
    for m, goal in enumerate(r["frontier"], 1):
        if m*jump < n:
            assert goal is None
            continue
        # Use no archived objective or threshold as an initial incumbent.
        opt = unit+1
        best_path = None
        def search(h, slots, envelope, path):
            nonlocal opt, best_path, visits, cuts, leaves
            visits += 1
            if slots == 0:
                leaves += 1
                price = cost(envelope)
                if price < opt:
                    opt, best_path = price, path
                return
            options = []
            for j in next_rank(h, slots):
                row = tuple(max(x, y) for x, y in zip(envelope, line(h, j)))
                future = tail(j, slots-1)
                lower = cost(max(x, y) for x, y in zip(row, future))
                options.append((lower, j, row))
            for lower, j, row in sorted(options):
                if lower >= opt:
                    cuts += 1
                else:
                    search(j, slots-1, row, path+(j,))
        search(0, m, base, ())
        assert best_path is not None and len(best_path) == m and best_path[-1] == n
        assert goal == F(opt, unit)
    # Independently evaluate the reported witness at the last width.
    p, q = r["witness"]["output"], [F(1, n)]*n
    direct = sum(w*sum(max(ZERO, x-F(z, den)*y) for x, y in zip(p, q))
                 for w, z in zip(weights, args))/sum(weights)
    assert direct == r["value"] == r["frontier"][-1]
    return visits, cuts, leaves


def main():
    data = unpack(json.loads(DATA.read_text()))
    audit_visibility(data)
    menus = audit_menus(data)
    paths = audit_small(data)
    big = [uniform_audit(r) for r in data["standard"]+[data["large"]]]
    print(f"Dual check passed. {menus} menu and {paths} price threshold sets. "
          f"Independent uniform searches (visited, pruned, leaves) {big}.")


if __name__ == "__main__":
    main()
