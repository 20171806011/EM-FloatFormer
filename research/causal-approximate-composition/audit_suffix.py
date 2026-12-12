"""Independent standard-library audit of records/suffix.json.

This file imports none of the producing modules. It uses primal marked
tree evaluation, a Pareto search over gap costs, and integer inequalities.
"""
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import comb, lcm
from pathlib import Path
import json


if not __debug__:
    raise RuntimeError("enable assertions")


def unpack(x):
    if isinstance(x, dict):
        return {k: unpack(v) for k, v in x.items()}
    if isinstance(x, list):
        return [unpack(a) for a in x]
    if isinstance(x, str) and x[:1].isdigit():
        return F(x)
    return x


def tariff(B):
    p, q = B
    assert len(p) == len(q) and sum(p) == sum(q) == 1 and min(p+q) >= 0
    assert all(y or not x for x, y in zip(p, q))
    k = sum((x for x, y in zip(p, q) if x == y), F())
    l = max([F()]+[y/x for x, y in zip(p, q) if x > y])
    r = max([F()]+[x/y for x, y in zip(p, q) if x < y])
    L = sum(x for x, y in zip(p, q) if x > y and x*l == y)
    R = sum(y for x, y in zip(p, q) if x < y and y*r == x)
    return [k, l, r, min(L or F(1), R or F(1))]


def oracle(dag, boxes, B):
    @cache
    def score(i, u, v):
        if not dag[i]:
            return max(u-v, 0)
        return max(sum(score(j, u*x, v*y) for x, y in zip(*boxes[k])) for k, j in dag[i])

    edges = sorted({F(0)} | {y/x for x, y in zip(*B) if x})
    probes = edges+[(x+y)/2 for x, y in zip(edges, edges[1:])]+[edges[-1]+1]
    for x in probes:
        assert score(len(dag)-1, x, F(1)) == sum(max(x*p-q, 0) for p, q in zip(*B))
    return len(probes)


def pareto(values):
    result = []
    for v in sorted(set(values), key=sum):
        if not any(all(a <= b for a, b in zip(w, v)) for w in result):
            result.append(v)
    return result


@cache
def dual(n, p, q, constrained=False):
    """A DP over last rank and active *per-cell* losses, no grid interpolation."""
    D = lcm(*(x.denominator for x in p+q))
    rows = [(int(x*D), int(y*D)) for x, y in zip(p, q) if x]
    base = sum(max(x-y, 0) for x, y in rows)*n
    edges = [[] for _ in range(n+1)]
    for t in range(n+1):
        for s in range(t):
            if constrained and (t-1 > 2*s or n-s > 2*(n-t+1)):
                continue
            loss = tuple(max(x*(n-s)-y*(n-t+1)-n*max(x-y, 0), 0) for x, y in rows)
            edges[t].append((s, loss))
    layer = {0: [(0,)*len(rows)]}
    best, answer, peak, count = None, [], 0, 0
    for _ in range(n):
        fresh = {}
        if best != 0:
            for t in range(1, n+1):
                raw = []
                for s, loss in edges[t]:
                    for v in layer.get(s, ()):
                        u = tuple(map(max, loss, v))
                        if best is None or sum(u) < best:
                            raw.append(u)
                count += len(raw)
                if t == n:
                    if raw:
                        best = min(map(sum, raw))
                elif raw:
                    fresh[t] = pareto(raw)
                    peak = max(peak, len(fresh[t]))
        answer.append(None if best is None else F(best+base, n*D))
        layer = fresh
    return answer, peak, count


def frontier(n, B, constrained=False):
    return dual(n, *map(tuple, B), constrained)


def audit_plans(data):
    rows, boxes = data["menus"]["rows"], data["menus"]["boxes"]
    totals, states, peak = 0, 0, 0
    for row in rows+data["switch"]:
        B = row["effective"]
        assert tariff(B) == row["parameters"]
        count = oracle(row["dag"], boxes, B)
        assert count == row["points"]
        totals += count
        if row["caps"]:
            assert row["caps"] == {"1/2": F(1, 2), "2": 0}
        f, p, c = frontier(row["n"], B, bool(row["caps"]))
        assert f == row["frontier"]
        peak, states = max(peak, p), states+c
    count = 0
    for row, records in zip(rows, data["general"]["rows"], strict=True):
        B = row["effective"]
        base = sum(max(0, x-y) for x, y in zip(*B))
        for z in records:
            f, p, c = frontier(z["n"], B)
            peak, states = max(peak, p), states+c
            for e, rec in zip(data["general"]["eps"], z["results"], strict=True):
                want, used, floor, lo, hi = rec
                assert next(i+1 for i, x in enumerate(f) if x <= base+e) == want
                assert lo <= want <= hi and floor <= want <= used
                count += 1
    assert count == data["general"]["cases"]
    return totals, count, peak, states


def audit_repeated(data):
    for z in data["repeat"]:
        j = z["calls"]
        p = [F(comb(j, i)*2**i, 3**j) for i in range(j+1)]
        B = [p, p[::-1]]
        assert tariff(B) == z["parameters"]
        assert sum(abs(x-y) for x, y in zip(*B))/2 == z["base"]
        expected = [2*k if j % 2 else 3*(2**k-1) for k in range(1, 16)]
        assert expected == z["width"]
    return len(data["repeat"])


def subset_units(n, b, tied):
    best = []
    for m in range(1, n+1):
        val = None
        for S in combinations(range(1, n), m-1):
            spans = tuple(zip((0, *S), (*S, n)))
            tv = max(y-x-1 for x, y in spans)
            L = max([0]+[y-1-b*x for x, y in spans])
            R = max([0]+[n-x-b*(n-y+1) for x, y in spans])
            units = L+R+int(tied)*tv
            val = units if val is None else min(val, units)
        best.append(val)
    return best


def audit_small(data):
    tested, masks = 0, 0
    for z in data["integers"]["rows"]:
        n, b, t = z["n"], z["b"], z["tied"]
        f = subset_units(n, b, t)
        assert f == z["units"] == sorted(f, reverse=True)
        for cap in range(n*(b+1+int(t))+1):
            names = next(i+1 for i, v in enumerate(f) if v <= cap)
            assert names == 1 or f[names-2] > cap
            tested += 1
        masks += 2**(n-1)
    assert tested == data["integers"]["splits"]
    return tested, masks


def check_blocks(n, k, runs, l, r, g, left, right):
    """Check the strict first failure, including both ends of each linear run."""
    def within(h, i):
        return i < n and i-h < g and l*i-h <= left and r*(n-h)-(n-i) <= right

    h = size = 0
    for old, step, count in runs:
        assert old == h and 0 < step <= g and count > 0
        assert count == 1 or step == g
        for t in {0, count-1}:
            a = h+t*step
            assert within(a, a+step-1) and not within(a, a+step)
        h += count*step
        size += count
    assert h == n and size == k


def audit_prediction(n, b, tied, e, rec):
    p = (b, 1, 1) if tied else (b, 1)
    row = [F(x, sum(p)) for x in p]
    assert rec["parameters"] == tariff([row, row[::-1]])
    kappa, l, r, w = rec["parameters"]
    G, Y = rec["allowance"], rec["cushion"]
    assert 1 <= G <= n and kappa*(G-1) <= n*e and (G == n or n*e < kappa*G)
    assert Y == 1+n*e-kappa*(G-1)+kappa*G*G/n
    for a, i, s in zip((l, r), rec["depths"], rec["offsets"], strict=True):
        assert a**i*G <= Y and (i == 0 or a**(i-1)*G > Y)
        assert 12*a**s <= w*(1-a)**2
    y = F(n, G)+sum(rec["depths"])
    c = sum(rec["offsets"])
    assert y == rec["prediction"] and 2*c+8 == rec["guaranteed_excess"]
    gap, t, d = rec["gap"], rec["t"], rec["d"]
    assert G-gap == (G*G)//(2*n) and n*t == gap-1 and kappa*t+2*d == e
    assert rec["names"] <= y+c+3
    check_blocks(n, rec["names"], rec["runs"], l, r, gap, n*d, n*d)


def audit_big(records):
    checked = []
    for z in records:
        x = z["exact"]
        n, b, t, e, k, F0 = [x[f] for f in ("n", "b", "tied", "e", "names", "units")]
        assert (n, e) == (10**16, F(1, 10**6))
        assert F0 == n*e*(b+1+int(t))
        g, a, c = x["pass_at"]["limits"]
        assert int(t)*(g-1)+a-1+c-b <= F0
        check_blocks(n, k, x["runs"], F(1, b), F(1, b), g, F(a-1, b), F(c-b, b))
        if not t:
            assert b == 2 and k == 37
            obstruction = (2**18-1)*(F0+3)
        else:
            assert b == 3 and k == 200024
            # At m=k-1 the two symmetric splits (11,11) and (12,12)
            # bound coverage by lines of opposite slopes. The intersection
            # is an upper bound even for fractional divisions of the budget.
            H = F0+5
            def line(s):
                f = (3**s-1)//2
                return f*H, k-1-2*s-f
            p, q = line(11)
            r, s = line(12)
            assert q > 0 > s
            u = F(r-p, q-s)
            obstruction = p+u*q
            assert r+u*s == obstruction
        assert x["fail_at"]["reach"] <= obstruction < n <= x["pass_at"]["reach"]
        audit_prediction(n, b, t, e, z["generic"])
        assert max(z["bracket"][0], z["generic"]["lower"]) <= k
        assert k <= min(z["bracket"][1], z["generic"]["names"])
        checked.append(k)
    assert checked == [37, 200024]
    return checked


def audit_twins(x):
    # Enumerate 2^8 terminal events. Each gives an affine lower bound
    # on all readers, including every probability between tabulated knots.
    assert x["boxes"] == [[[F(i, 11), F(11-i, 11)] for i in z] for z in [(3, 1), (9, 6)]]
    lines = []
    for left, right in x["boxes"]:
        def event(mask, p):
            total = F()
            for i in range(8):
                if mask >> i & 1:
                    mode, symbol, suffix = i >> 2, i >> 1 & 1, i & 1
                    a = [1-p, p][symbol]
                    b = F(3 if symbol == mode else 1, 4)
                    total += F(2-mode, 3)*(a*left[suffix]-b*right[suffix])
            return total
        cuts = set()
        for mask in range(256):
            y = event(mask, 0)
            cuts.add((y, event(mask, 1)-y))
        lines.append(cuts)
    lines.append(lines[0] | lines[1])
    must_contain = [{(F(23, 66), -F(8, 33)), (F(13, 66), F(8, 33))},
                    {(F(9, 22), -F(3, 11)), (0, F(6, 11))}]
    for results, needed in zip(lines, must_contain):
        assert needed <= results
    for cuts, (arg, cost) in zip(lines, x["mins"]):
        assert 0 < arg < 1 and max(a+b*arg for a, b in cuts) == cost
        slopes = [b for a, b in cuts if a+b*arg == cost]
        assert min(slopes) < 0 < max(slopes)
    assert [y for p, y in x["mins"]] == [F(3, 11), F(3, 11), F(111, 374)]
    for p, ys in x["table"]:
        assert ys == [max(a+b*p for a, b in cuts) for cuts in lines]
    assert x["before"] == [F(1, 12), F(1, 12)]
    for p, v in x["after"]:
        assert v == [p/3, (1-p)/3] and max(v) >= F(1, 6)
    assert [max(v) for p, v in x["after"]] == [F(1, 3), F(1, 6), F(1, 3)]


if __name__ == "__main__":
    data = unpack(json.loads((Path(__file__).parent/"records"/"suffix.json").read_text()))
    audit_twins(data["twins"])
    probes, slots, peak, count = audit_plans(data)
    repetitions = audit_repeated(data)
    caps, masks = audit_small(data)
    widths = audit_big(data["enormous"])
    print(f"suffix audit: {probes} exact probes, {slots} width checks, {count} generated labels, "
          f"{peak} peak nondominated, {repetitions} repeat counts, {caps} budgets, "
          f"{masks} threshold subsets, large exact widths {widths}, 512 twin events")
