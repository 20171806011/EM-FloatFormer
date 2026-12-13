"""Independent structural checks. No package imports.

For tiny ordered inputs use all threshold sets and a lower convex hull,
not the finite price scan or hitting algorithm. Also check LP certificates,
rare-path arithmetic and all ternary count tables through denominator 8.
"""
from collections import defaultdict
from fractions import Fraction as R
from itertools import accumulate, combinations, product
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("enable assertions")


def unpack(x):
    if isinstance(x, dict):
        return {k: unpack(v) for k, v in x.items()}
    if isinstance(x, list):
        return [unpack(t) for t in x]
    return R(x) if isinstance(x, str) and x and x[0] in "-0123456789" else x


def direct(p, q):
    assert len(p) == len(q) and sum(p) == sum(q) == 1 and min(p) >= 0 and min(q) > 0
    tv = sum(abs(u-v) for u, v in zip(p, q))/2
    two = sum(abs(u-2*v)+abs(2*u-v) for u, v in zip(p, q))/6
    return tv, two


def verify_table(q, c, b, w):
    G, f = w["decoder"], w["writer"]
    n, m = len(q), w["names"]
    assert len(f) == n and len(G) == m and set(f) == set(range(m))
    assert all(len(r) == n and min(r) >= 0 and sum(r) == 1 for r in G)
    slack = max(c[i]-c[j] for i in range(n) for j, x in enumerate(G[f[i]]) if x > 0)
    assert slack == w["used_slack"] <= b
    p = [sum(q[i]*G[f[i]][j] for i in range(n)) for j in range(n)]
    assert w["output"] == p
    tv, post = direct(p, q)
    assert tv == w["used_tv"]
    return tv, post


def convex_minorant(q, c, b, H):
    # Cap at prefix i = mass which can legally reach that prefix.
    Q = list(accumulate(q))
    assert H[-1] == len(q)-1
    hull = [(R(0), R(0))]
    for x, bill in zip(Q, c):
        y = max((Q[j] for j in H if c[j] <= bill+b), default=R(0))
        while len(hull) >= 2:
            a, t = hull[-2]
            d, v = hull[-1]
            if (v-t)*(x-d) < (y-v)*(d-a):
                break
            hull.pop()
        hull.append((x, y))
    p = []
    k = 1
    for u, x in zip(q, Q):
        while x > hull[k][0]:
            k += 1
        a, t = hull[k-1]
        d, v = hull[k]
        p.append(u*(v-t)/(d-a))
    return direct(p, q)


def tables(q, c, b, width):
    n = len(q)
    for k in range(1, width+1):
        for t in combinations(range(n-1), k-1):
            tv, post = convex_minorant(q, c, b, t+(n-1,))
            yield k, tv, post


def ordered(record):
    count = 0
    for e in record["names"]:
        q, c, b = e["q"], e["cost"], e["b"]
        all_here = list(tables(q, c, b, len(q)))
        count += len(all_here)
        for key, condition in [
            ("identity", lambda t, v: t == 0),
            ("standard", lambda t, v: v <= R(1, 3)),
            ("tv", lambda t, v: t <= R(1, 3)),
        ]:
            w = e[key]
            assert w["names"] == min(m for m, t, v in all_here if condition(t, v))
            assert condition(*verify_table(q, c, b, w))
        dif = sorted({x-y for x in c for y in c if x >= y})
        catalog = {s: list(tables(q, c, s, len(q))) for s in dif}
        for row in e["tradeoff"]:
            m = row["names"]
            assert row["min_tv"] == min(t for k, t, _ in all_here if k <= m)
            assert row["best_fixed"] == min(
                (v for k, t, v in all_here if k <= m and t <= R(1, 3)), default=None)
            assert row["min_profile_slack"] == min(s for s in dif if
                any(k <= m and v <= R(1, 3) for k, _, v in catalog[s]))
            assert row["min_tv_slack"] == min(s for s in dif if
                any(k <= m and t <= R(1, 3) for k, t, _ in catalog[s]))
    for e in record["three"]:
        n = e["n"]
        q, c = [R(1, n)]*n, list(range(n))
        t, v = verify_table(q, c, 0, e["generic"]["witness"])
        assert t == R(1, 3) and v == e["minimum"]
        all_here = list(tables(q, c, 0, 3))
        count += len(all_here)
        assert min(t for _, t, _ in all_here) == e["min_tv"]
        assert min(v for _, t, v in all_here if t <= R(1, 3)) == e["minimum"]
    return count


def ternary():
    # L1 over full products, including cases where support containment fails.
    # The equal-TV gain inequality itself needs no support restriction.
    total = supported = attained = 0
    max_gap = R(0)
    for n in range(2, 9):
        laws = [(a, b, n-a-b) for a in range(n+1) for b in range(n+1-a)]
        groups = defaultdict(list)
        for P, Q in product(laws, repeat=2):
            d = sum(abs(x-y) for x, y in zip(P, Q))//2
            groups[d].append(tuple(zip(P, Q)))
        for d, group in groups.items():
            legal = {a: all(x == 0 or y > 0 for x, y in a) for a in group}
            # Cache local rows, retaining multiplicity of the original tables.
            weights = {(p, q, a): sum(abs(p*u-q*v) for u, v in a)
                       for p in range(n+1) for q in range(n+1) for a in group}
            for B in group:
                xx = [weights[p, q, B] for p, q in B]
                same = sum(xx)
                for A in group:
                    xy = [weights[p, q, A] for p, q in B]
                    after = sum(max(x, y) for x, y in zip(xx, xy))
                    fixed = max(same, sum(xy))
                    gain = after-fixed
                    assert 0 <= 3*gain <= 2*d*(n-d) and 12*gain <= 2*n*n
                    if 12*gain == 2*n*n:
                        attained += 1
                        max_gap = max(max_gap, R(gain, 2*n*n))
                    supported += legal[B] and legal[A]
                    total += 1
    assert max_gap == R(1, 12) and attained > 0
    return total, supported, attained


def dual(result, limits, q):
    # Independently rebuild the sign and constant of the separating
    # inequality. Applies to the one-name examples, no phase-I variables.
    assert not result["ok"]
    coefs = defaultdict(R)
    rhs = R(0)
    for tag, amount in result["dual"]:
        assert amount > 0
        if tag[0] == "row":
            assert tag[1] == 0 and tag[2] in (-1, 1)
            rhs += amount*tag[2]
            for m, s in result["edges"]:
                assert m == 0
                coefs["g", s] += amount*tag[2]
        elif tag[0] == "hinge":
            _, e, z, x, s = tag
            assert e == 0 and z in limits
            rhs += amount*z*q[x][s]
            if [0, s] in result["edges"]:
                coefs["g", s] += amount*sum(q[x])
            coefs["u", z, x, s] -= amount
        else:
            assert tag[0] == "bound"
            _, e, z = tag
            assert e == 0
            rhs += amount*limits[z]
            for x in range(len(q)):
                for s in range(len(q[x])):
                    coefs["u", z, x, s] += amount
    assert min(coefs.values()) >= 0 and rhs == result["contradiction"] < 0


def rerun(rec):
    q = [[R(1, 6), R(1, 2)], [R(1, 4), R(1, 12)]]
    d = rec["decoder"]
    dual(d["incompatible"], {1: R(1, 6), 2: 0}, q)
    dual(d["below"], {1: R(1, 6)-d["delta"]}, q)
    eps = R(1, 10**35)
    dual(rec["rare"]["too_small"], {1: 1-2*eps}, [[1-eps, eps]])
    for x in rec["rare"]["samples"]:
        prob = x["per_call"]
        n = x["n"]
        assert prob**n == x["all_costly"]
        assert x["service_lost_at_all_smaller_slack"] == (1-prob)**n/2
        assert x["at_slack_n_minus_one"]["chance_risk"] == R(3, 7)
    for x in rec["line"]:
        n = x["n"]
        assert x["alternative"]*n*(n+1) == 1
        assert x["canonical"]*n*(n+1) == n-1
        assert x["squared_ratio"] == R((n-1)**2, n*(n+1))
    assert len(rec["growth"]) == 13
    for row in rec["growth"]:
        k, n = row["k"], row["n"]
        assert n == 3*(2**k-1)
        for key, count in [("tv_hits", 3), ("menu_hits", 2*k)]:
            actual = [i+1 for i in row[key]]
            assert len(actual) == count and actual[-1] == n
            h = 0
            for stop in actual:
                # Last already covered rank follows by solving the prefix
                # inequalities at the previous selected rank h.
                if key == "menu_hits":
                    stop_before = min(2*h, (n+h)//2)
                else:
                    stop_before = min(n-1, h+n//3)
                assert stop == stop_before+1
                h = stop
    for d, f, a in rec["schedule"]["sharp_rows"]:
        assert a-f == d*(1-d)/3


if __name__ == "__main__":
    record = unpack(json.loads((Path(__file__).parent/"records"/"exact.json").read_text()))
    rerun(record)
    count = ordered(record)
    total, supported, attained = ternary()
    print(f"Independent checks passed. {count} threshold sets at reported slack, "
          f"{total} ternary pairs ({supported} support-preserving, {attained} peak).")
