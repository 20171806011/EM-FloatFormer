"""Independent exact audit. Imports no producer or verification helper."""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from collections import Counter
import json

if not __debug__:
    raise RuntimeError("enable assertions")


def parse(x):
    if isinstance(x, dict):
        return {k: parse(v) for k, v in x.items()}
    if isinstance(x, list):
        return [parse(v) for v in x]
    if isinstance(x, str) and x[:1] in "0123456789-":
        return F(x)
    return x


def valid(A):
    p, q = A
    assert len(p) == len(q) and sum(p) == sum(q) == 1
    assert all(a >= 0 and b >= 0 and (not a or b) for a, b in zip(p, q))


def event_value(A, z):
    p, q = A
    # All events up to size four, L1 identity for larger alphabets.
    if len(p) <= 4:
        return max(sum((a-z*b for j, (a, b) in enumerate(zip(p, q)) if mask >> j & 1), F())
                   for mask in range(1 << len(p)))
    return (1-z+sum(abs(x-z*y) for x, y in zip(p, q)))/2


def grid(B):
    valid(B)
    return sorted({F()} | {F(x, y) for x, y in zip(*B) if y})


def min_vertex(lines):
    # Dual polyhedron in two variables. Enumerate line intersections,
    # including both positivity axes, without the producer's price cases.
    forms = [(F(0), F(1), F(0))]+[(F(1), x, y) for x, y in lines]
    assert any(x == 0 and y == 0 for x, y in lines)
    best = None
    for (p, q, r), (u, v, w) in combinations(forms, 2):
        det = p*v-q*u
        if not det:
            continue
        left, right = (r*v-q*w)/det, (p*w-r*u)/det
        if best is not None and left+right >= best:
            continue
        if all(a*left+b*right >= c for a, b, c in forms):
            best = left+right
    assert best is not None
    return best


def dual(modes, B, proof=None):
    for A in modes:
        valid(A)
    lines = [(x, max(event_value(A, x) for A in modes)-event_value(B, x)) for x in grid(B)]
    exact = min_vertex(lines)
    if proof is not None:
        assert exact == proof["fee"]
        a, b = proof["split"]
        assert a+b == exact and min(a, b) >= 0
        assert [[x, y] for x, y in lines] == [r[:2] for r in proof["cuts"]]
        for x, val, mode in proof["cuts"]:
            assert event_value(modes[mode], x)-event_value(B, x) == val <= a+b*x
    return exact


def gap(modes, B, w):
    C, choice = w["prefix"], w["choice"]
    valid(C)
    assert len(C[0]) == len(choice) == 2
    def variation(boxes):
        return sum(abs(u*x-v*y)
                   for i, (u, v) in enumerate(zip(*C))
                   for x, y in zip(*boxes[choice[i]]))/2
    delta = variation(modes)-variation([B]*len(modes))
    assert w["gap"] == delta
    return delta


def boundary(rows, tests):
    counts = Counter()
    for row in tests["rows"]:
        modes, ref = row["modes"], row["ref"]
        fee = dual(modes, ref, row["result"])
        counts[row["result"]["reason"]] += 1
        if fee:
            assert fee*F(9999, 10000) < gap(modes, ref, row["probe"]) <= fee
        else:
            assert row["probe"] is None
    assert counts == tests["counts"] and len(counts) == 4
    for row in rows:
        c, B, modes = row["c"], row["prefix"], row["modes"]
        assert dual(modes, B, row["common"]) == row["expected"] == c/(2*(1+c))
        for A, check in zip(modes, row["split"], strict=True):
            assert dual([A], B, check) == c/4
        for k, trial in row["near"]:
            value = gap([modes[1]], B, trial)
            assert (1-F(1, 10**k))*c/4 < value < c/4
    return sum(counts.values())


def check_infeasible(report, old, box, d):
    # Rebuild the inequality represented by each sparse dual tag.
    # One output name and one immutable mark. Keep symbolic variables.
    coeff, rhs = Counter(), F()
    for tag, mass in report["dual"]:
        assert mass > 0
        key, *args = tag
        if key == "row":
            name, sign = args
            assert name == 0 and sign in (-1, 1)
            for j in range(len(old[0])):
                coeff["p", j] += sign*mass
            rhs += sign*mass
        elif key == "split_limit":
            assert not args
            coeff["b"] += mass
            rhs += d*mass
        elif key == "moving_hinge":
            e, z, mark, j = args
            assert mark == 0 and z in grid(box) and 0 <= e < len(old)
            assert 0 <= j < len(old[e])
            coeff["p", j] += mass
            coeff["y", e, z, j] -= mass
            rhs += mass*z*old[e][j]
        else:
            assert key == "moving_bound"
            e, z = args
            assert z in grid(box) and 0 <= e < len(old)
            for j in range(len(old[e])):
                coeff["y", e, z, j] += mass
            coeff["b"] += (1-z)*mass
            rhs += (event_value(box, z)+d)*mass
    assert min(coeff.values()) >= 0 and rhs < 0


def optimized(rows):
    programs = 0
    for row in rows:
        n = row["n"]
        u = F(1, n)
        # Each old law has one distinguished coordinate and equal
        # remaining masses. Recompute those masses by normalization.
        old = []
        for head in [(1+u)/2, u*u]:
            for i in range(n):
                old.append([head if i == j else (1-head)/(n-1) for j in range(n)])
        h = F(n, n+2)
        B = [[h, 1-h], [1-h, h]]
        modes = [[[u]*n, q] for q in old]
        assert row["separate"] == max(dual([A], B) for A in modes) == u*u
        assert row["joint"] == dual(modes, B) == gap(modes, B, row["witness"]) == 2*h*u*u
        # The achievability check is direct. For the lower bound, the
        # smallest decoder mass is <=u and the largest >=u. The two
        # corresponding distinguished marks force these deficits.
        assert 2*u*old[0][0]-u == 2*u*u-old[-1][-1] == u*u
        assert (1+2*u)*row["joint"] == 2*u*u
        if row["program"]:
            win, fail = row["program"]["ok"], row["program"]["short"]
            assert win["margin"] == row["joint"] == fail["margin"]+F(1, 10**18)
            assert win["report"]["ok"] and not fail["report"]["ok"]
            p, = win["report"]["decoder"]
            assert p == [u]*n
            a, b = win["report"]["allowance"]
            assert min(a, b) >= 0 and a+b == win["margin"]
            assert all(event_value([p, q], z) <= event_value(B, z)+a+b*z
                       for q in old for z in grid(B))
            check_infeasible(fail["report"], old, B, fail["margin"])
            programs += 2
    return programs


def uniform(rows):
    trials, masks, larger = 0, 0, 0
    for item in rows["small"]:
        n, b = item["n"], item["b"]
        limits = []
        for mask in range(1 << (n-1)):
            # All threshold sets ending at n. A gap s -> t forces
            # two independent one-sided prices at the prefix t-1.
            left, right, s = 0, 0, 0
            for t in range(1, n+1):
                if t == n or mask >> (t-1) & 1:
                    left = max(left, t-1-b*s)
                    right = max(right, n-s-b*(n-t+1))
                    s = t
            fixed = F(left+right, n*(b+1))
            all_modes = max(fixed, F(max(left, right), n*b))
            limits.append((1+mask.bit_count(), fixed, all_modes))
        masks += len(limits)
        for d, f, g in item["values"]:
            assert f == min(m for m, v, w in limits if v <= d)
            assert g == min(m for m, v, w in limits if w <= d)
            assert 0 <= g-f <= 1
            trials += 1
            larger += int(g > f)
    assert trials == rows["cases"] and larger == rows["larger"]
    for row in rows["sharp"]:
        k, n, d = row["k"], row["n"], row["target"]
        assert n == 4*(2**k-1) and 3*d*n == 1
        assert row["fixed"] == 2*k and row["universal"] == 2*k+1
        assert 3*(2**k-1) < n <= 3*(2**k-1)+2**k
    for row in rows["big"]:
        n, b, m, d = [row[k] for k in ["n", "b", "names", "d"]]
        first, last = row["limits"]
        F0, W = row["units"]
        assert F0 == int(n*(b+1)*d) and W == int(n*b*d)
        assert 1 <= first <= W+1 and b <= last <= W+b and first+last <= F0+b+1
        # Every certificate covering n in m-1 steps has to pass
        # a balanced split with the longer side put on the cheaper end.
        k, odd = divmod(m-1, 2)
        bound = (F0+b+1)*((b**k-1)//(b-1)) + odd*((F0+b+1)//2)*b**k
        assert row["before"] <= bound < n <= row["after"]
        s, count = 0, 0
        for start, size, rep in row["runs"]:
            assert start == s and rep >= 1 and size > 0
            for _ in range(rep):
                t = s+size
                assert t-1-b*s <= first-1 and n-s-b*(n-t+1) <= last-b
                s = t
                count += 1
        assert s == n and count == m
    return trials, masks


def general(rows):
    sets, awards, axes = 0, 0, 0
    for row in rows:
        q, c, slack, B = (row[t] for t in ("q", "c", "slack", "ref"))
        n, levels = len(q), []
        assert min(q) > 0 and sum(q) == 1 and c == sorted(c)
        Q = [sum(q[:i], F()) for i in range(n+1)]
        ref = [(x, event_value(B, x)) for x in grid(B)]
        for mask in range(1 << (n-1)):
            S = [j for j in range(1, n) if mask >> (j-1) & 1]+[n]
            U = [F()] + [max([F()] + [Q[j] for j in S if c[j-1] <= t+slack]) for t in c]
            lines = [(z, max(1-u-z*(1-v) for v, u in zip(Q, U))-base)
                     for z, base in ref]
            levels.append((len(S), min_vertex(lines)))
            sets += 1
        for entry in row["results"]:
            m, proof = entry["width"], entry["optimum"]
            code, d = proof["code"], proof["fee"]
            assert d == min(price for w, price in levels if w <= m)
            writer, reader = code["writer"], code["decoder"]
            assert len(reader) == proof["names"] == code["names"] <= m
            assert len(writer) == n and set(writer) == set(range(len(reader)))
            p = [F()]*n
            for i in range(n):
                r = reader[writer[i]]
                assert len(r) == n and min(r) >= 0 and sum(r) == 1
                for j, v in enumerate(r):
                    assert not v or c[i] <= c[j]+slack
                    p[j] += q[i]*v
            assert p == code["output"] and dual([(p, q)], B) == d
            a, b = proof["split"]
            assert min(a, b) >= 0 and a+b == d
            assert all(event_value((p, q), x)-base <= a+x*b for x, base in ref)
            assert proof["denominator"] % d.denominator == 0
            awards += 1
            axes += proof["total_axes"]
    return sets, awards, axes


def geometric(rows):
    for row in rows:
        k, d = row["k"], row["target"]
        n = 2*k
        S = (1 << n)-1
        assert row["fixed"] == k and row["universal"] == n and d == F(1, 3*S)
        q = [F(1 << i, S) for i in range(n)]
        p = [F()] + [a/2 for a in q[1:-1]]
        p.append(1-sum(p))
        # Every omitted threshold i prevents more than Q[i-1]
        # from reaching ranks <= i. Compare those events to the limit.
        old = F()
        for mass in q:
            assert (old+mass)/2-old == 3*d/2 > d
            old += mass
        # A deterministic pair writer and its single common reader.
        for j in range(1, n+1, 2):
            block = q[j-1]+q[j]
            assert p[j] == (block if j == n-1 else block/3)
            if j < n-1:
                assert p[j+1] == 2*block/3
        x = event_value((p, q), F(1, 2))-F(1, 2)
        y = event_value((p, q), F(2))/2
        assert x == 3*d/2 == row["actual"] and y == 0
        assert (x+y)*F(2, 3) == d
        assert 2*row["fixed"] == row["universal"]
    return len(rows)


if __name__ == "__main__":
    data = parse(json.loads((Path(__file__).parent/"records"/"margin.json").read_text()))
    points = boundary(data["boundary"], data["comparisons"])
    programs = optimized(data["optimized"])
    cases, uniform_sets = uniform(data["integers"])
    sets, awards, axes = general(data["general"])
    tight = geometric(data["geometric"])
    print(f"Independent margins passed: {points} comparisons, {programs} LP certificates, "
          f"{cases} uniform cases ({uniform_sets} sets), {awards} general optima "
          f"({sets} sets, {axes} reported split trials), {tight} sharp doubling cases.")
