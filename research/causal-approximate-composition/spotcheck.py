"""Independent tiny oracle. No import of the solver or archived results."""
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise RuntimeError("enable assertions")


def color(tag, x, a):
    if a >= 3:
        return a-3
    if tag == "A":
        return 1
    return int((x+a) % 3 < 2)


def raw(tag):
    # The world draws an old label and an independent hidden cell.
    high = Q(1, 2) if tag == "A" else Q(1, 6)
    for j, mass in enumerate([1-high, high]):
        for x in range(3):
            compatible = [y for y in range(3) if color(tag, x, y) == j]
            if not compatible:
                compatible = [3+j]
            for r in compatible:
                yield x, r, mass/(3*len(compatible))


def all_local(tag, erased):
    raw_paths = list(raw(tag))
    assert sum(w for _, _, w in raw_paths) == 1
    observed = {r for _, r, _ in raw_paths}
    names = [None] if erased else sorted(observed)
    actions = []
    for name in names:
        actions.append([a for a in range(5) if all(
            int(r < 3)+int(a >= 3) <= 1 for r in observed if erased or name == r)])
    rows, count = set(), 0
    for table in product(*actions):
        controller = dict(zip(names, table))
        weights = [Q(0), Q(0)]
        for x, r, w in raw_paths:
            a = controller[None if erased else r]
            assert int(r < 3) + int(a >= 3) <= 1
            weights[color(tag, x, a)] += w
        rows.add(tuple(weights))
        count += 1
    return rows, count


def terminal(event, bit):
    if not bit:
        return Q(event)
    # Enumerate truth, observed bit, and all four deterministic response
    # tables. This is a fresh target. No old record is scored.
    z = Q(1, 8)+event*Q(1, 4)
    val = min(sum(Q(1, 2)*(1-z if obs == truth else z)*(rule[obs] != truth)
                  for obs in (0, 1) for truth in (0, 1))
              for rule in product((0, 1), repeat=2))
    assert val == z
    return val


def risk(route, loss, rows):
    root, l, r = route
    # After the public output, each reached node has one common setting
    # table, valid at every hidden cell consistent with that observation.
    child = [min(sum(p*loss[2*i+j] for j, p in enumerate(f)) for f in rows[tag])
             for i, tag in enumerate([l, r])]
    return min(sum(x*y for x, y in zip(child, f)) for f in rows[root])


def physical():
    tables = {(x, e): all_local(x, e) for x in "AB" for e in (False, True)}
    full = {x: tables[x, False][0] for x in "AB"}
    erased = {x: tables[x, True][0] for x in "AB"}
    assert erased["B"] == {(Q(1, 3), Q(2, 3))}
    assert erased["A"] == {(0, 1)}
    assert [tables[x, e][1] for x in "AB" for e in (False, True)] == [135, 3, 27, 3]
    costs = dict(A=2, B=1)
    routes = [r for r in product("AB", repeat=3) if costs[r[0]]+max(map(costs.get, r[1:])) <= 3]
    assert len(routes) == 5
    for bit in [False, True]:
        worst = {}
        for route in routes:
            best = None
            for event in product([0, 1], repeat=4):
                loss = [terminal(e, bit) for e in event]
                gap = risk(route, loss, erased)-risk(route, loss, full)
                best = gap if best is None else max(gap, best)
            worst[route] = best
        fixed = max(g for (_, l, r), g in worst.items() if l == r)
        active = max(worst.values())
        assert fixed == (Q(7, 48) if bit else Q(7, 12))
        assert active == (Q(1, 6) if bit else Q(2, 3))
        assert worst["B", "B", "A"] == active


def three_names():
    # Build the explicit three-message witness in integer half-units.
    # No use of profile knots, interval search, or quantile routines.
    for a in range(3, 70):
        n = 3*a
        cuts = (a-1, 2*a, n)
        units = [0]*(a-2)+[1]*4+[2]*(2*a-4)+[4, 2*a]
        assert len(units) == n and sum(units) == 2*n
        decoder = [[0]*n for _ in cuts]
        source, left = 0, 2*cuts[0]
        for i, v in enumerate(units, 1):
            while v:
                if not left:
                    source += 1
                    left = 2*(cuts[source]-cuts[source-1])
                assert i >= cuts[source]
                take = min(left, v)
                decoder[source][i-1] += take
                left -= take
                v -= take
        assert left == 0 and source == 2
        p = [Q(0)]*n
        for i in range(1, n+1):
            name = next(m for m, t in enumerate(cuts) if t >= i)
            d = decoder[name]
            for j, v in enumerate(d, 1):
                if v:
                    assert j >= i
                    p[j-1] += Q(v, sum(d)*n)
        assert p == [Q(x, 2*n) for x in units]
        tv = sum(abs(y-Q(1, n)) for y in p)/2
        pair_error = sum(abs(a*y-Q(b, n))/3 for y in p for a, b in [(1, 2), (2, 1)])/2
        assert tv == Q(1, 3)
        assert pair_error == Q(5, 9)-Q(4, 3*n)


def common():
    # Compute the entire piecewise-linear objective by enumerating its
    # breakpoints. Check all 2^4 terminal events for each prior multiplier.
    biases = [Q(1, 4), Q(3, 4)]
    z = [Q(1, 2), Q(1), Q(3, 2)]
    points = {Q(0), Q(1)}
    for x, y in product(biases, z):
        points.update([x/y, 1-(1-x)/y])
    P = sorted(t for t in points if 0 <= t <= 1)
    ref = [Q(1, 6), Q(1, 2), Q(1, 4), Q(1, 12)]

    def score(t, y):
        dist = [2*t/3, 2*(1-t)/3, t/3, (1-t)/3]
        return max(sum(v*(y*p-q) for v, p, q in zip(mask, dist, ref))
                   for mask in product((0, 1), repeat=4))
    shared = min(sum(w*score(t, y) for w, y in zip([1, 2, 1], z))/4 for t in P)
    separate = sum(w*min(score(t, y) for t in P) for w, y in zip([1, 2, 1], z))/4
    assert (shared, separate, shared-separate) == (Q(1, 4), Q(5, 24), Q(1, 24))


if __name__ == "__main__":
    physical()
    three_names()
    common()
    print("Independent sensor, bit, common-decoder and three-name checks passed.")
