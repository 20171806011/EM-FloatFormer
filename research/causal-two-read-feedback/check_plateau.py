"""Independent interval and automaton solvers for the direct experiment."""
from fractions import Fraction as Q
from itertools import combinations, product
from collections import Counter

from plateau import RankWriter, demo
from raw import SIGNS, circle, direct


def grid_solver(k, q, budget):
    """Exhaust two labelled sets on {-1,-1+1/q,...,1}, allowing overlaps.

    For each pair of rows the allowed real interval has centre h and
    radius sqrt(r/budget.denominator), in units 1/(2q). Shortest overlap
    chains give the minimum number of early names without a grid on x.
    """
    values = tuple(range(-q, q+1))
    d = budget.denominator
    nodes = {}
    starts, ends = set(), set()
    for x, y in product(values, repeat=2):
        h = x+y
        r = 4*q*q*budget.numerator - (x-y)**2*d
        if r >= 0:
            node = x, y
            nodes[node] = h, r
            if (h+2*q)**2*d <= r:
                starts.add(node)
            if (h-2*q)**2*d <= r:
                ends.add(node)
    adjacent = {a: set() for a in nodes}
    for a, b in combinations(nodes, 2):
        h, r = nodes[a]
        j, s = nodes[b]
        m = (h-j)**2*d-r-s
        if m <= 0 or m*m <= 4*r*s:
            adjacent[a].add(b)
            adjacent[b].add(a)

    def cost(left, right):
        active = set(product(left, right)) & nodes.keys()
        stack = active & starts
        seen = set()
        n = 1
        while stack:
            if stack & ends:
                return n
            seen |= stack
            stack = set().union(*(adjacent[v] for v in stack)) & active - seen
            n += 1
        return None

    counts, wins = Counter(), []
    for split in range(1, k//2+1):
        for left in combinations(values, split):
            for right in combinations(values, k-split):
                n = cost(left, right)
                counts["infeasible" if n is None else str(n)] += 1
                if n is not None:
                    wins.append((n, left, right))
    return dict(counts), wins


def refine(n, w):
    """Use a uniform physical grid, all possible two-arm assignments and
    deterministic partition refinement. Does not use the seam orbit."""
    den = (n*n+1)//2 if n % 2 else n
    slots = range(n+1)
    choices = [(i, j) for i in slots for j in slots if i % 2 == 0 and j % 2]
    output = []
    for r in range(den):
        lo, mid, hi = [Q(2*r+a, den)-1 for a in (0, 1, 2)]
        options = []
        for i, j in choices:
            def loss(t):
                return ((w.knots[i]-t)**2+(w.knots[j]-t)**2)/2

            if loss(mid) <= w.floor:
                assert max(loss(lo), loss(hi)) <= w.floor
                options.append((i, j))
        assert len(options) == 1
        output.append(options[0])
    assert len(set(output)) == n
    trans = [tuple((r+den*b)//2 for b in (0, 1)) for r in range(den)]
    seen = {0}
    while True:
        more = seen | {s for i in seen for s in trans[i]}
        if more == seen:
            break
        seen = more
    assert len(seen) == den
    partition = output
    trace = [n]
    while True:
        signatures = [(partition[i], partition[a], partition[b])
                      for i, (a, b) in enumerate(trans)]
        ids = {v: i for i, v in enumerate(sorted(set(signatures)))}
        nxt = [ids[z] for z in signatures]
        if len(ids) == trace[-1]:
            break
        trace.append(len(ids))
        partition = nxt
    assert trace[-1] == w.widths()[0]
    return trace


def check_machine(n):
    w = RankWriter(n, False)
    cells = tuple(zip(w.labels, w.labels[1:]+(Q(1),)))
    for i, (l, r) in enumerate(cells):
        for b, j in enumerate(w.table[i]):
            l1, r1 = cells[j]
            assert l1 <= (l+b)/2 and (r+b)/2 <= r1
        tags = [w.hand((1, i), z)[1] for z in SIGNS]
        for x in (l, r):
            assert sum((2*x-1-w.knots[j])**2 for j in tags) <= 2*w.floor
    if not n % 2:
        assert len(cells) == n
    if n % 2:
        # Independently use signed modular multiples of small integers.
        d = (n*n+1)//2
        orbit = set()
        for j in range(1, (n+1)//2):
            for start in (j, -j):
                u = start % d
                while u not in orbit:
                    orbit.add(u)
                    u = 2*u % d
        assert {Q((n*i) % d, d) for i in orbit} == set(w.labels[1:])
    return {"tiles": n, "budget": w.floor, "stream": len(cells),
            "refinement": refine(n, w) if n <= 15 else None}


def raw_checks():
    witness = []
    for t, e in product((Q(1, 4), Q(1, 3), Q(2, 5)), SIGNS):
        ux, uy = circle(t)
        amp = 4*uy/ux
        x = (amp-2)/2
        assert 0 <= x <= 1
        a = (1, 0)
        b = {z: (ux, e*z*uy) for z in SIGNS}
        reports = {(z, y): (8*z, y*4/ux) for z, y in product(SIGNS, repeat=2)}
        risk, ref, fee, _ = direct(x, e, a, b, reports)
        assert fee == 0 and risk == ref
        fixed = {(z, y): (8*z, y*4) for z, y in product(SIGNS, repeat=2)}
        fee0 = direct(x, e, a, {-1: a, 1: a}, fixed)[2]
        assert fee0 == amp*amp
        gap_wrong = direct(x, -e, a, b, reports)[2]
        assert gap_wrong == 4*amp*amp
        mixed = direct(x, e, a, {-1: (0, 1), 1: (0, 1)}, fixed)[3]
        assert mixed == e*amp/32
        witness.append((x, e, ref, fee0, gap_wrong, mixed))
    return witness


def check_plateau():
    grid = []
    for n, den in ((2, 4), (3, 10), (4, 4)):
        fee = RankWriter(n, False).floor
        counts, wins = grid_solver(n+1, den, fee)
        assert min(v[0] for v in wins) == n
        below, none = grid_solver(n+1, den, fee-Q(1, 10000))
        assert not none
        grid.append({"n": n, "focus_denominator": den, "at_floor": counts,
                     "at_floor_minus_1e-4": below, "example_integer_foci": min(wins)[1:]})
    runs = [check_machine(n) for n in (*range(1, 16), 21, 31, 51, 101)]
    assert runs[2]["stream"] == 5 and runs[4]["stream"] == 13
    return {"grid": grid, "raw_truth": raw_checks(), "ranks": runs,
            "example": demo(3, True, "01011", "10010", -1, 1, "V")}
