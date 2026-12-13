"""Exact local comparison and adaptive schedules with finite menus."""
from collections import defaultdict
from fractions import Fraction as F
from functools import cache

ZERO, ONE = F(0), F(1)


def exact(x):
    if isinstance(x, (int, str, F)):
        return F(x)
    raise TypeError("use an integer, a rational string or a Fraction")


def law(x):
    x = tuple(map(exact, x))
    if not x or min(x) < 0 or sum(x) != 1:
        raise ValueError(f"invalid law {x}")
    return x


def pair(p, q):
    p, q = law(p), law(q)
    if len(p) != len(q) or any(a > 0 and b == 0 for a, b in zip(p, q)):
        raise ValueError("unequal alphabets or new support")
    return p, q


def coin(p, q):
    p, q = exact(p), exact(q)
    return pair((p, 1-p), (q, 1-q))


def phi(box, z=1):
    z = exact(z)
    if z < 0:
        raise ValueError("knots are nonnegative")
    return sum(max(ZERO, x-z*y) for x, y in zip(*box))


def knots(box):
    return sorted({ZERO} | {x/y for x, y in zip(*box) if y})


def weaker(actual, bound):
    return all(phi(actual, z) <= phi(bound, z) for z in knots(bound))


def two(first, second):
    return sum(max(ZERO, x*u-y*v) for x, y in zip(*first) for u, v in zip(*second))


def isolate(actual, bound):
    """Return a legal binary prefix witnessing a failed substitution, if any."""
    for z in knots(bound):
        diff = phi(actual, z)-phi(bound, z)
        if diff > 0:
            a = ONE if z <= 1 else 1/(z+diff/2)
            prefix = coin(a, a*z)
            gap = two(prefix, actual)-two(prefix, bound)
            assert z > 0 and gap >= a*diff/2 > 0
            return dict(knot=z, violation=diff, prefix=prefix, tv_gap=gap)
    return None


def gate(boxes, root, menu, toll, *, u=ONE, v=ONE):
    """A node has a finite menu of (box-name, next-node). Empty means terminal.

    State = (public schedule node, current left/right likelihood ratio).
    The choice recorded here belongs to the error envelope. In general it is
    not the controller's observation or permission. Nodes form a finite DAG.
    """
    u, v = exact(u), exact(v)
    if u < 0 or v <= 0 or any(toll[k] < 0 for k in boxes):
        raise ValueError("need u >= 0, v > 0 and nonnegative tickets")
    for b in boxes.values():
        if pair(*b) != b:
            raise ValueError("construct each box with pair or coin first")
    choice = {}
    visiting = set()

    @cache
    def options(node):
        return tuple(menu(node))

    @cache
    def height(node):
        if node in visiting:
            raise ValueError("schedule contains a cycle")
        visiting.add(node)
        h = max((height(child)+1 for _, child in options(node)), default=0)
        visiting.remove(node)
        return h

    depth = height(root)

    @cache
    def solve(node, z):
        if not options(node):
            return max(ZERO, z-1)
        best = None
        for name, child in options(node):
            val = sum(q*solve(child, z*p/q) for p, q in zip(*boxes[name]) if q)
            if best is None or val > best:
                best = val
                choice[node, z] = name, child
        return best

    value = v*solve(root, u/v)
    # Forward replay of the selected menu. Aggregate paths without exposing
    # the analytical likelihood ratio to the implemented decision rule.
    buckets = [defaultdict(F) for _ in range(depth+1)]
    buckets[depth][root, u/v, 0] = ONE
    usage = defaultdict(F)
    l = r = ptotal = qtotal = ZERO
    visited = 0
    for level in reversed(range(depth+1)):
        for (node, z, cost), mass in buckets[level].items():
            visited += 1
            if not options(node):
                l += mass*z*(z > 1)
                r += mass*(z > 1)
                ptotal += mass*z
                qtotal += mass
                usage[cost] += mass
                continue
            name, child = choice[node, z]
            for p, q in zip(*boxes[name]):
                if q:
                    buckets[height(child)][child, z*p/q, cost+toll[name]] += mass*q
    assert ptotal == u/v and qtotal == 1 and v*(l-r) == value
    return dict(value=value, left=(v*l/u if u else None), right=r,
                depth=depth, states=solve.cache_info().currsize,
                reached=visited, cost_mass=sorted(usage.items()), peak_cost=max(usage),
                first=None if not options(root) else choice[root, u/v][0])


def budget_run(boxes, toll, horizon, cap):
    """Exactly horizon calls and at most cap total integer tickets."""
    if not boxes or set(boxes) != set(toll) or any(type(i) is not int or i < 0
            for i in [horizon, cap, *toll.values()]):
        raise ValueError("use nonnegative integer resources and matching menus")
    base = min(toll.values())
    if cap < horizon*base:
        raise ValueError("cannot pay for the required number of calls")

    def menu(state):
        n, b = state
        if n:
            for k, t in toll.items():
                if b >= t+(n-1)*base:
                    yield k, (n-1, b-t)
    ans = gate(boxes, (horizon, cap), menu, toll)
    assert ans["peak_cost"] <= cap
    return ans


def grid_round(box, cells):
    """Round the repaired row while preserving both supports and dominance."""
    p, q = pair(*box)
    m = len(p)
    if type(cells) is not int or cells < m:
        raise ValueError("need at least one cell per letter for the uniform guarantee")
    n = cells - m + 1
    alpha = F(n, cells)
    w = [-((-n*x)//1) for x in p]
    assert sum(w) <= cells
    w[next(i for i, x in enumerate(p) if x)] += cells-sum(w)
    p2 = tuple(F(x, cells) for x in w)
    beta = tuple(a-alpha*x for a, x in zip(p2, p))
    assert min(beta) >= 0
    q2 = tuple(alpha*y+b for y, b in zip(q, beta))
    out = pair(p2, q2)
    assert all(bool(a) == bool(b) for row, new in zip(box, out) for a, b in zip(row, new))
    assert weaker(out, box)
    return out
