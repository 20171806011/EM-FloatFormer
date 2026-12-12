"""Ordered memory. One common ceiling writer, all price points, exact arithmetic.

The indices of records in returned tables are zero-based. Grid coordinates
(i,j) are prefix lengths, 0..n. The DP is polynomial in the number of price
ordinates. No price-level product or controller table is searched.
"""
from bisect import bisect_left, bisect_right
from math import lcm
from functools import cache

from profiles import ZERO, ONE, F, exact, law, phi, gate
from ordered import cumulative, normalize, split, floor_row


def as_caps(mapping):
    caps = {}
    for key, val in (mapping or {}).items():
        k, v = exact(key), exact(val)
        if k < 0:
            raise ValueError("negative price argument")
        caps[k] = min(v, caps.get(k, ONE))
    return caps


def as_weights(mapping):
    weights = {}
    for key, val in mapping.items():
        k, v = exact(key), exact(val)
        if min(k, v) < 0:
            raise ValueError("nonnegative prices and weights required")
        if v:
            weights[k] = weights.get(k, ZERO)+v
    return weights


def ceiling_reader(q, c, b, p, hit):
    """Given ascending thresholds and a feasible output law, install one reader."""
    n, m = len(q), len(hit)
    if not m or min(hit) < 0 or hit[-1] != n-1 or list(hit) != sorted(set(hit)):
        raise ValueError("thresholds must be distinct, increasing and include the last rank")
    f = tuple(bisect_left(hit, i) for i in range(n))
    mass, G = [ZERO]*m, [[ZERO]*n for _ in hit]
    for i, j, w in split(q, p):
        t = f[i]
        if c[hit[t]] > c[j]+b:
            raise ValueError("requested output violates a capacity")
        mass[t] += w
        G[t][j] += w
    G = [law(x/mass[t] for x in row) for t, row in enumerate(G)]
    actual = law(sum(q[i]*G[f[i]][j] for i in range(n)) for j in range(n))
    assert actual == p
    slack = max(c[i]-c[j] for i in range(n) for j in range(n) if G[f[i]][j])
    assert 0 <= slack <= b
    return dict(names=m, hit=list(hit), writer=f, decoder=G, output=p,
                used_slack=slack, used_tv=phi((p, q)))


def capacity(q, c, b, hit):
    Q = cumulative(q)
    prices = [c[i] for i in hit]
    return tuple(Q[hit[k-1]] if (k := bisect_right(prices, x+b)) else ZERO for x in c)


def least(q, c, b, hit):
    """The single least TV profile at these thresholds, by lower convex hull."""
    q, c, b = normalize(q, c, b)
    hit = list(hit)
    n = len(q)
    if (not hit or min(hit) < 0 or hit[-1] != n-1 or hit != sorted(set(hit))
            or any(type(x) is not int for x in hit)):
        raise ValueError("invalid threshold list")
    Q, V = (ZERO, *cumulative(q)), (ZERO, *capacity(q, c, b, hit))
    stack = []
    for i in range(n+1):
        while len(stack) >= 2:
            x, y = stack[-2:]
            if (V[y]-V[x])*(Q[i]-Q[y]) < (V[i]-V[y])*(Q[y]-Q[x]):
                break
            stack.pop()
        stack.append(i)
    P, odds = [ZERO], []
    for i, j in zip(stack, stack[1:]):
        slope = (V[j]-V[i])/(Q[j]-Q[i])
        odds.append(slope)
        for k in range(i+1, j+1):
            P.append(V[i]+slope*(Q[k]-Q[i]))
    assert all(y <= v and y <= x for x, y, v in zip(Q, P, V))
    assert all(x < y for x, y in zip(odds, odds[1:]))
    p = law(y-x for x, y in zip(P, P[1:]))
    proof = ceiling_reader(q, c, b, p, hit)
    for z in [ZERO, ONE, *odds]:
        assert phi((p, q), z) == max(1-y-z*(1-x) for x, y in zip(Q, V))
    return dict(**proof, cap=V[1:], contacts=[(i, bisect_left(Q, V[i])) for i in stack],
                ratios=odds)


def integer_grid(values):
    unit = lcm(*(v.denominator for v in values))
    return [int(v*unit) for v in values], unit


def segment_price(weights):
    """Scale sum_z w[z] max(dy-z dx,0) to integer comparisons and products."""
    args = sorted(weights)
    W, Z = [ZERO], [ZERO]
    for z in args:
        W.append(W[-1]+weights[z])
        Z.append(Z[-1]+z*weights[z])
    points, unit = integer_grid(W+Z)
    count = len(W)
    def price(dy, dx):
        j = bisect_left(args, F(dy, dx))
        return dy*points[j]-dx*points[count+j]
    return price, unit


def _optimize(q, c, b, names, weights, caps, oracle):
    """Exact mixed price objective, at most names. None means infeasible.

    At each vertex (i,j) the accumulated output mass equals Q[j]. The last
    selected threshold has prefix length j, with 0 meaning none selected.
    Slopes need not be remembered. A final least() projection makes them
    increasing and enforces the upper price tests without increasing cost.
    """
    q, c, b = normalize(q, c, b)
    if type(names) is not int or names < 1:
        raise ValueError("positive number of names required")
    w, caps = as_weights(weights), as_caps(caps)
    if any(v < max(ZERO, 1-z) for z, v in caps.items()):
        return None
    n = len(q)
    names = min(n, names)
    X = (ZERO, *cumulative(q))
    Y = (ZERO, *cumulative(floor_row(q, caps=caps)))
    Q, unit = integer_grid(X)
    if oracle is None:
        price, scale = segment_price(w)
    else:
        scale = 1
        def price(dy, dx):
            return dx * oracle(F(dy, dx))
    # Prefix length of the last affordable threshold at each row.
    reach = [0]+[bisect_right(c, y+b) for y in c]
    nodes = [(0, 0)]
    for i in range(1, n+1):
        nodes.extend((i, j) for j in range(bisect_left(X, Y[i]), i+1))
    assert nodes[-1] == (n, n)

    def append(i, j, k, l):
        """Minimum extra thresholds from (i,j) to (k,l). Prefix lengths only."""
        dx, dy = Q[k]-Q[i], Q[l]-Q[j]
        added, top = [], j
        if dy:
            for s in range(i+1, k+1):
                if (Q[s]-Q[i])*dy > (Q[top]-Q[j])*dx:
                    prev, top = top, min(l, reach[s])
                    assert top > prev and (Q[s]-Q[i])*dy <= (Q[top]-Q[j])*dx
                    added.append(top)
                    if top == l:
                        break
        assert top == l
        return added

    # Each label records exact names used, integer loss and a predecessor.
    best = {node: {} for node in nodes}
    best[0, 0][0] = (0, None)
    edges = updates = 0
    for i, j in nodes:
        row = best[i, j]
        if not row or i == n:
            continue
        for k, l in nodes:
            if k <= i or l < j:
                continue
            edges += 1
            extra = len(append(i, j, k, l))
            cost = price(Q[l]-Q[j], Q[k]-Q[i])
            here = best[k, l]
            for m, (value, _) in row.items():
                size = m+extra
                if size > names or (size in here and value+cost >= here[size][0]):
                    continue
                here[size] = value+cost, (i, j, m)
                updates += 1
    if not best[n, n]:
        return None
    at = best[n, n]
    v, m = min((r[0], m) for m, r in at.items())
    grid = [(n, n)]
    widths = [m]
    while grid[-1] != (0, 0):
        x, y, h = best[grid[-1]][widths[-1]][1]
        grid.append((x, y))
        widths.append(h)
    grid.reverse()
    widths.reverse()
    hit, segments = [], []
    for (i, j), (k, l) in zip(grid, grid[1:]):
        add = append(i, j, k, l)
        hit.extend(h-1 for h in add)
        segments.append(dict(end=(k, l), add=[h-1 for h in add],
                             cost=F(price(Q[l]-Q[j], Q[k]-Q[i]), scale*unit)))
    witness = least(q, c, b, hit)
    A = (witness["output"], q)
    assert all(phi(A, z) <= u for z, u in caps.items())
    if oracle is None:
        actual = sum((a*phi(A, z) for z, a in w.items()), ZERO)
    else:
        actual = sum(y*oracle(x/y) for x, y in zip(*A))
    assert actual == F(v, scale*unit) == sum(r["cost"] for r in segments)
    assert witness["names"] == m <= names
    frontier = [min((F(p[0], scale*unit) for j, p in at.items() if j <= k), default=None)
                for k in range(1, names+1)]
    return dict(value=actual, names=m, witness=witness, segments=segments,
                frontier=frontier, vertices=len(nodes), edges=edges,
                states=sum(map(len, best.values())), updates=updates)


def optimize_path(q, c, b, names, weights, *, caps=None):
    """Minimize a nonnegative finite price sum, with optional profile caps."""
    return _optimize(q, c, b, names, weights, caps, None)


def optimize_plan(q, c, b, names, boxes, root, menu, toll, *, caps=None):
    """Minimize step((p,q),V_plan)(1,1), where menu is as in profiles.gate.
    The valid suffix class at the boundary is the same at each record.
    Branches in this plan may be chosen based on the public record.
    """
    states = 0

    @cache
    def score(ratio):
        nonlocal states
        ans = gate(boxes, root, menu, toll, u=ratio)
        states += ans["states"]
        return ans["value"]

    ans = _optimize(q, c, b, names, {}, caps, score)
    if ans is not None:
        ans.update(oracle_queries=score.cache_info().currsize,
                   suffix_states=states)
    return ans
