"""Minimum name count with scalar ordered bills, and primal/dual witnesses.

Inputs are in nondecreasing bill order with positive masses. The writer may
read the bill record. There is one source law, no hidden mark, and no extra
decoder charge. The target is a complete box or a one-call TV allowance.
"""
from bisect import bisect_left, bisect_right
from itertools import accumulate, product
from profiles import F, ONE, ZERO, exact, knots, law, pair, phi, weaker


def cumulative(p):
    return tuple(accumulate(p))


def split(p, q):
    """List positive cells of the ascending quantile transport in linear time."""
    x, y = cumulative(p), cumulative(q)
    i = j = 0
    while i < len(x) and j < len(y):
        left = max(x[i-1] if i else ZERO, y[j-1] if j else ZERO)
        right = min(x[i], y[j])
        if left < right:
            yield i, j, right-left
        a, b = x[i], y[j]
        i += a <= b
        j += b <= a


def floor_row(q, *, box=None, tv=None, caps=None):
    if sum(t is not None for t in (box, tv, caps)) != 1:
        raise ValueError("set exactly one of box, tv or caps")
    q = law(q)
    Q = cumulative(q)
    if caps is not None:
        z = [(exact(x), exact(y)) for x, y in caps.items()]
        if any(x < 0 or y < max(0, 1-x) for x, y in z):
            raise ValueError("inconsistent profile caps")
        P = [max([ZERO]+[1-x*(1-t)-y for x, y in z]) for t in Q[:-1]]+[ONE]
        p = law(x-y for x, y in zip(P, [ZERO]+P[:-1]))
        assert all(phi((p, q), x) <= y for x, y in z)
        return p
    if tv is not None:
        d = exact(tv)
        if not ZERO <= d <= ONE:
            raise ValueError("TV must be in [0,1]")
        P = [max(ZERO, t-d) for t in Q[:-1]] + [ONE]
        return law(x-y for x, y in zip(P, [ZERO]+P[:-1]))
    box = pair(*box)
    points = [(z, phi(box, z)) for z in knots(box)]
    P = [max(1-z*(1-t)-h for z, h in points) for t in Q]
    p = law(x-y for x, y in zip(P, [ZERO]+P[:-1]))
    # Independent construction by disintegrating a quantile coupling.
    groups = sorted((x/y, y) for x, y in zip(*box) if y)
    sample = [ZERO]*len(q)
    for i, j, mass in split(tuple(y for _, y in groups), q):
        sample[j] += mass*groups[i][0]
    assert tuple(sample) == p and weaker((p, q), box)
    return p


def bands(q, c, b, p):
    Q = cumulative(q)
    out = []
    for i, v in enumerate(cumulative(p)):
        if v > 0:
            a = bisect_left(Q, v)
            z = bisect_right(c, c[i]+b)-1
            assert 0 <= a <= z < len(q)
            out.append((i, a, z))
    return out


def greedy(rows):
    hit, pack = [], []
    for i, a, z in rows:
        if not hit or a > hit[-1]:
            hit.append(z)
            pack.append((i, a, z))
    assert all(any(a <= x <= z for x in hit) for _, a, z in rows)
    assert all(t[2] < u[1] for t, u in zip(pack, pack[1:]))
    return hit, pack


def normalize(q, c, b):
    q, c, b = law(q), tuple(map(exact, c)), exact(b)
    if len(c) != len(q) or tuple(sorted(c)) != c or b < 0 or min(c) < 0 or min(q) <= 0:
        raise ValueError("sort the nonnegative bills, remove null atoms and use b >= 0")
    return q, c, b


def encode(q, c, b, *, box=None, tv=None, caps=None):
    q, c, b = normalize(q, c, b)
    p = floor_row(q, box=box, tv=tv, caps=caps)
    rows = bands(q, c, b, p)
    hit, pack = greedy(rows)
    n, m = len(q), len(hit)
    f = tuple(bisect_left(hit, i) for i in range(n))
    mass, G = [ZERO]*m, [[ZERO]*n for _ in hit]
    for i, j, w in split(q, p):
        t = f[i]
        assert i <= hit[t] and c[hit[t]] <= c[j]+b
        mass[t] += w
        G[t][j] += w
    G = [law(x/mass[t] for x in row) for t, row in enumerate(G)]
    actual = law(sum(q[i]*G[f[i]][j] for i in range(n)) for j in range(n))
    assert actual == p
    slack = max(c[i]-c[j] for i in range(n) for j in range(n) if G[f[i]][j])
    assert 0 <= slack <= b
    if caps is not None:
        assert all(phi((p, q), z) <= exact(y) for z, y in caps.items())
    elif tv is not None:
        assert phi((p, q)) <= exact(tv)
    else:
        assert weaker((p, q), box)
    return dict(names=m, hit=hit, packing=pack, bands=rows, writer=f, decoder=G,
                output=p, used_slack=slack, used_tv=phi((p, q)))


def first_accepted(values, passes):
    lo, hi = -1, len(values)-1
    assert passes(values[hi])
    while lo+1 < hi:
        i = (lo+hi)//2
        if passes(values[i]):
            hi = i
        else:
            lo = i
    assert hi == 0 or not passes(values[hi-1])
    return values[hi]


def min_tv(q, c, b, names):
    """Optimize single-call total variation at a fixed width."""
    q, c, b = normalize(q, c, b)
    if type(names) is not int or names < 1:
        raise ValueError("at least one name is required")
    Q = [ZERO, *cumulative(q)]
    events = sorted({Q[i]-Q[j] for i in range(len(q)) for j in range(i+1)})

    def ok(t):
        return len(greedy(bands(q, c, b, floor_row(q, tv=t)))[0]) <= names
    return first_accepted(events, ok)


def min_slack(q, c, names, **target):
    """Optimize slack for a specified complete profile or TV target."""
    q, c, _ = normalize(q, c, 0)
    if type(names) is not int or names < 1:
        raise ValueError("at least one name is required")
    p = floor_row(q, **target)
    events = sorted({x-y for x in c for y in c if y <= x})
    return first_accepted(events, lambda b: len(greedy(bands(q, c, b, p))[0]) <= names)


def ticks(q, z):
    """Attainable thresholds need only be tested on this finite grid."""
    Q = cumulative(q)
    return sorted({max(ZERO, 1-z, 1-z*(1-t)-h) for t in Q for h in (ZERO, *Q)})


def optimize(q, c, b, names, weights, *, caps=None):
    """Minimize sum_z weights[z] * phi(z) subject to price caps.

    Returns None on infeasibility. Time is polynomial only for a fixed
    number of price ordinates, not in their number. Use rational inputs.
    """
    q, c, b = normalize(q, c, b)
    if type(names) is not int or names < 1:
        raise ValueError("at least one name is required")
    W = {exact(z): exact(w) for z, w in weights.items()}
    caps = {exact(z): exact(u) for z, u in (caps or {}).items()}
    if min([*W, *W.values(), *caps, ZERO]) < 0:
        raise ValueError("negative price or weight")
    if any(u < max(0, 1-z) for z, u in caps.items()):
        return None
    Z = sorted(z for z in W if W[z])
    grid = {z: [u for u in ticks(q, z) if u <= caps.get(z, ONE)] for z in Z}
    if not Z:
        if len(greedy(bands(q, c, b, floor_row(q, caps=caps)))[0]) > names:
            return None
        return dict(value=ZERO, limits=caps, witness=encode(q, c, b, caps=caps), probes=1)
    last = max(Z, key=lambda z: len(grid[z]))
    rest = [z for z in Z if z != last]
    best = None
    calls = 0

    def ok(limits):
        nonlocal calls
        calls += 1
        p = floor_row(q, caps=limits)
        return len(greedy(bands(q, c, b, p))[0]) <= names

    for y in product(*(grid[z] for z in rest)):
        fixed = {**caps, **dict(zip(rest, y))}
        low = sum((W[z]*fixed[z] for z in rest), ZERO)
        if best is not None and low+W[last]*grid[last][0] >= best[0]:
            continue
        if not ok({**fixed, last: grid[last][-1]}):
            continue
        val = first_accepted(grid[last], lambda t: ok({**fixed, last: t}))
        price = low+W[last]*val
        if best is None or price < best[0]:
            best = price, {**fixed, last: val}
    if best is None:
        return None
    price, limits = best
    witness = encode(q, c, b, caps=limits)
    actual = sum(W[z]*phi((witness["output"], q), z) for z in Z)
    assert actual == price and witness["names"] <= names
    return dict(value=price, limits=limits, probes=calls, witness=witness)


def suffix_prices(box):
    """For a finite prescribed suffix, derive the positive profile weights."""
    w = {}
    for p, q in zip(*pair(*box)):
        if p:
            w[q/p] = w.get(q/p, ZERO)+p
    return w
