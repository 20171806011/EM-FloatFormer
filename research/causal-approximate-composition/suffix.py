"""Finite suffix envelopes and uniform ordered width bounds, exact rationals.

Paired rows are supported (no P-only cell). The envelope concerns normalized
risks, not the charged branch taken by an implementation. A menu is a finite
acyclic authorized plan as in profiles.gate. Its ticket/cap state is external.
"""
from collections import defaultdict
from fractions import Fraction as F
from functools import cache

from profiles import ZERO, ONE, exact, pair, phi, two


def prices(box):
    """Aggregate by right/left ratio. A right-only cell has zero call price."""
    weights = defaultdict(F)
    for p, q in zip(*pair(*box)):
        if p:
            weights[q/p] += p
    assert sum(weights.values()) == 1 and min(weights) > 0
    return dict(sorted(weights.items()))


def lines(box):
    """Active affine forms a*u - b*v of a finite paired experiment."""
    a = b = ZERO
    yield a, b
    for z, w in prices(box).items():
        a, b = a+w, b+z*w
        yield a, b


def times(B, C):
    entries = [(x*u, y*v) for x, y in zip(*B) if y for u, v in zip(*C) if v]
    return pair(*zip(*entries))


def envelope(options):
    """Upper envelope of finitely many convex functions. Drop unused lines."""
    best = {}
    for B in options:
        for a, b in lines(B):
            best[a] = min(b, best.get(a, b))
    if not best:
        raise ValueError("empty envelope")
    stack = []
    for x, y in sorted(best.items()):
        while len(stack) >= 2:
            (a, b), (u, v) = stack[-2:]
            if (v-b)*(x-u) < (y-v)*(u-a):
                break
            stack.pop()
        stack.append((x, y))
    assert stack[0] == (0, 0) and stack[-1][0] == 1
    cells = [(x-a, y-b) for (a, b), (x, y) in zip(stack, stack[1:])]
    if stack[-1][1] < 1:
        cells.append((ZERO, 1-stack[-1][1]))
    return pair(*zip(*cells))


def compress(boxes, root, menu):
    """Use the identity experiment at stops and locally eliminate forks."""
    boxes = {name: pair(*box) for name, box in boxes.items()}
    visiting = set()
    counts = []

    @cache
    def collapse(node):
        if node in visiting:
            raise ValueError("cycle in suffix")
        visiting.add(node)
        options = tuple(menu(node))
        if options:
            B = envelope(times(boxes[name], collapse(child)) for name, child in options)
        else:
            B = pair([1], [1])
        counts.append(len(B[0]))
        visiting.remove(node)
        return B

    effective = collapse(root)
    return dict(box=effective, prices=prices(effective), nodes=len(counts),
                cells=sum(counts), max_cells=max(counts))


def parameters(B):
    B = pair(*B)
    left = [(y/x, x) for x, y in zip(*B) if x > y]
    right = [(x/y, y) for x, y in zip(*B) if x < y]
    ties = sum((x for x, y in zip(*B) if x == y), ZERO)
    l = max((z for z, _ in left), default=ZERO)
    r = max((z for z, _ in right), default=ZERO)
    pick = lambda rows, z: sum((w for y, w in rows if y == z), ZERO) if rows else ONE
    w = min(pick(left, l), pick(right, r))
    assert w > 0 and 0 <= r < 1 and 0 <= l < 1 and (l > 0 or ties == 1)
    return ties, l, r, w


def premium(A, B):
    A, B = pair(*A), pair(*B)
    tv = phi(A)
    kappa, l, r, w = parameters(B)
    L = sum(max(ZERO, l*q-p) for p, q in zip(*A))
    R = sum(max(ZERO, r*p-q) for p, q in zip(*A))
    fee = two(A, B)-phi(B)
    assert ZERO <= kappa*tv+w*(L+R) <= fee <= min(tv, kappa*tv+L+R)
    assert (fee == 0) == (kappa*tv+L+R == 0)
    return dict(tv=tv, extra=fee, ties=kappa*tv, L=L, R=R)


def caps(l, r, t, d):
    l, r, t, d = map(exact, (l, r, t, d))
    if min(l, r, t, d) < 0 or max(l, r) >= 1:
        raise ValueError("expected nonnegative budgets and ratios less than one")
    rows = {ONE: t, l: ONE-l+d}
    if r:
        rows[1/r] = d/r
    return rows


def walk(n, l, r, t, d):
    """Minimum sorted hits in ranks 1..n at TV <= t and both deficits <= d."""
    l, r, t, d = map(exact, (l, r, t, d))
    if type(n) is not int or n < 1:
        raise ValueError("need positive integer n")
    caps(l, r, t, d)
    a = 0
    while a < n:
        last = min(n-1, a+n*t, n-r*(n-a)+n*d)
        if l:
            last = min(last, (a+n*d)/l)
        nxt = 1+last//1
        assert a < nxt <= n
        yield nxt
        a = nxt


def tv_width(n, t):
    t = exact(t)
    if type(n) is not int or n < 1 or t < 0:
        raise ValueError("expected positive n and nonnegative allowance")
    gap = 1+(n*t)//1
    return (n+gap-1)//gap


def geometric(n, l, r, d):
    """Bounds on the number of hits when the TV test is absent."""
    l, r, d = map(exact, (l, r, d))
    if type(n) is not int or n < 1:
        raise ValueError("need positive integer n")
    caps(l, r, 1, d)
    D = n*d+1
    small, big = [], []
    for a, c in [(l, 2), (r, 1)]:
        y, i = F(n), 0
        while y*(1-a) > 2*D:
            y *= a
            i += 1
        small.append(i-1)
        y, j = F(c*n), 0
        while y > D:
            y *= a
            j += 1
        big.append(j)
    low = 1 if min(small) < 0 else sum(small)+1
    high = min(n, sum(big)+2)
    return low, high


def deficit_width(n, l, r, d):
    low, high = geometric(n, l, r, d)
    size = sum(1 for _ in walk(n, l, r, ONE, d))
    assert low <= size <= high
    return size


def bracket(n, B, e):
    """Uniform ranks, no slack, upper and lower name counts at extra fee e.

    No optimization of a budget split. Choose d=e^2 when e<1/2 for the
    asymptotic upper coefficient. Avoid a loop of length n in the tied case.
    """
    kappa, l, r, w = parameters(B)
    e = exact(e)
    u = tv_width(n, e)
    if e >= 1 or kappa == 1 or (kappa and not e):
        return u, u
    low = deficit_width(n, l, r, e/w)
    if not kappa:
        out = low, min(u, deficit_width(n, l, r, e/2))
    else:
        d = min(e*e, e/2)
        left = tv_width(n, e/kappa)
        right = tv_width(n, (e-2*d)/kappa)+deficit_width(n, l, r, d)-1
        out = max(left, low), min(u, right)
    assert 1 <= out[0] <= out[1] <= n
    return out


def shrink(a, X, Y):
    """First k with a**k * X <= Y. Exponential bracketing and bisection."""
    a, X, Y = map(exact, (a, X, Y))
    if not 0 <= a < 1 or min(X, Y) <= 0:
        raise ValueError("need a contraction and positive sizes")
    if X <= Y:
        return 0
    lo, hi = 0, 1
    while a**hi * X > Y:
        lo, hi = hi, 2*hi
    while lo+1 < hi:
        m = (lo+hi)//2
        if a**m * X > Y:
            lo = m
        else:
            hi = m
    return hi


def blocks(n, l, r, g, D):
    """Run-length representation of the selected ranks (one based).

    A triple (a, stride, count) means a+j*stride for j in 1..count.
    The TV allowance is (g-1)/n, each side gets D/n. Repeated full steps
    are batched because the left inequality only relaxes along this run
    and the right inequality has an explicit last permitted start.
    """
    l, r, D = map(exact, (l, r, D))
    if type(n) is not int or type(g) is not int or not 1 <= g <= n:
        raise ValueError("expected n >= g >= 1")
    caps(l, r, 0, D)
    top = min(n-g, n-(g-1-D)/(1-r))
    a = 0
    while a < n:
        if a <= top and l*(a+g-1) <= a+D:
            k = 1+(top-a)//g
            yield a, g, k
            a += k*g
        else:
            j = min(n, 1+(n-r*(n-a)+D)//1)
            if l:
                j = min(j, 1+((a+D)/l)//1)
            assert a < j < a+g
            yield a, j-a, 1
            a = j


def predict(n, B, e):
    """Explicit compiler with a suffix-only additive memory bound."""
    e = exact(e)
    if type(n) is not int or n < 1 or e < 0:
        raise ValueError("need n >= 1 and e >= 0")
    kappa, l, r, w = parameters(B)
    G = min(n, 1+(n*e)//kappa) if kappa else n
    R = n*e-kappa*(G-1)
    Y = 1+R+kappa*G*G/n
    levels = [shrink(u, G, Y) for u in (l, r)]
    offsets = [shrink(u, 12, w*(1-u)**2) for u in (l, r)]
    C = sum(offsets)
    estimate = F(n, G)+sum(levels)
    g = G-(G*G)//(2*n)
    t = F(g-1, n)
    d = (e-kappa*t)/2
    assert kappa*t+2*d == e and Y <= 6*(1+n*d)
    schedule = list(blocks(n, l, r, g, n*d))
    k = sum(x[2] for x in schedule)
    assert k <= estimate+C+3 and schedule[-1][0]+schedule[-1][1]*schedule[-1][2] == n
    lower = max(1, -((C+5-estimate)//1), (tv_width(n, e/kappa) if kappa else 1))
    assert lower <= k <= n
    return dict(parameters=(kappa, l, r, w), allowance=G, residue=R, cushion=Y,
                depths=levels, prediction=estimate, offsets=offsets, lower=lower,
                guaranteed_excess=2*C+8, gap=g, t=t, d=d, names=k, runs=schedule)


def install(n, B, e):
    """Expand to an actual writer/reader. Output can use quadratic space."""
    from ordered import encode
    e = exact(e)
    z = predict(n, B, e)
    _, l, r, _ = z["parameters"]
    hit = [a+j*g-1 for a, g, k in z["runs"] for j in range(1, k+1)]
    q = (F(1, n),)*n
    code = encode(q, list(range(n)), 0, caps=caps(l, r, z["t"], z["d"]))
    assert code["hit"] == hit and code["names"] == z["names"]
    bill = premium((code["output"], q), B)
    assert bill["extra"] <= e
    return dict(proof=z, fee=bill, code=code)
