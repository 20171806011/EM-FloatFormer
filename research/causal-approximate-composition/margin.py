"""Exact additive comparison under all supported finite continuations.

A mode is a finite pair (repaired, reference). A fresh prefix can select
the mode based on its observed outcome. Both sides choose the same mode.
"""
from math import lcm

from profiles import F, ZERO, ONE, coin, exact, knots, pair, phi
from ordered import bands, cumulative, encode, floor_row, greedy, normalize
from integers import compile_runs, least_sum, symmetric


def margins(modes, ref):
    """Optimal margin, common left/right split and a lower-bound witness."""
    modes = [pair(*A) for A in modes]
    ref = pair(*ref)
    if not modes:
        raise ValueError("at least one input mode required")
    z = knots(ref)
    # At a fixed price the adversary can choose the most revealing mode.
    rows = []
    for x in z:
        base = phi(ref, x)
        value, i = max((phi(A, x)-base, i) for i, A in enumerate(modes))
        rows.append((x, value, i))
    best, reason, args = ZERO, "zero", ()
    for x, val, i in rows:
        if x <= 1:
            if val > best:
                best, reason, args = val, "low", (i, x)
        elif val/x > best:
            best, reason, args = val/x, "high", (i, x)
    for x, u, i in rows:
        if not 0 < x < 1:
            continue
        for y, v, j in rows:
            if y > 1:
                fee = ((y-1)*u+(1-x)*v)/(y-x)
                if fee > best:
                    best, reason, args = fee, "cross", (i, x, j, y)
    right = max([ZERO]+[(v-best)/(y-1) for y, v, j in rows if y > 1])
    left = best-right
    assert 0 <= right <= best <= 1
    assert all(v <= left+right*x for x, v, i in rows)
    return dict(fee=best, split=(left, right), reason=reason, args=args, cuts=rows)


def obstruction(modes, ref, tolerance):
    """A strictly defeating binary prefix for any inadequate tolerance."""
    modes = [pair(*A) for A in modes]
    ref = pair(*ref)
    d = exact(tolerance)
    if d < 0:
        raise ValueError("negative tolerance")
    result = margins(modes, ref)
    if d >= result["fee"]:
        return None
    args = result["args"]
    if result["reason"] == "low":
        i, x = args
        C, f = coin(1, x), (i, i)
    elif result["reason"] == "high":
        j, y = args
        extra = (phi(modes[j], y)-phi(ref, y)-d*y)/(2*(1+d))
        a = 1/(y+extra)
        C, f = coin(a, a*y), (j, j)
    else:
        i, x, j, y = args
        a = (y-1)/(y-x)
        C, f = coin(a, a*x), (i, j)
    def raw(A, u, v):
        return sum(max(ZERO, u*p-v*q) for p, q in zip(*A))
    gap = sum(raw(modes[i], u, v)-raw(ref, u, v) for i, u, v in zip(f, *C))
    assert d < gap <= result["fee"]
    return dict(prefix=C, choice=f, gap=gap)


def ticks(Q, x):
    """Only scalar profile prices are discretized. Controllers stay real-valued."""
    return {ZERO, 1-x} | {1-x*(1-t)-v for t in Q for v in (ZERO, *Q)}


def sweep(q, c, b, ref, d, *, full=True):
    """Optimal width at tolerance d, arbitrary strictly positive ordered source."""
    q, c, b = normalize(q, c, b)
    d, ref = exact(d), pair(*ref)
    if d < 0:
        raise ValueError("negative tolerance")
    Q = cumulative(q)
    base = {z: phi(ref, z) for z in knots(ref)}
    axes = {ZERO}
    for z, cost in base.items():
        if z > 1:
            axes.update(v for h in ticks(Q, z)
                        if 0 <= (v := (h-cost-d)/(z-1)) <= d)
    def caps(v):
        return {z: cost+(d-v)+z*v for z, cost in base.items()}
    def width(v):
        p = floor_row(q, caps=caps(v))
        return len(greedy(bands(q, c, b, p))[0])
    m, w = min((width(v), v) for v in axes)
    out = dict(names=m, split=(d-w, w), checked=len(axes))
    if full:
        code = encode(q, c, b, caps=caps(w))
        proof = margins([(code["output"], q)], ref)
        assert code["names"] == m and proof["fee"] <= d
        out.update(code=code, fee=proof["fee"])
    return out


def optimum(q, c, b, ref, m):
    """Optimal all-context allowance at a prescribed width by exact bisection."""
    q, c, b = normalize(q, c, b)
    if type(m) is not int or m < 1:
        raise ValueError("positive width required")
    ref = pair(*ref)
    z = knots(ref)
    # A least profile has ordinates in ticks. All gaps have denominators
    # dividing L². The high and crossing operations need one more factor.
    L = lcm(*(x.denominator for x in (*q, *z, *(phi(ref, x) for x in z))))
    D = L*L*lcm(1, *(int(y*L) for y in z if y > 1),
                *(int((y-x)*L) for x in z for y in z if x < 1 < y))
    lo, hi, calls, count = -1, D, 0, 0
    while lo+1 < hi:
        k = (lo+hi)//2
        h = sweep(q, c, b, ref, F(k, D), full=False)
        calls += 1
        count += h["checked"]
        if h["names"] <= m:
            hi = k
        else:
            lo = k
    win = sweep(q, c, b, ref, F(hi, D))
    assert win["fee"] == F(hi, D) and win["names"] <= m
    return dict(**win, denominator=D, steps=calls+1, total_axes=count+win["checked"])


def symmetric_width(n, b, d):
    """Exact all-context width, integer odds, n uniform ranks, zero slack."""
    symmetric(b, False)
    d = exact(d)
    if type(n) is not int or n < 1 or d < 0:
        raise ValueError("positive number of ranks and nonnegative margin required")
    F0, W = (n*(b+1)*d)//1, (n*b*d)//1
    S = min(F0, 2*W)
    A = min(1+W, 1+S, (b+1+S)//2)
    C = b+1+S-A
    assert 0 <= A-1 <= W and 0 <= C-b <= W
    def reach(m):
        return least_sum(m, b, n, A, C)[0]
    lo, hi = 0, n
    while lo+1 < hi:
        m = (lo+hi)//2
        if reach(m) < n:
            lo = m
        else:
            hi = m
    assert reach(lo) < n <= reach(hi)
    runs = list(compile_runs(n, b, n, A, C))
    assert sum(j for _, _, j in runs) == hi
    return dict(n=n, b=b, d=d, units=(F0, W), limits=(A, C), names=hi,
                before=reach(lo), after=reach(hi), runs=runs)
