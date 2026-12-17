"""Independent recursive checkpoint family, exact fixed-price DP and path replay."""
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt, sqrt


def require(truth, message):
    if not truth:
        raise ArithmeticError(message)


@lru_cache(None)
def direct(n):
    """Tree for the direct 2n-1-toggle path."""
    return None if n == 1 else (1, None, direct(n - 1), None)


def one_cut(n, k):
    return (k, direct(k), direct(n - k), direct(k))


def toggles(tree, start=0, reverse=False):
    if tree is None:
        yield start + 1
        return
    k, left, right, restore = tree
    if reverse:
        yield from toggles(restore, start)
        yield from toggles(right, start + k, True)
        yield from toggles(left, start, True)
    else:
        yield from toggles(left, start)
        yield from toggles(right, start + k)
        yield from toggles(restore, start, True)


def histogram(tree):
    if tree is None:
        return (1,)
    _, left, right, restore = tree
    a, b, c = map(histogram, (left, right, restore))
    result = [0] * max(len(a), 1 + max(len(b), len(c)))
    for offset, h in ((0, a), (1, b), (1, c)):
        for j, weight in enumerate(h):
            result[j + offset] += weight
    return tuple(result)


def replay(n, tree):
    mask = 0
    observed = [0] * n
    largest = 0
    for j in toggles(tree):
        require(1 <= j <= n and (j == 1 or mask & (1 << (j - 2))), "illegal step")
        before = mask.bit_count()
        mask ^= 1 << (j - 1)
        after = mask.bit_count()
        largest = max(largest, after)
        observed[min(before, after)] += 1
    require(mask == 1 << (n - 1), "unclean end")
    require(tuple(observed[:largest]) == histogram(tree), "recurrence mismatch")
    return tuple(observed[:largest])


def decompose(z):
    """Return c,s with z = c^2*s, s squarefree."""
    c = 1
    d = 2
    while d*d <= z:
        while z % (d*d) == 0:
            c *= d
            z //= d*d
        d += 1
    return c, z


@lru_cache(None)
def root_floor(r, bits):
    return isqrt(r << (2*bits))


def compare(a, b, roots):
    """Compare coefficient vectors for sums of distinct squarefree radicals."""
    diff = tuple(x-y for x, y in zip(a, b))
    if not any(diff):
        return 0
    bits = 16
    while True:
        lo = hi = 0
        for c, s in zip(diff, roots):
            if c == 0:
                continue
            l = root_floor(s, bits)
            u = l if l*l == s << (2*bits) else l + 1
            lo += c*(l if c > 0 else u)
            hi += c*(u if c > 0 else l)
        if lo > 0:
            return 1
        if hi < 0:
            return -1
        bits *= 2


@dataclass(frozen=True)
class Plan:
    tree: object
    radical: tuple


def optimum(n, cap, price=Q(0)):
    """Optimal finite recursive tree for a fixed rational price, including cap."""
    price = Q(price)
    require(n >= 1 and cap >= 0 and price >= 0, "invalid instance")
    p, q = price.numerator, price.denominator
    parts = [decompose(((4*j+2)*q+4*p)*q) for j in range(n)]
    roots = sorted({s for c, s in parts})
    leaves = [tuple(c if i == s else 0 for i in roots) for c, s in parts]

    @lru_cache(None)
    def visit(size, offset):
        if offset >= cap:
            return None
        if size == 1:
            return Plan(None, leaves[offset])
        best = None
        for k in range(1, size):
            a = visit(k, offset)
            b = visit(size-k, offset+1)
            c = visit(k, offset+1)
            if a is None or b is None or c is None:
                continue
            cost = tuple(x+y+z for x, y, z in zip(a.radical, b.radical, c.radical))
            if best is None or compare(cost, best.radical, roots) < 0:
                best = Plan((k, a.tree, b.tree, c.tree), cost)
        return best

    return visit(n, 0)


def all_trees(n):
    if n == 1:
        yield None
        return
    for k in range(1, n):
        for left in all_trees(k):
            for right in all_trees(n-k):
                for restore in all_trees(k):
                    yield (k, left, right, restore)


def fixed_bounds(hist, deadline):
    """Rational feasible primal upper and AM-GM lower irrespective of price guess."""
    scale = 10**15
    levels = [Q(2*j+1, 2) for j in range(len(hist))]
    deadline = Q(deadline)

    def time(x):
        return sum(c / sqrt(float(m)+x) for c, m in zip(hist, levels))
    def floor_root(x):
        return Q(isqrt(x.numerator*scale**2 // x.denominator), scale)
    low, high = 0.0, 1.0
    while time(high) > float(deadline):
        high *= 2
    for _ in range(65):
        mid = (low+high)/2
        if time(mid) > float(deadline):
            low = mid
        else:
            high = mid
    price = Q(round(low*scale), scale)
    lower = 2*sum(c*floor_root(m+price) for m,c in zip(levels,hist))-price*deadline
    times = [floor_root(1/(m+price)) for m in levels]
    factor = min(Q(1), deadline / sum(c*t for c,t in zip(hist,times)))
    times = [t*factor for t in times]
    require(min(times)>0 and sum(c*t for c,t in zip(hist,times)) <= deadline, "feasibility")
    upper = sum(c*(1/t + m*t) for m, c, t in zip(levels, hist, times))
    require(lower <= upper, "interval")
    return lower, upper


def verify():
    for n in range(3, 44):
        previous = None
        best_cut = max(1, (n+1)//5)
        parts = [decompose(4*j+2) for j in range(n)]
        roots = sorted({s for c,s in parts})
        def vector(h):
            return tuple(sum(c*count for (c,r),count in zip(parts,h) if r==s)
                         for s in roots)
        reference = vector(replay(n, one_cut(n, best_cut)))
        for k in range(1, n):
            h = replay(n, one_cut(n, k))
            require(sum(h) == 2*n+2*k-3 and len(h) == 1+max(k, n-k), "single-cut metrics")
            require(compare(vector(h), reference, roots) == (0 if k == best_cut else 1),
                    "closed-form optimal cut")
            if previous is not None:
                expected = list(previous) + [0]*(n-len(previous))
                # Previous cut was j=k-1. Two extra edges per positive term.
                expected[k-1] += 2
                expected[k] += 2
                expected[n-k+1] -= 2
                require(expected == list(h)+[0]*(n-len(h)), "single-cut histogram difference")
            previous = h
    for price in (Q(0), Q(1,2)):
        for n in range(1, 6):
            # Every tiny tree is constructed and replayed independently of the DP.
            hs = [replay(n, t) for t in all_trees(n)]
            for cap in range(n+1):
                allowed = [h for h in hs if len(h) <= cap]
                plan = optimum(n, cap, price)
                require(bool(allowed) == (plan is not None), "cap feasibility")
                if plan is None:
                    continue
                winner = replay(n, plan.tree)
                require(len(winner) <= cap, "cap")
                parts = [decompose(((4*j+2)*price.denominator+4*price.numerator)*price.denominator)
                         for j in range(n)]
                roots = sorted({s for c, s in parts})
                def vec(h):
                    return tuple(sum(count*c for (c,r),count in zip(parts,h) if r==s)
                                 for s in roots)
                require(all(compare(vec(winner), vec(h), roots) <= 0 for h in allowed),
                        "tiny exhaustive tree optimum")
    for n in (9, 13, 14, 21, 32):
        winner = optimum(n, n)
        h = replay(n, winner.tree)
        energy = sum(c*sqrt(4*j+2) for j,c in enumerate(h))
        print(f"N={n} recursive-tree minimum (free clock), steps={sum(h)}, "
              f"peak={len(h)}, E~{energy:.9f}, hist={h}")

    h_b, h_c = [replay(14, one_cut(14,k)) for k in (2,3)]
    for d, expected in (("12","B"), ("14.97447437","B"), ("14.97447439","C"), ("17","C")):
        b, c = [fixed_bounds(h, Q(d)) for h in (h_b, h_c)]
        require(b[1]<c[0] if expected=="B" else c[1]<b[0], "deadline comparison")
        print(f"N=14, D={d}: {expected} strictly wins between B and C (rational enclosures).")


if __name__ == "__main__":
    verify()
