from functools import lru_cache
from fractions import Fraction as F


def maximal(values):
    """Four-dimensional Pareto frontier. Two-dimensional prefix maxima after sorting."""
    seq = sorted(set(values), reverse=True)
    j = {x: i+1 for i, x in enumerate(sorted({v[1] for v in seq}, reverse=True))}
    k = {x: i+1 for i, x in enumerate(sorted({v[2] for v in seq}, reverse=True))}
    # All entries have size at most T * K * 2**(T-1) in this finite scan.
    tree = [[-10**30]*(len(k)+1) for _ in range(len(j)+1)]
    result = []
    for row in seq:
        _, b, c, d = row
        i = j[b]
        dominated = False
        while i and not dominated:
            m = k[c]
            while m:
                if tree[i][m] >= d:
                    dominated = True
                    break
                m -= m & -m
            i -= i & -i
        if dominated:
            continue
        result.append(row)
        i = j[b]
        while i <= len(j):
            m = k[c]
            while m <= len(k):
                tree[i][m] = max(tree[i][m], d)
                m += m & -m
            i += i & -i
    return tuple(result)


def plus(x, y):
    return maximal((a+e, b+f, c+g, d+h) for a,b,c,d in x for e,f,g,h in y)


@lru_cache(None)
def branch(t, n):
    """One announced q=0. Immediate action splits n equiprobable seed atoms."""
    result = []
    for m in range(n+1):
        shift = (2*m-n)*(1 << (t-1))
        a = plus(front(t-1, m), front(t-1, n-m))
        a = plus(a, a)  # two signs: separate allowed continuations
        result.extend((u-shift, v-shift, w+shift, z+shift) for u,v,w,z in a)
    return maximal(result)


@lru_cache(None)
def front(t, n):
    if t == 0 or n == 0:
        return ((0, 0, 0, 0),)
    x = branch(t, n)
    # q=1 permutes the middle two worlds only. Preserve the same four
    # worlds throughout the tree; the selector may change q, never h.
    return maximal((min(a,e), min(b,g), min(c,f), min(d,h))
                   for a,b,c,d in x for e,f,g,h in x)


def solve(t, n):
    # Each initial q gets its own table. Their separate scalar optima agree
    # by coordinate symmetry, so optimize one rather than form their product.
    if t <= 2:
        value = max(map(min, branch(t, n)))
    else:
        value = -10**30
        for m in range(n+1):
            shift = (2*m-n)*(1 << (t-1))
            row = plus(front(t-1, m), front(t-1, n-m))
            # Only the worst static world matters at the root. Same-sign
            # child trees need not agree; all ordered pairs are considered.
            value = max(value, max(min(a+e-shift, b+f-shift, c+g+shift, d+h+shift)
                                   for a,b,c,d in row for e,f,g,h in row))
    return F(-value, n*(1 << t))


