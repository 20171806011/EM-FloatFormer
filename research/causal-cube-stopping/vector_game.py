"""Exhaustive one-audit minimax over fixed positive integer atom weights.

No scalar charge or orientation ansatz is used in the search. Coordinates are
four fixed worlds (--,-+,+-,++). Costs are signed *miss minus hit*, multiplied
by numerator mass and 2**(t-1). The observer must take a measurement by t.
"""
from functools import cache
from fractions import Fraction as F
from itertools import product


def pareto(costs):
    # Sorted first coordinate can never improve, including on ties.
    kept = []
    for a, b, c, d in sorted(set(costs)):
        if not any(y <= b and z <= c and w <= d for _, y, z, w in kept):
            kept.append((a, b, c, d))
    return tuple(kept)


def cross(x, y):
    return pareto((a+e, b+f, c+g, d+h) for a,b,c,d in x for e,f,g,h in y)


@cache
def splits(weights):
    # Distinct ordered bipartitions; both actions may be deterministic.
    return tuple(sorted({(tuple(w for w,b in zip(weights, bits) if b),
                          tuple(w for w,b in zip(weights, bits) if not b))
                         for bits in product((0,1), repeat=len(weights))}))


@cache
def costs(t, weights):
    if not weights:
        return ((0,0,0,0),)
    ans = []
    for plus, minus in splits(weights):
        x = (sum(plus)-sum(minus)) << (t-1)
        if t == 1:
            ans.append((x,x,-x,-x))
        else:
            pair = cross(costs(t-1,plus),costs(t-1,minus))
            # Independent continuations for the two public signs. The observer
            # decides to stop before the current action and sign, not after.
            ans.extend((max(x,a),max(x,b),max(-x,c),max(-x,d))
                       for a,b,c,d in cross(pair,pair))
    # q=1 is equivalent to exchanging world coordinates -+ and +-.
    row = pareto(ans)
    return pareto((max(a,e),max(b,g),max(c,f),max(d,h))
                  for a,b,c,d in row for e,f,g,h in row)


def optimum(t, weights):
    v = costs(t, tuple(sorted(weights)))
    d = sum(weights) << t
    # The old timing has no public launch randomizer. With launch, any
    # mixture costs at least the least four-world mean. Rotate the policy
    # by a uniform public orientation pair to attain this mean in all worlds.
    return F(min(map(max,v)),d), F(min(map(sum,v)),4*d), len(v)


def partitions(n, m=1):
    if n == 0:
        yield ()
    for w in range(m,n+1):
        for v in partitions(n-w,w):
            yield (w,)+v

