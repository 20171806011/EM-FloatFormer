"""Independent finite oracles. No imports from the proposed machines or price formulas."""
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import prod
import json

if not __debug__:
    raise RuntimeError("Run verification with assertions enabled.")

CAP = Q(1, 16)
MAX_T = 8


@cache
def words(n):
    return tuple(product((0, 1), repeat=n))


@cache
def coin(x):
    weights = [prod(3 if b == h else 1 for b in x) for h in (0, 1)]
    return Q(sum(weights), 2 * 4 ** len(x))


@cache
def chain(x):
    if not x:
        return Q(1)
    return Q(prod(3 if b == c else 1 for b, c in zip(x, x[1:])), 2 * 4 ** (len(x) - 1))


@cache
def next_head(P, x):
    return P(x + (1,)) / P(x)


@cache
def row(t):
    values = [set() for _ in range(t + 1)]
    for x in words(t):
        values[sum(x)].add(next_head(coin, x))
    assert all(len(s) == 1 for s in values)
    unique = [s.pop() for s in values]
    assert all(a < b for a, b in zip(unique, unique[1:]))
    return tuple(unique)


def reread(t):
    # Consecutive blocks are optimal for scalar targets, but no dynamic closure is imposed.
    r = row(t)
    best = [0]
    for j in range(len(r)):
        best.append(1 + min(best[i] for i in range(j + 1) if r[j] - r[i] <= 2 * CAP))
    return best[-1]


def reduced_covers(t):
    # Inclusion-maximal cells in increasing order. Every count must be covered.
    def expand(c):
        l, h = c[-1]
        if h == t:
            yield c
        else:
            for a in range(l + 1, h + 2):
                for b in range(h + 1, t + 1):
                    yield from expand(c + ((a, b),))
    for j in range(t + 1):
        yield from expand(((0, j),))


def code(t, a, b):
    return 1 << ((t + 1) * a + b)


@cache
def subs(t, a, b):
    return sum(code(t, u, v) for u in range(max(0, a), min(t, b) + 1)
               for v in range(u, min(t, b) + 1))


@cache
def layers(t):
    # The next layer supplies exactly the intervals whose two one-bit images
    # each fit a single cell. The two destination cells may differ.
    r = row(t)
    out = []
    for cells in reduced_covers(t):
        price = max(r[j] - r[i] for i, j in cells) / 2
        need = sum(code(t, i, j) for i, j in cells)
        tails = heads = 0
        if t:
            for i, j in cells:
                tails |= subs(t - 1, i, j)
                heads |= subs(t - 1, i - 1, j - 1)
        out.append((len(cells), price, need, tails & heads))
    return tuple(out)


def interval_price(T, w):
    # Minimum over all clocked deterministic machines, by interval closure.
    # Required and supplied intervals use the same mask at adjacent cuts.
    continuations = None
    for t in reversed(range(T + 1)):
        cheaper = {}
        for size, price, need, supply in layers(t):
            if size > w:
                continue
            if continuations is not None:
                future = next(q for q, mask in continuations if need & mask == need)
                price = max(price, future)
            if supply not in cheaper or price < cheaper[supply]:
                cheaper[supply] = price
        continuations = sorted((q, s) for s, q in cheaper.items())
    return continuations[0][0]


def forced_terminal(T, w):
    # Pick any colliding counts at cut w. Close only forced terminal equalities.
    # Compute the smallest possible price over the choices. A lower bound only.
    if w > T:
        return Q(0)
    r = row(T)
    bound = Q(1)
    for i in range(w):
        for j in range(i + 1, w + 1):
            cc = list(range(T + 1))
            for d in range(T - w + 1):
                a, b = cc[i + d], cc[j + d]
                cc = [a if c == b else c for c in cc]
            worst = max(max(r[k] for k, v in enumerate(cc) if v == c) -
                        min(r[k] for k, v in enumerate(cc) if v == c) for c in set(cc)) / 2
            bound = min(bound, worst)
    return bound


def residual_profile(T):
    # No formula for the labels is used. Directly compare all common suffixes.
    cuts = []
    for t in range(T + 1):
        vectors = [tuple(q for u in range(T - t + 1) for q in row(t + u)[k:k + u + 1])
                   for k in range(t + 1)]
        friends = [tuple(j for j, b in enumerate(vectors)
                         if max(abs(x - y) for x, y in zip(a, b)) <= 2 * CAP) for a in vectors]
        assert all(friends[i] == friends[j] for i in range(len(friends)) for j in friends[i])
        cuts.append(len(set(friends)))
    return cuts


def mass_loss(P, x, a):
    return abs(P(x) * a - P(x + (1,)))


def cluster(xset):
    if not xset:
        return Q(0)
    choices = {next_head(coin, x) for x in xset}
    return min(sum(mass_loss(coin, y, q) for y in xset) for q in choices)


def binary_optima():
    # State 0 at t=0 by renaming. The two unreachable entries at t=0 are ignored.
    expand = tuple(product((0, 1), repeat=4))
    prices = []
    for first, second, third in product(words(2), expand, expand):
        fees = []
        d = {(): 0}
        for step in (first, second, third):
            d = {x + (b,): step[2 * i + b] for x, i in d.items() for b in (0, 1)}
            fees.append(sum(cluster([x for x, i in d.items() if i == s]) for s in (0, 1)))
        prices.append(tuple(fees))
    raw = min(p[2] for p in prices)
    reachable = [p for p in prices if max(p[:2]) <= CAP]
    assert reachable and min(p[2] for p in reachable) == raw > CAP
    return {"tables": len(prices), "distinct_profiles": len(set(prices)),
            "first_two_within_cap": len(reachable),
            "third_min": str(raw), "attaining_without_constraints": sum(p[2] == raw for p in prices),
            "third_min_after_first_two": str(min(p[2] for p in reachable)),
            "one_state_first": str(cluster(words(1))),
            "two_state_second": str(min(p[1] for p in prices))}


def rational_rank(A):
    # Full elimination over rationals on rectangular, normalized future matrices.
    n = len(A[0])
    rank = 0
    for j in range(n):
        k = next((k for k in range(rank, len(A)) if A[k][j]), None)
        if k is None:
            continue
        A[rank], A[k] = A[k], A[rank]
        pivot = A[rank][j]
        A[rank] = [x / pivot for x in A[rank]]
        for i in range(rank + 1, len(A)):
            y = A[i][j]
            if y:
                A[i] = [a - y * b for a, b in zip(A[i], A[rank])]
        rank += 1
    return rank


def matrices(P):
    ranks = [[rational_rank([[P(x + y) / P(x) for y in words(j)] for x in words(i)])
              for j in range(6)] for i in range(6)]
    for i in range(6):
        for j in range(6):
            assert ranks[i][j] == 1 + int(i > 0 and j > 0)
    return ranks


def main():
    data = []
    for T in range(MAX_T + 1):
        fees = [interval_price(T, w) for w in range(1, T + 2)]
        period = [forced_terminal(T, w) for w in range(1, T + 2)]
        profile = residual_profile(T)
        least = next(i for i, d in enumerate(fees, 1) if d <= CAP)
        assert least == max(profile) and fees[-1] == period[-1] == 0
        assert all(a >= b for a, b in zip(fees, fees[1:]))
        data.append({"T": T, "pathwise": least, "slots": profile, "snapshot": reread(T),
                     "all_width_prices": list(map(str, fees)), "covers_at_T": len(layers(T)),
                     "forced_symmetric_terminal": list(map(str, period))})
    print(json.dumps({"finite": data, "binary": binary_optima(),
                      "conditional_ranks": {"coin": matrices(coin), "markov": matrices(chain)}},
                     sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
