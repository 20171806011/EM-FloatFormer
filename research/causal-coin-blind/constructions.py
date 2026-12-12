"""Forward exact execution of legal writers. Integer counts and Fractions only."""
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import comb
import json

if not __debug__:
    raise RuntimeError("Run verification with assertions enabled.")

EPS = Q(1, 16)
LO, HI = Q(1, 4), Q(3, 4)


@cache
def pi(d):
    u = Q(3) ** d
    return u / (1 + u)


@cache
def h(d):
    return LO + pi(d) / 2


def width(T):
    return 1 if T == 0 else T // 2 + 2


def display(r, d):
    if d > r:
        return Q(11, 16)
    if d < -r:
        return Q(5, 16)
    return h(d)


def shave(t, r):
    return max(0, (t - r - 1) // 2)


def pack(t, r, k):
    s = shave(t, r)
    return max(0, min(t - 2 * s, k - s))


def advance(t, r, i, length, ones):
    return pack(t + length, r - length, i + shave(t, r) + ones)


def port_checks(N):
    examples = {}
    blocks = splits = 0
    for T in range(N + 1):
        reach = {(0, 0)}
        slots = []
        for t in range(T + 1):
            r = T - t
            assert reach == {(k, pack(t, r, k)) for k in range(t + 1)}
            next_pairs = set()
            names = {i for k, i in reach}
            assert names == set(range(min(t + 1, r + 2 + (T + 1) % 2)))
            slots.append(len(names))
            for k, i in reach:
                d = 2 * k - t
                proxy = 2 * (i + shave(t, r)) - t
                assert abs(display(r, proxy) - h(d)) <= EPS
                assert abs(display(0, d) - h(d)) <= EPS
                if r:
                    for b in (0, 1):
                        next_pairs.add((k + b, advance(t, r, i, 1, b)))
                for n in range(r + 1):
                    for j in range(n + 1):
                        q = advance(t, r, i, n, j)
                        assert q == pack(t + n, r - n, k + j)
                        blocks += 1
                        if n and T <= 22:
                            # Check every two-block split and every feasible first count.
                            for u in range(n + 1):
                                for v in range(max(0, j + u - n), min(j, u) + 1):
                                    a = advance(t, r, i, u, v)
                                    assert q == advance(t + u, r - u, a, n - u, j - v)
                                    splits += 1
            reach = next_pairs
        assert max(slots) == width(T)
        if T <= 12 or T in (24, N):
            examples[T] = slots
    return dict(max_T=N, checked_block_images=blocks, checked_splits=splits, slots=examples)


def update(w, t, i, b):
    j = i + b
    if t < w:
        return min(j, w - 1)
    if i == 0:
        return 0
    if i == w - 1:
        return 1 if b else i
    if t > w and i == 1:
        return 1
    return 0 if j + w <= t + 1 else j


def read(w, t, i):
    if t < w:
        return h(2 * i - t)
    if i == 0:
        return LO
    if i == w - 1:
        a = 2 * w - 2 - t
        return (h(a) + h(a + 2)) / 2
    if t > w and i == 1:
        return HI
    return h(2 * i - t)


def price(w, t):
    if t < w:
        return Q(0)
    a = 2 * w - 2 - t
    return (h(a + 2) - h(a)) / 2


def counter_checks(N):
    cells = 0
    prices = [{} for _ in range(N + 1)]
    for w in range(1, N + 2):
        reach = {(0, 0)}
        worst = Q(0)
        for t in range(min(N, 2 * w - 2) + 1):
            assert all(0 <= i < w for k, i in reach)
            assert {k for k, i in reach} == set(range(t + 1))
            worst = max(worst, max(abs(read(w, t, i) - h(2 * k - t)) for k, i in reach))
            assert worst == price(w, t)
            prices[t][w] = worst
            cells += len(reach)
            reach = {(k + b, update(w, t, i, b)) for k, i in reach for b in (0, 1)}
    rows = []
    for t, ps in enumerate(prices):
        w = min(i for i in ps if ps[i] <= EPS)
        assert w == width(t)
        if t <= 12 or t in (24, 48, N):
            # null marks widths outside the domain of the general small-error formula.
            rows.append(dict(T=t, width=w, prices=[str(ps[i]) if i in ps else None
                                                    for i in range(1, t + 2)]))
    return dict(max_T=N, reachable_pairs=cells, rows=rows)


def pair(t, i, b):
    return b if t == 0 else (i & b if t == 1 else i | b)


def pair_read(t, i):
    return [(Q(1, 2), Q(1, 2)), (Q(3, 8), Q(5, 8)), (Q(1, 2), Q(7, 10)),
            (Q(15, 56), Q(5, 8))][t][i]


def short(t, i, b):
    if t == 0:
        return 2 * b
    if t == 1:
        return min(2, max(0, i + 2 * b - 1))
    if t in (2, 4):
        return min(2, i + b)
    if t == 3:
        return max(0, i + b - 1)
    return i


def short_read(t, i):
    if t == 0:
        return Q(1, 2)
    if t == 1:
        return (Q(3, 8), Q(1, 2), Q(5, 8))[i]
    if t in (2, 4):
        return (Q(3, 10), Q(1, 2), Q(7, 10))[i]
    if t == 3:
        return (Q(15, 56), Q(3, 8), Q(5, 8))[i]
    return (LO, LO, HI)[i]


def losses(writer, reader, start, N):
    # Exact integers count paths ending at (number of heads, writer state).
    ways = {(0, start): 1}
    costs = []
    for t in range(N + 1):
        assert sum(ways.values()) == 2 ** t
        z = Q(0)
        nxt = defaultdict(int)
        for (k, i), mult in ways.items():
            u, v = 3 ** (t - k), 3 ** k
            q = reader(t, i)
            z += mult * abs((u + v) * q - Q(u + 3 * v, 4))
            for b in (0, 1):
                nxt[k + b, writer(t, i, b)] += mult
        costs.append(z / (2 * 4 ** t))
        ways = nxt
    return costs


def separating_words(t, start, writer, reader):
    witness = {}
    for x in product((0, 1), repeat=t):
        i = start
        for j, b in enumerate(x):
            i = writer(j, i, b)
        q = reader(t, i)
        s = "".join(map(str, x))
        k = sum(x)
        if k in witness and witness[k][1] != str(q):
            return [witness[k], [s, str(q)], str(h(2 * k - t))]
        witness[k] = [s, str(q)]
    raise AssertionError("no equal-posterior split found")


def mean_checks(N):
    two = losses(pair, pair_read, 0, 3)
    three = losses(short, short_read, 1, N)
    assert two == [0, 0, EPS, Q(15, 224)]
    assert three[:5] == [0, 0, 0, Q(3, 128), Q(33, 1280)]
    assert all(z == Q(115, 2048) for z in three[5:])
    assert max(three) < EPS
    return dict(through=N, two=list(map(str, two)), three_first_six=list(map(str, three[:6])),
                mean_split=separating_words(5, 1, short, short_read),
                tighter_uniform_split=separating_words(5, 0,
                    lambda t, i, b: update(4, t, i, b), lambda t, i: read(4, t, i)))


@cache
def block(d, n, k):
    return ((1 - pi(d)) * 3 ** (n - k) + pi(d) * 3 ** k) / 4 ** n


@cache
def factor(d, e, n, k):
    return Q(3, 16) ** n / (block(d, n, k) * block(e, n, k))


def conditional_checks():
    count = trials = 0
    for d in range(-5, 6):
        for e in range(d, 6):
            for n in range(10):
                tv = 0
                for k in range(n + 1):
                    gap = abs(block(d, n, k) - block(e, n, k))
                    tv += comb(n, k) * gap / 2
                    amp = factor(d, e, n, k)
                    assert amp * (h(e) - h(d)) == h(e + 2 * k - n) - h(d + 2 * k - n)
                    assert 0 < amp <= Q(3) ** abs(2 * k - n)
                    count += 1
                    for m in range(n + 1):
                        for j in range(max(0, k + m - n), min(k, m) + 1):
                            shift = 2 * j - m
                            assert amp == factor(d, e, m, j) * factor(d + shift, e + shift, n - m, k - j)
                            trials += 1
                assert tv <= pi(e) - pi(d)
    samples = []
    for n in range(65):
        assert pi(n + 2) - pi(n) <= Q(1, 3) ** n
        p = block(n, n, 0)
        assert p == 2 * HI ** n / (1 + 3 ** n) > 0
        assert (h(n + 2) - h(n)) * factor(n, n + 2, n, 0) == Q(1, 5)
        if n in (1, 5, 16):
            samples.append(dict(n=n, before=str(h(n + 2) - h(n)), probability=str(p),
                                amplification=str(factor(n, n + 2, n, 0)), after="1/5"))
    return dict(blocks=count, factorizations=trials, jump_through=64, rare=samples)


def main():
    print(json.dumps(dict(ports=port_checks(40), counter=counter_checks(72),
                          mean=mean_checks(160), conditioning=conditional_checks()),
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
