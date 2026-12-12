"""Exact tests of the single, three-state learner with a public clock."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import product
import json

if not __debug__:
    raise RuntimeError("Run verification with assertions enabled.")

# State names 0, 1, 2 denote L, M, H. Intermediate M is a live streak.
CAP, BOUND = Q(1, 16), Q(123, 2048)


def warm(t, s, b):
    if t == 0:
        return 2 * b
    if t == 1:
        return min(2, max(0, s + 2 * b - 1))
    if t in (2, 4):
        return min(2, s + b)
    return max(0, s + b - 1)


def probe(d, m, j, s, b):
    if j == 0:
        s = 2 * int(s == 2)
    if s == 2 * d:
        return s
    if (j == 0 or s == 1) and b == d:
        return 2 * d if j == m - 1 else 1
    return 2 * (1 - d)


def listen(d, s):
    return Q(1 + 2 * ((1 - d) if s == 1 else s // 2), 4)


@cache
def position(t):
    # The first bit of the continuing trial schedule is consumed at t=5.
    m, n = 8, t - 5
    while n >= 2 * m * 2 ** m:
        n -= 2 * m * 2 ** m
        m += 1
    return m, 1 - ((n // m) % 2), n % m


def write(t, s, b):
    if t < 5:
        return warm(t, s, b)
    m, d, j = position(t)
    return probe(d, m, j, s, b)


def read(t, s, tune=True):
    if t == 0:
        return Q(1, 2)
    if t == 1:
        return [Q(3, 8), Q(1, 2), Q(5, 8)][s]
    if t == 2 or (t == 4 and not tune):
        return [Q(3, 10), Q(1, 2), Q(7, 10)][s]
    if t == 3:
        return [Q(15, 56), Q(3, 8), Q(7, 10) if tune else Q(5, 8)][s]
    if t == 4:
        return [Q(1, 4), Q(3, 5), Q(3, 4)][s]
    if t == 5:
        return Q(3 if s == 2 else 1, 4)
    return listen(position(t - 1)[1], s)


def loss(t, k, s, tune):
    a, b = 3 ** (t - k), 3 ** k
    return abs((a + b) * read(t, s, tune) - Q(a + 3 * b, 4)) / (2 * 4 ** t)


def backward(T, tune, force=None):
    # Max over every history-dependent stop-or-continue test via backward induction.
    # The value is unconditional mass in a single subtree, not a conditional expectation.
    @cache
    def f(t, k, s):
        base = loss(t, k, s, tune)
        if t == T or (force == "triple" and t == k == 3):
            return base
        cont = sum(f(t + 1, k + b, write(t, s, b)) for b in (0, 1))
        return cont if force else max(base, cont)

    q = f(0, 0, 1)
    f.cache_clear()
    return q


def masses_after_five():
    high = [Counter(), Counter()]
    for x in product((0, 1), repeat=5):
        i = 1
        for t, b in enumerate(x):
            i = write(t, i, b)
        for p in (0, 1):
            high[p][int(i == 2)] += 3 ** x.count(p)
    assert all(sum(v.values()) == 4 ** 5 for v in high)
    return [[v[0], v[1]] for v in high]


def tick(m, d, p):
    # Build the exact integer two-endpoint transfer by independently enumerating
    # every word in one block and the intermediate three-state reports.
    rows = []
    for start in (0, 2):
        row = [0, 0]
        for x in product((0, 1), repeat=m):
            s = start
            for j, b in enumerate(x):
                s = probe(d, m, j, s, b)
                p0 = d if j + 1 == m and all(y == d for y in x) else start // 2
                assert listen(d, s) == Q(1 + 2 * p0, 4)
            assert s in (0, 2)
            row[s // 2] += 3 ** x.count(p)
        assert sum(row) == 4 ** m
        rows.append(row)
    d0 = (3 if d == p else 1) ** m
    assert rows[1 - d][d] == d0 and rows[d][d] == 4 ** m
    return rows


def multiply(A, B):
    return [[sum(a * b for a, b in zip(row, col)) for col in zip(*B)] for row in A]


def stages():
    entries = []
    t = 5
    states = masses_after_five()
    assert Q(states[0][1] + states[1][0], 4 ** (t + 1)) == Q(115, 2048)
    for m in range(8, 13):
        duration = 2 * m * 2 ** m
        assert position(t) == (m, 1, 0)
        assert position(t + duration - 1) == (m, 0, m - 1)
        assert position(t + duration) == (m + 1, 1, 0)
        for p in (0, 1):
            M = multiply(tick(m, 1, p), tick(m, 0, p))
            for _ in range(m):
                M = multiply(M, M)
            states[p] = multiply([states[p]], M)[0]
        t += duration
        total = 4 ** t
        assert all(sum(u) == total for u in states)
        num = states[0][1] + states[1][0]
        den = 4 * total
        assert num * 16 < den
        # True loss at the boundary plus a uniform bound for every later stopping premium.
        after = Q(num, den) + Q(1, 2) ** (m + 1)
        assert after <= Q(17, 16) * Q(2, 3) ** m
        entries.append({"window": m, "at": t,
                        "loss_upper_ppb": -((-num * 10**9) // den),
                        "stopping_with_tail_upper_ppb":
                            -((-after.numerator * 10**9) // after.denominator)})
    return entries


def main():
    old = backward(5, False)
    trip = backward(5, False, "triple")
    assert old == Q(99, 1280) and trip == Q(73, 1024) > CAP
    assert backward(5, True) == backward(5, True, "never") == Q(115, 2048)
    scores = [backward(t, True, "never") for t in range(6)]
    tests = []
    for t in (5, 13, 21, 37, 69, 101):
        a = backward(t, True, "never")
        b = backward(t, True)
        assert a <= b <= BOUND < CAP
        tests.append({"t": t, "fixed": str(a), "stopping": str(b)})
    print(json.dumps(dict(old_envelope_t5=str(old), old_triple_stop=str(trip),
                          first_six=list(map(str, scores)), adaptive=tests,
                          first_five_masses=masses_after_five(), stages=stages()),
                     sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
