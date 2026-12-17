"""All 4096 paid histories. No model, I/O, or random sampling."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, isqrt
import json

if not __debug__:
    raise SystemExit("assertions are required")

N = 12
A = range(8)
DEN = 96**4


def rotate(z):
    return (z >> 1) | ((z & 1) << 11)


F_X = [sum(((a >> j) & 1) << (4*j) for j in range(3)) for a in A]
F_Y = [0] + [sum(1 << ((-t-s) % N) for t in range(5))
             for s in (0, 1, -1, 2, -2, 3, -3)]


def advance(x, y, a):
    return rotate(x) ^ F_X[a], rotate(y) ^ F_Y[a]


def row(x, y):
    i, j = x & 1, y & 1
    return [9 + 6*i, 9 + 6*j] + [13 - i - j]*6


def price(x):
    return 3 + 2*(x & 1)  # probability numerator over 32


TABLE = [[7, 6, 5, 4, 3, 2, 1, 0], [7, 0, 5, 2, 3, 4, 1, 6],
         [0, 7, 2, 5, 4, 3, 6, 1], list(A)]


def book(x, y):
    return TABLE[2*(x & 1)+(y & 1)]


def restore(t, bits):
    if t > 4:
        return bits, None, False
    x = y = 0
    for i in range(min(3, t)):
        a = book(x, y).index((bits >> (3*i)) & 7)
        x, y = advance(x, y, a)
    if t < 4:
        return x, y, False
    q, z = (bits & 511).bit_count(), bits >> 9
    if q < 7:
        a, flag = z, False
    elif q == 7:
        j = 2 if x & y & 1 else 0
        a, flag = z + (z > j), z == j
    elif q == 8:
        a, flag = 2*[0, 1, 2, 4].index(z), True
    else:
        a, flag = 6, True
    return (*advance(x, y, a), flag)


def report(t, bits):
    proxy, _, flag = restore(t, bits)
    return 4 if flag else price(proxy)


def update(t, bits, a):
    x, y, _ = restore(t, bits)
    if t >= 4:
        return rotate(x) ^ F_X[a]
    assert bits < 1 << (3*t)
    if t < 3:
        z = book(x, y)[a]
    else:
        q = bits.bit_count()
        if q <= 6:
            z = a
        elif q == 7:
            z = a - (a > (2 if x & y & 1 else 0))
        elif q == 8:
            z = [0, 1, 2, 4][a // 2]
        else:
            z = 0
    return bits | (z << (3*t))


def lower(masses):
    # Rational lower surrogate for the square root; no FP comparisons.
    totals = []
    for x, y, z in product(range(2), repeat=3):
        pairs = list(zip(row(x, y), row(x, z)))
        u = [isqrt(10**6*p*q) for p, q in pairs]
        assert all(m*m <= 10**6*p*q for m, (p, q) in zip(u, pairs))
        assert sum(u) >= 95520
        totals.append(sum(u))
    assert 113**2 <= 8*40**2
    overlap = [F(113, 40)*F(199, 200)**j-2 for j in range(12)]
    assert min(overlap) > F(2, 3)
    assert len(masses) == 4096 and sum(masses) == DEN
    cap8 = sum(comb(12, i) for i in range(9))
    limit = sorted(masses)[4096-cap8-1]
    clipped = sum(min(w, limit) for w in masses)
    debt = sum(sorted(masses)[:4096-cap8])
    assert (limit, cap8, clipped, debt) == (13068, 3797, 52911117, 3291921)
    assert clipped - limit*cap8 == debt
    m = F(debt, DEN)
    assert m == F(40641, 1048576)
    lo_abs, lo_excess = m/(3*16*16), m/(3*512*16)
    assert lo_abs > F(1, 20480) and lo_excess > F(1, 655360)
    return dict(min_bridge_mass=min(totals), min_overlap_lower=str(min(overlap)),
                endpoints=cap8, omitted=4096-cap8, clip_level=limit,
                clipped_sum=clipped, tail=debt, tail_probability=str(m),
                mae_lower=str(lo_abs), excess_brier_lower=str(lo_excess))


def run():
    groups = defaultdict(Counter)
    cut = Counter()
    flips = Counter()
    masses = []
    xs = set()
    post_checks = 0
    for letters in product(A, repeat=4):
        x = y = bits = spent = 0
        m = 1
        for t, a in enumerate(letters):
            assert restore(t, bits) == (x, y, False)
            assert report(t, bits) == price(x)
            q = bits.bit_count()
            m *= row(x, y)[a]
            nxt = update(t, bits, a)
            spent += (nxt ^ bits).bit_count()
            bits = nxt
            assert bits < 4096 and bits.bit_count() == spent <= 9
            x, y = advance(x, y, a)
        masses.append(m)
        xs.add(x)
        cut[bits] += 1
        flips[spent] += m
        gap = abs(report(4, bits)-price(x))
        proxy = restore(4, bits)[0]
        xor = x ^ proxy
        later = (xor >> 1).bit_count()
        for a in A:
            true = rotate(x) ^ F_X[a]
            approx = update(4, bits, a)
            assert true ^ approx == rotate(xor)
            # Work through the 11 remaining reports. Once both states
            # are represented in binary, their XOR rotates for ANY
            # common suffix. An arbitrary varying suffix checks indexing.
            errors = 0
            for t in range(5, 16):
                errors += price(true) != report(t, approx)
                letter = (t + a) % 8
                true = rotate(true) ^ F_X[letter]
                approx = update(t, approx, letter)
            assert errors == later
            post_checks += 1
        groups[q].update(mass=m, abs32=m*(gap+2*later),
                         squared1024=m*(gap**2+4*later), histories=1)
    assert len(xs) == 4096 and len(cut) == 4017 == sum(comb(N, i) for i in range(10))
    assert set(cut) == {i for i in range(4096) if i.bit_count() <= 9}
    assert sum(flips.values()) == DEN and max(flips) == 9
    paid = F(sum(c*m for c, m in flips.items()), DEN)
    assert paid == F(13496453, 2359296)
    assert [groups[q]['mass'] for q in (7, 8, 9)] == [4268160, 866592, 69984]
    mae = F(sum(h['abs32'] for h in groups.values()), DEN*16*32)
    excess = F(sum(h['squared1024'] for h in groups.values()), DEN*16*1024)
    assert mae == F(9115, 201326592) < F(1, 20480)
    assert excess == F(9709, 6442450944) < F(1, 655360)
    return dict(all_paid_words=len(masses), denominator=DEN, scored_ticks=16,
                radius8=lower(masses), radius9=dict(groups=groups, endpoints=len(cut),
                fibre_size_counts=Counter(cut.values()), paid_mass=flips,
                mean_paid=str(paid), mae=str(mae), excess_brier=str(excess),
                first_free_letter_checks=post_checks))


if __name__ == '__main__':
    print(json.dumps(run(), indent=2, sort_keys=True))
