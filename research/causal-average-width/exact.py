"""Deterministic, chronological, integer/Fraction cross-checks. Python >= 3.10."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb
import json

if not __debug__:
    raise SystemExit("run with assertions enabled")


def rot(x, j, n):
    j %= n
    return ((x >> j) | (x << (n - j))) & ((1 << n) - 1)


def tables(k):
    n = 3 * k
    v = sum(rot(1, j, n) for j in range(5))
    x = [sum(((a >> j) & 1) << (k * j) for j in range(3)) for a in range(8)]
    y = [0] + [rot(v, j, n) for j in [0, 1, -1, 2, -2, 3, -3]]
    assert all(len(set(t)) == 8 and all(t[i] % 2 == i % 2 for i in range(8))
               for t in (x, y))
    return x, y


def frame(k):
    n = 3 * k
    sizes = []
    for cols in tables(k):
        bank = {rot(a, j, n) for a in cols[1:] for j in range(n)}
        sizes.append(len(bank))
        for t, a in product(range(n), cols):
            delta = rot(a, -(t + 1), n)
            assert delta == 0 or delta in bank
            for z in [0, 1, 42, (1 << n) - 1]:
                assert rot(rot(z, -t, n) ^ delta, t + 1, n) == rot(z, 1, n) ^ a
    assert sizes == [7 * k, 3 * k]
    return sizes


def law(den, x, y):
    lo, hi = {48: (6, 18), 96: (9, 15)}[den]
    p, q = [(lo, hi)[i & 1] for i in (x, y)]
    row = (p, q) + ((den - p - q) // 6,) * 6
    assert sum(row) == den and min(row) > 0
    return row


def law_table(den):
    rows = [law(den, x, y) for x, y in product(range(2), repeat=2)]
    ss = max(sum(s * s for s in r) for r in rows)
    overlap = min(sum(map(min, a, b)) for a, b in product(rows, repeat=2) if a[0] == b[0])
    return dict(rows=rows, min_units=min(map(min, rows)), max_squares=ss,
                collision_ratio=str(F(8 * ss, den**2)), min_same_X=overlap)


def run(h, k, den, start=(0, 0)):
    x, y = start
    sx, sy = tables(k)
    w = 1
    for a in h:
        w *= law(den, x, y)[a]
        x, y = rot(x, 1, 3*k) ^ sx[a], rot(y, 1, 3*k) ^ sy[a]
    return x, y, w


def old_window():
    entries = [run(w, 4, 48) for w in product(range(8), repeat=4)]
    assert len(set(x for x, _, _ in entries)) == 4096
    assert len(set(y for _, y, _ in entries)) == 386
    w = sorted((t for _, _, t in entries), reverse=True)
    assert sum(w) == 48**4
    ball = sum(comb(12, j) for j in range(5))
    assert ball == sum(1 for x in range(4096) if x.bit_count() <= 4) == 794
    clip = sum(min(1296, t) for t in w)
    tail = sum(w[ball:])
    assert clip == 2900448 and tail == clip - ball * 1296 == 1871424
    p = F(tail, 48**4)
    assert p == F(361, 1024)
    eta = F(3, 4)**11
    floors = [p * eta / (16 * 2 * c) for c in (4, 32)]
    assert floors[0] > F(1, 20480) and floors[1] > F(1, 655360)
    return dict(k=4, words=len(w), distinct_X=4096, distinct_Y=386,
                denominator=sum(w), histogram=sorted(Counter(w).items()),
                ball=ball, at_cut=w[ball-1:ball+1], clipped_1296_sum=clip,
                tail_weight=tail, tail=str(p), minimum_overlap_at_11_letters=str(eta),
                all_16_mae_floor=str(floors[0]), all_16_excess_brier_floor=str(floors[1]))


def alternative_ratios():
    def calc(s, den):
        d = s**4 * 8**3 * 2 * 257**3
        return F(d**80 * 3**248, 2**248 * den**640 * 16**479)
    z = calc(1176, 96)
    q = calc(672, 48)
    assert F(959092, 10**6) < z < F(959093, 10**6)
    assert q > (1 << 300) and q == z * (F(7, 3) / F(49, 48)) ** 320
    for a, t in product(range(32), range(45)):
        assert (1+t)*16**a <= 16**t + a*16**a
    return dict(near_strict_ratio_floor_millionths=z.numerator * 10**6 // z.denominator,
                old_same_argument_fails=(q > 1), old_ratio_exceeds_power_of_2=300,
                mae=str(F(1, 640*32)), excess_brier=str(F(1, 640*1024)))


def step(q, a, i, b):
    # A test writer, intentionally not alleged to be optimal.
    idx = (3*a + i + q.bit_count()) % (b+1)
    return q ^ ((1 << idx) if idx < b else 0)


def mask_check(h, suffix, b):
    # One sample controller, all 4096 old blocks, one fixed suffix. This
    # checks the code geometry, not an estimate of average risk.
    k, n = 4, 12
    assert len(suffix) == n
    fx, _ = tables(k)
    start = run(h, k, 96)[:2]
    p = 0
    for t, a in enumerate(h):
        p = step(p, a, t, b)
    t0 = len(h) + k
    zsum = mass = moment = 0
    seen, endpoints = set(), set()
    for w in product(range(8), repeat=k):
        x, _, wgt = run(w, k, 96, start)
        assert x not in endpoints
        endpoints.add(x)
        mass += wgt
        moment += wgt**2
        tag = p
        for j, a in enumerate(w):
            tag = step(tag, a, len(h) + j, b)
        d = (tag ^ p).bit_count()
        assert d <= k and tag < 1 << b
        state, err = tag, 0
        common = 0
        start_x = x
        for j, a in enumerate(suffix):
            report = (state.bit_count() + t0 + j) & 1
            err |= ((x & 1) ^ report) << j
            assert (x ^ common) & 1 == (start_x >> j) & 1
            state = step(state, a, t0 + j, b)
            x = rot(x, 1, n) ^ fx[a]
            common = rot(common, 1, n) ^ fx[a]
        assert (tag, err) not in seen
        seen.add((tag, err))
        zsum += (1 << (b-d)) * 256**(n-err.bit_count())
    assert len(seen) == len(endpoints) == 4096 and zsum <= 3**b * 257**n
    assert mass == 96**k and moment <= 1176**k
    return dict(past=h, suffix=suffix, b=b, unique_pairs=len(seen), old_mass=mass,
                old_second_moment=moment, packing_sum=zsum)


def main():
    old, near = law_table(48), law_table(96)
    assert (old['min_units'], old['max_squares'], old['min_same_X']) == (2, 672, 36)
    assert (near['min_units'], near['max_squares']) == (9, 1176)
    tests = [([], [0]*12, 0), ([2, 6, 4], [7, 2, 5, 0]*3, 7),
             ([1, 4, 0, 7, 2], [i % 8 for i in range(12)], 12)]
    return dict(old=old, near=near, frames_k4_k9=[frame(4), frame(9)],
                old_finite=old_window(), bounds=alternative_ratios(),
                fixed_suffix_diagnostics=[mask_check(*e) for e in tests])


if __name__ == '__main__':
    print(json.dumps(main(), sort_keys=True, indent=2))
