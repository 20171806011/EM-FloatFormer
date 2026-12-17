"""Independent chronological word checks. No third-party packages or learned models."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import json

if not __debug__:
    raise SystemExit("keep assertions enabled")

K, N = 4, 12


def rot(x, j=1):
    j %= N
    return ((x >> j) | (x << (N-j))) & ((1 << N)-1)


def make_tables():
    v = sum(rot(1, i) for i in range(5))
    f = [sum(((a >> i) & 1) << (K*i) for i in range(3)) for a in range(8)]
    g = [0] + [rot(v, i) for i in (0, 1, -1, 2, -2, 3, -3)]
    return f, g


X, Y = make_tables()


def update(x, y, a):
    return rot(x) ^ X[a], rot(y) ^ Y[a]


def row(x, y):
    p, q = (9 + 6*(v & 1) for v in (x, y))
    w = [p, q] + [(96-p-q)//6]*6
    assert min(w) >= 9 and sum(w) == 96
    return w


# Input alphabet -> three-bit cell. Literal arrays cross-check the Lean mapping.
CODES = {
    (0, 0): [7, 6, 5, 4, 3, 2, 1, 0],
    (0, 1): [7, 0, 5, 2, 3, 4, 1, 6],
    (1, 0): [0, 7, 2, 5, 4, 3, 6, 1],
    (1, 1): [0, 1, 2, 3, 4, 5, 6, 7],
}


def moments():
    answer = {}
    for (x, y), z in CODES.items():
        assert sorted(z) == list(range(8))
        assert z == [a ^ (6 if x != y and a % 2 else 0) ^ (0 if x else 7)
                     for a in range(8)]
        costs = [j.bit_count() for j in z]
        w = row(x, y)
        mass = [sum(p for p, c in zip(w, costs) if c == i) for i in range(4)]
        raw = sum(p*j for j, p in enumerate(mass))
        tilted = sum(p*9**j * 8**(3-j) for j, p in enumerate(mass))
        assert raw <= 136 and tilted <= 58395
        # Row-local optimality only. No global optimality is inferred.
        assert raw == sum(a*b for a, b in zip(sorted(w, reverse=True), sorted(costs)))
        answer[f"{x}{y}"] = dict(cost_mass=mass, mean_numerator=raw, mgf_numerator=tilted)
    assert max(u['mean_numerator'] for u in answer.values()) == 136
    assert max(u['mgf_numerator'] for u in answer.values()) == 58395
    return answer


def verify_constants():
    d = 1176**4 * (16**10 + 9**10)**3 * 8**3
    z = F(d**16 * 25**48, 96**128 * 3**36 * 4**1020)
    assert F(979103, 10**6) < z < F(979104, 10**6)
    assert 25**16 * 3**25 < 4**57
    assert 4**32 <= 25**16
    ratio = F(58395**2, 96**2*72**3)
    assert ratio == F(378886225, 382205952)
    assert 2560**2 * ratio**1800 < 1
    for n in range(32):
        for a in range(n+1):
            t = 3**a * 4**(n-a)
            for j in range(n+1):
                assert (4+a)*t <= 4 * 3**j * 4**(n-j) + j*t
    return dict(pivot_floor_millionths=(10**6*z.numerator)//z.denominator,
                wide_slope_ratio=str(F(25**16 * 3**25, 4**57)),
                tail_base=str(ratio),
                tail_check_1800_scaled_floor_millionths=int(10**6*2560**2*ratio**1800),
                first_in_family_at_or_above_1800=1804)


def restore(t, z):
    # No other machine state. Missing or skipped cells are read as 000.
    assert 0 <= z < 1 << N
    if t > K:
        return z, None
    x = y = 0
    for j in range(t):
        c = (z >> (3*j)) & 7
        a = CODES[x & 1, y & 1].index(c)
        x, y = update(x, y, a)
    return x, y


def writer(t, z, a, cap):
    x, y = restore(t, z)
    if t < K:
        assert z >> (3*t) == 0
        c = CODES[x & 1, y & 1][a]
        return z | (c << (3*t)) if z.bit_count() + c.bit_count() <= cap else z
    # The forecast at t=K comes first. Only then is X materialized.
    return rot(x) ^ X[a]


def one_cap(cap):
    mass = 0
    actual_paid = wrong = 0
    cost_mass = Counter()
    tags = set()
    exact_states = set()
    overflow_mass = 0
    tail_mask_checks = 0
    for u in product(range(8), repeat=K):
        x = y = z = fee = used = errors = 0
        w = 1
        for t, a in enumerate(u):
            errors += (restore(t, z)[0] ^ x) & 1
            w *= row(x, y)[a]
            fee += CODES[x & 1, y & 1][a].bit_count()
            nxt = writer(t, z, a, cap)
            used += (z ^ nxt).bit_count()
            z = nxt
            x, y = update(x, y, a)
            assert used == z.bit_count() <= cap
            if fee <= cap:
                assert restore(t+1, z) == (x, y) and used == fee
        tags.add(z)
        exact_states.add(x)
        delta = x ^ restore(K, z)[0]
        # Every actual continuation rotates precisely the same XOR. Thus all
        # n subsequent pre-arrival comparisons sum to popcount(delta) for
        # every suffix, so suffix law marginalizes to 1 given this prefix.
        errors += delta.bit_count()
        if fee <= cap:
            assert not errors
        else:
            overflow_mass += w
        # Independently exercise the first uncharged transition on all letters.
        for a in range(8):
            assert ((rot(x) ^ X[a]) ^ writer(K, z, a, cap)) == rot(delta)
            tail_mask_checks += 1
        mass += w
        actual_paid += w*used
        wrong += w*errors
        cost_mass[used] += w
    assert mass == 96**K and len(exact_states) == 4096
    assert max(cost_mass) == cap and wrong <= 4*K*overflow_mass
    if cap == 3*K:
        assert len(tags) == 4096 and wrong == overflow_mass == 0
        assert 12*actual_paid <= 17*K*mass
    mae, ex = (F(wrong, (4*K)*mass*c) for c in (16, 256))
    return dict(cap=cap, tag_count=len(tags), max_paid=max(cost_mass),
                paid_expected=str(F(actual_paid, mass)), overflow=str(F(overflow_mass, mass)),
                mass=mass, mae=str(mae), excess_brier=str(ex), flips_mass=sorted(cost_mass.items()),
                meets_mae=mae<=F(1, 20480), meets_excess_brier=ex<=F(1, 655360),
                first_post_arrival_XOR_tests=tail_mask_checks)


def main():
    entries = [one_cap(c) for c in range(3*K+1)]
    for u in entries:
        if u['meets_mae'] or u['meets_excess_brier']:
            assert F(u['paid_expected']) > F(17*K, 16)
    return dict(prefix_words=8**K, k=K, forecast_ticks=4*K, row_checks=moments(),
                algebra=verify_constants(), adaptive_writer_by_cap=entries,
                smallest_tested_cap_meeting_both_for_this_writer_only=next(
                    u['cap'] for u in entries if u['meets_mae'] and u['meets_excess_brier']))


if __name__ == '__main__':
    print(json.dumps(main(), indent=2, sort_keys=True))
