"""Exact finite witnesses, independent of Lean. Standard library only."""
import json
from fractions import Fraction
from math import comb

if not __debug__:
    raise RuntimeError("assertions must be enabled")


def rot(x, n, t=1):
    t %= n
    return (x >> t) | ((x & ((1 << t) - 1)) << (n - t))


def col(a, n):
    if a < 2:
        return (1 << n) - 1 if a else 0
    e = 1 << (a // 2 - 1)
    return e if (e ^ a) & 1 == 0 else (1 << n) - 1 - e


def inv(c, n):
    if c == 0:
        return 0
    if c == (1 << n) - 1:
        return 1
    unit = c if c.bit_count() == 1 else (1 << n) - 1 - c
    assert unit.bit_count() == 1
    return 2 * unit.bit_length() + (c & 1)


def dx(x, a, r, k):
    shift = (k - 1) * r
    return ((x & ((1 << shift) - 1)) << r) | (a ^ rot(x >> shift, r))


def dy(y, a, n):
    return rot(y, n) ^ col(a, n)


def tape(f, x, word, n):
    z = 0
    for j in range(n):
        z |= (x & 1) << j
        if j < len(word):
            x = f(x, word[j])
    return z


def one(p, move):
    q = p ^ (1 << (move - 1)) if move else p
    assert (p ^ q).bit_count() <= 1
    return q


def syndrome(p, f):
    x = 0
    while p:
        v = p & -p
        x ^= f(v.bit_length())
        p ^= v
    return x


def replay_x(w, r, k):
    d, width = 1 << r, (1 << r) - 1
    banks = [0] * k
    x = 0
    for t, a in enumerate(w):
        i = t % k
        old = syndrome(banks[i], int)
        assert old == x >> ((k - 1) * r)
        move = old ^ rot(old, r) ^ a
        assert 0 <= move < d and 0 <= i * width < k * width
        banks[i] = one(banks[i], move)
        x = dx(x, a, r, k)
        physical = 0
        for bank in banks[i + 1:] + banks[:i + 1]:
            physical = (physical << r) | syndrome(bank, int)
        assert physical == x
    return x


def replay_y(w, n):
    p = y = 0
    for t, a in enumerate(w, start=1):
        move = inv(rot(col(a, n), n, -t), n)
        assert 0 <= move < 2*n+2
        p = one(p, move)
        y = dy(y, a, n)
        assert rot(syndrome(p, lambda j: col(j, n)), n, t) == y
    return y


def masses(d):
    out = []
    for x in range(2):
        for y in range(2):
            a = 1 + 2 * x
            b = 1 + 2 * y
            row = (a * (d-2), b * (d-2), 8-a-b)
            den = 8 * (d-2)
            assert min(row) > 0 and sum(row[:2]) + (d-2)*row[2] == den
            assert Fraction(row[0], den) == Fraction(a, 8)
            assert Fraction(row[1], den) == Fraction(b, 8)
            out.append(list(row))
    return out


def volume(b, k):
    c = s = 1
    for h in range(1, k+1):
        c = c * (b - h + 1) // h
        s += c
    return s


def bound(r):
    # No enumeration of controllers. The first-branch and envelope
    # inequalities are necessary conditions on candidate widths.
    d, n = 1 << r, (1 << (r-1)) - 1
    k, rem = divmod(n, r)
    assert rem == 0 and k >= 2 and n > 2*k and 2*n+2 == d
    masses(d)
    t = 1024
    wt = (d*k*(t-1)**t + t**t-1) // t**t
    assert (wt-1)*t**t < d*k*(t-1)**t <= wt*t**t
    assert 3*wt > d*k
    Q = 1 << n
    def ok(b):
        return volume(b, k) - comb(b+1-d, k) >= Q
    low, high = d-1, k*(d-1)
    assert ok(high) and not ok(low)
    while high-low > 1:
        mid = (low+high)//2
        if ok(mid):
            high = mid
        else:
            low = mid
    assert ok(high) and not ok(high-1)
    combined = max(2*(d-1), wt, high)
    assert combined <= k*(d-1)
    # Sampled directions for large parameters. Inverting the rotated
    # direction selects the actual physical bit, not a permutation.
    tests = 0
    for a in sorted({0, 1, 2, 3, d//2, d-2, d-1}):
        c = col(a, n)
        assert (c ^ a) & 1 == 0 and inv(c, n) == a
        for t in (1, 2, k, n-1, n, n+1, 2*n+3):
            i = inv(rot(c, n, -t), n)
            assert 0 <= i < d and rot(col(i, n), n, t) == c
            tests += 1
    ans = dict(r=r, d=d, k=k, L=n, X_weight_t1024=wt, X_first_branch=high,
               X_combined_lower=combined, X_upper=k*(d-1), Y_exact=d-1,
               strict_ratio_gt=(combined-1)//(d-1), sampled_moves=tests)
    if r <= 11:
        cols = {col(j, n) for j in range(d)}
        assert len(cols) == d and sum(c & 1 for c in cols) == d//2
        assert {rot(c, n) for c in cols} == cols
        assert all(1 << j in cols for j in range(n))
        ans['all_columns'] = len(cols)
    return ans


def full():
    r, k, n, d = 5, 3, 15, 32
    Q = 1 << n
    X = lambda x, a: dx(x, a, r, k)
    Y = lambda y, a: dy(y, a, n)
    zeros = [0] * (n-1)
    patterned = [(17*i + 1) % d for i in range(n-1)]
    pair_idx = []
    checks = 0
    counts = []
    for f in (X, Y):
        rows = [tape(f, x, zeros, n) for x in range(Q)]
        assert sorted(rows) == list(range(Q))
        invs = [0] * Q
        offsets = [rows[f(0, a)] for a in range(d)]
        delta = tape(f, 0, patterned, n)
        for x in range(Q):
            invs[rows[x]] = x
            assert tape(f, x, patterned, n) == (rows[x] ^ delta)
            nxt = [f(x, a) for a in range(d)]
            assert len(set(nxt)) == d
            for a, nx in enumerate(nxt):
                assert 0 <= nx < Q
                assert (nx ^ nxt[0] ^ a) & 1 == 0
                # Exhaustive finite certificate for all equal-input
                # differences by checking affine conjugacy, not Q^2 pairs.
                assert rows[nx] == rot(rows[x], n) ^ offsets[a]
                checks += 1
        assert len({a & ((1 << (n-1))-1) for a in rows}) == Q//2
        pair_idx.append([invs[0], invs[1 << (n-1)]])
        reached = {0}
        numbers = []
        for h in range(1, k+1):
            reached = {f(x, a) for x in reached for a in range(d)}
            expected = d**h if f is X else 2*volume(n, h)
            assert len(reached) == expected
            numbers.append(expected)
        counts.append(numbers)
    assert checks == 2 * Q * d
    # Not an equality of distances between the same raw pasts.
    cross = [(f(f(0, 0), 0) ^ f(f(0, 1), 0)) & 1 for f in (X, Y)]
    assert cross == [0, 1]
    # A current-bit-only tag can be rewritten by a leaky history writer
    # but cannot update online under identical incoming letters.
    for f, h in ((X, 2 << ((k-1)*r)), (Y, 2)):
        assert h & 1 == 0 and f(h, 0) & 1 == 1 and f(0, 0) == 0
    for v in range(Q):
        wx = [0] * (n-k) + [(v >> (i*r)) & (d-1) for i in range(k-1, -1, -1)]
        wy = [d-2 if (v >> j) & 1 else 0 for j in range(n)]
        assert replay_x(wx, r, k) == v == replay_y(wy, n)
    # Dense activity across shifts, not just reachability from zero.
    word = [(31 * j + 7*(j//d) + (j*j)//5) % d for j in range(8*n*d)]
    last = [replay_x(word, r, k), replay_y(word, n)]
    assert all(0 <= v < Q for v in last)
    for t in range(1, n+1):
        for a in range(d):
            i = inv(rot(col(a, n), n, -t), n)
            assert rot(col(i, n), n, t) == col(a, n)
    return dict(L=n, d=d, k=k, target_indices_each_at_common_length=Q,
                integer_weights_by_two_bits=masses(d), weight_den=8*(d-2),
                logical_state_letter_edges=checks, zero_and_pattern_tapes_each=2*Q,
                late_pair_X_Y=pair_idx, gap_in_quarters_for_raw_00_10=cross,
                reachable_after_h_each=counts, writer_edges_on_reach_witnesses=2*Q*n,
                Y_phase_letter_moves=n*d, additional_writes_per_task=len(word),
                dense_path_final_states=last, late_index_query=False)


def main():
    eps = Fraction(1, 8)
    assert abs(Fraction(1, 4) - eps) == abs(3*eps - Fraction(1, 4)) == eps
    assert 2*Fraction(1, 9) < 3*eps - eps
    assert (1 << 16) + 1 == 65537
    family_examples = []
    for i in (1, 2, 3, 4):
        r = (1 << (1 << i)) + 1
        assert pow(2, r-1, r) == 1
        family_examples.append(r)
    rows = [bound(r) for r in (5, 7, 11, 13, 17)]
    print(json.dumps(dict(model="fixed singleton probability, deterministic online",
          threshold="1/8", small=full(), rows=rows, fermat_shape_modular=family_examples),
          sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
