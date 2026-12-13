"""Independent exact checks on actual sealed rows and binary parity matrices.
No numerical optimization, random trials or Lean dependencies.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb
import json

if not __debug__:
    raise RuntimeError("Python assertions disabled")

slots = tuple(combinations(range(4), 2))
vertical = (slots.index((0, 1)), slots.index((2, 3)))


def archive(theta, xs):
    return tuple(tuple(theta if x in s else None for s in slots) for x in xs)


def audit(A, i, b, y, address):
    return A[i][address] == (y ^ b)


def extract(A):
    theta = next(x for x in A[0] if x is not None)
    g = sum((row[vertical[1]] is not None) << i for i, row in enumerate(A))
    return theta, g


def full_rows(n):
    return [archive(theta, xs) for theta in (0, 1)
            for xs in product(range(4), repeat=n)]


def check_boxes():
    tested = 0
    for n in (1, 2, 3):
        rows = full_rows(n)
        assert len(set(rows)) == 2 * 4**n
        for sign in (0, 1):
            for book in product(range(6), repeat=n):
                counts = Counter()
                for A in rows:
                    tested += 1
                    if extract(A)[0] != sign:
                        continue
                    mask = sum((not audit(A, i, 0, sign, s)) << i
                               for i, s in enumerate(book))
                    counts[mask] += 1
                assert counts == {mask: 2**n for mask in range(2**n)}
    return tested


def check_two_names():
    # n=3, one fixed theta. Each name is an arbitrary six-slot table.
    # For a given archive, choosing the first with probability p requires
    # p >= 1/2 on a first-only hit and p <= 1/2 on a second-only hit.
    # A double miss is impossible. A strict improvement requires one of
    # the names to succeed at every window (otherwise conflicting bounds).
    rows = [archive(0, x) for x in product(range(4), repeat=3)]
    books = {}
    for book in product(range(6), repeat=3):
        success = 0
        for a, A in enumerate(rows):
            for i, s in enumerate(book):
                success |= audit(A, i, 0, 0, s) << (3*a+i)
        books[book] = success
    all_hits = (1 << (3*len(rows))) - 1
    good = strictly_better = 0
    for L, R in product(books, repeat=2):
        if (books[L] | books[R]) != all_hits:
            continue
        good += 1
        assert all(not (set(slots[l]) & set(slots[r])) for l, r in zip(L, R))
        strictly_better += all(7 in ((books[L] >> (3*a)) & 7,
                                    (books[R] >> (3*a)) & 7)
                               for a in range(len(rows)))
    assert (good, strictly_better) == (216, 0)
    # Two constant vertical tables do give radius one, a weaker condition.
    avg = max(min(sum(not audit(A, i, 0, 0, s) for i in range(3))
                  for s in vertical) for A in rows)
    assert avg == 1
    return dict(ordered_pairs=len(books)**2, at_half=good,
                below_half=strictly_better, worst_average=str(Q(avg, 3)))


def parity(g, k, r):
    # Multiply a binary matrix row by row using bit-count parity.
    return sum((((g & mask).bit_count() % 2) << b)
               for b, mask in enumerate(matrix(k, r)))


from functools import lru_cache
@lru_cache(None)
def matrix(k, r):
    cols = list(range(1, 2**k))*r
    return tuple(sum(((c >> b) & 1) << i for i, c in enumerate(cols))
                 for b in range(k))


def corrections(k, r, s):
    q = 2**k
    e = [0] + [1 << i for i in range(q-1)]
    return [(e[a] ^ e[a ^ s]) << (j*(q-1))
            for j in range(r) for a in range(q)]


def check_codes():
    total_inputs = total_seeds = total_syndromes = 0
    for k, r in [(1, i) for i in range(1, 9)] + [(2, 1), (2, 2), (3, 1)]:
        q, n = 2**k, (2**k-1)*r
        code = {g for g in range(1 << n) if parity(g, k, r) == 0}
        assert len(code) == 1 << (n-k)
        assert len(matrix(k, r)) == k
        for g in range(1 << n):
            total_inputs += 1
            s = parity(g, k, r)
            outputs = [g ^ z for z in corrections(k, r, s)]
            total_seeds += len(outputs)
            assert len(outputs) == r*q and set(outputs) <= code
            # Direct scan of the entire codebook, independent of sampling.
            hist = Counter((g ^ c).bit_count() for c in code)
            assert r*hist[0] + hist[1] == r
            assert (g in outputs) == (s == 0)
            for i in range(n):
                wrong = sum(((g ^ c) >> i) & 1 for c in outputs)
                assert wrong == (2 if s else 0)
    large = []
    for k, r in ((3, 25), (4, 7), (5, 3), (6, 2), (7, 1)):
        q, n = 2**k, (2**k-1)*r
        for s in range(q):
            total_syndromes += 1
            patterns = corrections(k, r, s)
            assert all(parity(z, k, r) == s for z in patterns)
            if s:
                # Ignore the order of the two toggles. One singleton per
                # repetition, the other n-r coordinates are disjoint pairs.
                mult = Counter(patterns)
                assert set(mult.values()) == {2}
                assert Counter(z.bit_count() for z in mult) == {1:r, 2:(n-r)//2}
                assert sum(mult.keys()) == (1 << n)-1
                assert all(sum((z >> i) & 1 for z in patterns) == 2 for i in range(n))
            else:
                assert set(patterns) == {0}
        large.append([k, r, n, n+1-k, str(Q(2, r*q))])
    assert large[0] == [3, 25, 175, 173, '1/100']
    return dict(all_small_words=total_inputs, small_word_seed_pairs=total_seeds,
                large_syndromes=total_syndromes, large_k_r_n_bits_risk=large)


def check_raw():
    # Include all second coordinates, both theta values, all private tosses,
    # and both possible fresh-bit outcomes at each late window.
    count = raw_words = 0
    for k, r in ((1, 1), (1, 2), (1, 3), (2, 1), (2, 2)):
        n = r * (2**k-1)
        for A in full_rows(n):
            raw_words += 1
            theta, g = extract(A)
            s = parity(g, k, r)
            wrong = [0]*n
            for corr in corrections(k, r, s):
                u = (theta, g ^ corr)
                assert parity(u[1], k, r) == 0
                joint = True
                for i in range(n):
                    slot = vertical[(u[1] >> i) & 1]
                    for b in (0, 1):
                        count += 1
                        y = u[0] ^ b
                        assert y == (next(x for x in A[i] if x is not None) ^ b)
                        ok = audit(A, i, b, y, slot)
                        wrong[i] += not ok
                        joint &= ok
                assert joint == (s == 0)
            assert wrong == [4 if s else 0]*n
    return dict(archives=raw_words, late_audits=count)


def check_joint():
    # For n=3 test every label budget up to the exact endpoint. An alternating
    # theta schedule wraps around; length >=2 always contains both theta values.
    n, F = 3, 16
    tested = 0
    for A in full_rows(n):
        theta, g = extract(A)
        exact = (g << 1) | theta
        for W in range(2, F+1):
            wins = 0
            for start in range(F):
                table = [(start+j) % F for j in range(W)]
                recovered = exact if exact in table else next(t for t in table if t % 2 == theta)
                assert recovered % 2 == theta
                wins += all(audit(A, i, 0, recovered % 2, vertical[(recovered >> (i+1)) & 1])
                            for i in range(n))
                tested += 1
            assert wins == W
        blind = sum(all(audit(A, i, 0, theta, vertical[(z >> i) & 1])
                        for i in range(n)) for z in range(1 << n))
        assert blind == 1
    boundary = 0
    for tri in product(slots, repeat=3):
        incidences = Counter(x for s in tri for x in s)
        assert sum(v > 2 for v in incidences.values()) <= 2
        boundary += sum(v == 2 for v in incidences.values()) == 3
    assert boundary == 24
    return dict(shared_interval_archive_budget_seed_triples=tested,
                random_slot_triples=6**3, three_points_at_two_thirds=boundary)


def check_arithmetic():
    cases = 0
    for k in range(1, 11):
        for r in range(1, 33):
            n = r*(2**k-1)
            W = 1 << (n+1-k)
            edge = Q(2, r*2**k)
            full = 1 << (n+1)
            assert edge*(n+r-1) < 2 == edge*(n+r)
            assert W*(n+r) == full*r
            assert W*(n+r+1) < full*(r+1)
            cases += 1
    fixed = []
    for n in (128, 512, 2048, 8192):
        j = n//10
        V = sum(comb(n, i) for i in range(j+1))
        v = V - comb(n, j)
        ceil_cover = ((n+1)*(1 << n) + v-1)//v
        L, U = ((2 << n)+V-1)//V, 2*n**3*ceil_cover
        assert L <= U
        fixed.append([n, (L-1).bit_length(), min(n+1, (U-1).bit_length())])
    return dict(incidence_parameters=cases, at_ten_percent_n_lower_upper_bits=fixed)


print(json.dumps(dict(archive_table_pairs=check_boxes(), two_names_one_sign=check_two_names(),
                      codes=check_codes(), raw=check_raw(), joint=check_joint(),
                      arithmetic=check_arithmetic()), indent=2, sort_keys=True))
