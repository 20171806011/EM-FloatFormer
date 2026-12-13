"""Integer verification on actual six-address rows, independent of Lean.

A point is 2*first+second. A raw value is None or the shared bit.
Only the checker's world generator receives point names.
"""
from collections import Counter
from itertools import combinations, product
from functools import reduce
from operator import xor
import json

if not __debug__:
    raise RuntimeError("Python assertions disabled")

SLOTS = tuple(combinations(range(4), 2))
ROWS = {(s, x): tuple(s if x in A else None for A in SLOTS)
        for s in (0, 1) for x in range(4)}


def project(p, direction):
    return (p >> 1, p & 1, (p >> 1) ^ (p & 1))[direction]


SLOT = {(d, bit): SLOTS.index(tuple(p for p in range(4) if project(p, d) == bit))
        for d in range(3) for bit in (0, 1)}
assert len(set(SLOT.values())) == 6


def read_bit(row):
    return next(x for x in row if x is not None)


def audit(row, new, report, address):
    return row[address] == (report ^ new)


def missmask(A, sign, table):
    return sum((not audit(row, 0, sign, addr)) << i
               for i, (row, addr) in enumerate(zip(A, table)))


def small_all():
    # n=r=2: at each fixed sign, exactly two labels, budget 1/2.
    # Any archive and window missed by both is impossible. If none,
    # a uniform pair already works. No optimality theorem used here.
    worlds = [tuple(ROWS[0, p] for p in x) for x in product(range(4), repeat=2)]
    tables = tuple(product(range(6), repeat=2))
    works = 0
    for u, v in product(tables, repeat=2):
        good = equal = True
        for A in worlds:
            a, b = missmask(A, 0, u), missmask(A, 0, v)
            good &= not (a & b)
            equal &= (2*(int(a == 0)+int(b == 0)) +
                      int(a.bit_count() == 1)+int(b.bit_count() == 1) == 2)
        assert good == equal
        works += int(good)
    assert works == 36
    return dict(ordered_tables=len(tables)**2, tight_and_works=works)


def wordset(k, r):
    cols = list(range(1, 1 << k))*r
    n = len(cols)
    return tuple(w for w in range(1 << n)
                 if reduce(xor, (c for j, c in enumerate(cols) if (w >> j) & 1), 0) == 0)


def variants(k, r, mixed):
    n = r*((1 << k)-1)
    code = wordset(k, r)
    switched = set()
    if mixed:
        assert n == 7 and r == 1
        # Span of triples {1,2,3}, {1,4,5}, {1,6,7}. Position 1 is the low bit.
        switched = {reduce(xor, (g for g, bit in zip((7, 25, 97), z) if bit), 0)
                    for z in product(range(2), repeat=3)}
        assert len(switched) == 8 and switched < set(code)
    tables = {}
    for sign in (0, 1):
        tables[sign] = [tuple(SLOT[1+sign if i == 0 and w in switched else 0,
                                   (w >> i) & 1] for i in range(n)) for w in code]
    if mixed:
        assert all(len({t[0] for t in tables[s]}) == 4 for s in (0, 1))
        assert {t[0] for s in (0, 1) for t in tables[s]} == set(range(6))
    return tables


def verify_ledger(k, r, mixed):
    n = r*((1 << k)-1)
    D = r*(n+r)
    tables = variants(k, r, mixed)
    assert sum(map(len, tables.values()))*(n+r) == r*(2 << n)
    empty = covered = checked = edges = audited = 0
    hist = Counter()
    for sign in (0, 1):
        for x in product(range(4), repeat=n):
            A = tuple(ROWS[sign, p] for p in x)
            # Construct the paid-ticket distribution from raw observations.
            theta = read_bit(A[0])
            assert theta == sign
            masks = [missmask(A, theta, t) for t in tables[theta]]
            assert len(set(masks)) == len(masks)
            widths = [m.bit_count() for m in masks]
            assert r*widths.count(0)+widths.count(1) == r
            if 0 in masks:
                covered += 1
                tickets = [D if m == 0 else 0 for m in masks]
            else:
                empty += 1
                marked = {m.bit_length()-1 for m in masks if m.bit_count() == 1}
                assert len(marked) == r
                nbr = [set() for _ in range(n)]
                for m in masks:
                    if m.bit_count() == 2:
                        i, j = (i for i in range(n) if (m >> i) & 1)
                        assert j not in nbr[i]
                        nbr[i].add(j)
                        nbr[j].add(i)
                        edges += 1
                for i in range(n):
                    assert len(nbr[i]) == (0 if i in marked else r)
                    hist[len(nbr[i])] += 1
                tickets = [2*r if d == 1 else 2 if d == 2 else 0 for d in widths]
            assert sum(tickets) == D
            # At the actual audit interface, independently check both bit outcomes.
            active = [(t, q) for t, q in zip(tables[theta], tickets) if q]
            for i, row in enumerate(A):
                for new in (0, 1):
                    y = theta ^ new
                    assert y == (sign ^ new)
                    wrong = sum(q for t, q in active if not audit(row, new, y, t[i]))
                    audited += len(active)
                    assert wrong == (0 if 0 in masks else 2*r)
                    checked += 1
    return dict(n=n, r=r, mixed=mixed, covered_worlds=covered, uncovered_worlds=empty,
                degree_histogram=dict(hist), available_edges=edges,
                marginal_constraints=checked, raw_audits=audited)


def check_slices():
    n = 7
    code = wordset(3, 1)
    # Raw address involution, all six slots, both signs, both observation bits.
    permutations = {}
    local = 0
    for b in (0, 1):
        pi = tuple(SLOTS.index(tuple(sorted(p ^ (b << 1) for p in s))) for s in SLOTS)
        assert all(pi[pi[j]] == j for j in range(6))
        permutations[b] = pi
        for s, x, j in product(range(2), range(4), range(6)):
            assert ROWS[s, x][pi[j]] == ROWS[s, x ^ (b << 1)][j]
            local += 1
    # Vertical pointers depend only on the first bit. Cover both signs, every
    # complete B and every effective first-coordinate table; the second bits
    # drop out, by the following exhaustive one-row check.
    for s, x, b, t in product(range(2), range(4), range(2), range(2)):
        assert audit(ROWS[s, x], b, s ^ b, SLOT[0, t ^ b]) == (x >> 1 == t ^ b)
    tested = 0
    for sign, B, g in product((0, 1), range(1 << n), range(1 << n)):
        dist = [((c ^ B) ^ g).bit_count() for c in code]
        assert dist.count(0)+dist.count(1) == 1
        tested += 1
    # Same label cannot use the current fresh bit as an old steering signal.
    opposed = 0
    for sign, x, i, c in product((0, 1), range(4), range(n), code):
        row = ROWS[sign, x]
        wins = sum(audit(row, b, sign ^ b, SLOT[0, ((c >> i) & 1) ^ b]) for b in (0, 1))
        assert wins == 1
        opposed += 1
    return dict(raw_address_swaps=local, all_effective_slices=tested,
                opposite_pair_tests=opposed, coordinate_permutations=permutations)


print(json.dumps(dict(two_window=small_all(), ledgers=[
    verify_ledger(1, 1, False), verify_ledger(2, 2, False),
    verify_ledger(3, 1, True)], fresh_slices=check_slices()),
    indent=2, sort_keys=True))
