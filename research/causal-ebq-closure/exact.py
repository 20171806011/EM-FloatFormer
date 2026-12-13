#!/usr/bin/env python3
"""Integer-only check of the finite audits. No samples, models, or file input."""
from itertools import product, combinations
from collections import Counter
from math import prod
from fractions import Fraction
import json

BOTTOM = 3
ROT = (1, 2, 0, BOTTOM)
CONJ = (0, 2, 1, BOTTOM)
TRUTH = (0, 1, 2)
CODES = tuple(product(range(4), repeat=3))


def local(row, twist):
    a, b, c = row
    failures = (a != 0, b != ROT[a], c != (CONJ if twist else ROT)[b], a != ROT[c])
    return (sum(failures), row.count(BOTTOM),
            sum(1 << j for j in range(3) if row[j] != j))


def triangle(twist):
    sums = Counter()
    for row in CODES:
        b, a, mask = local(row, twist)
        assert (b == 0) == (row == TRUTH)
        if twist and b == 1:
            assert row == (3, 3, 3)
        sums[b, a, mask.bit_count()] += 1
    assert local((1, 2, 0), twist) == (1 + int(twist), 0, 7)
    assert local((3, 3, 3), twist) == (1, 3, 7)
    # A physical R and C have the same endpoint at 1, not the same action on mistakes.
    assert ROT[1] == CONJ[1] and ROT[CONJ[0]] != CONJ[ROT[0]]
    assert tuple(ROT[CONJ[ROT[j]]] for j in range(4)) == CONJ
    assert tuple(ROT[ROT[ROT[j]]] for j in range(4)) == tuple(range(4))
    return [[*k, v] for k, v in sorted(sums.items())]


def cap(twist, B, A, n):
    return min(n, B, (B + A // 3) // 2) if twist else min(n, B)


def transpose(m):
    return sum(((m >> (3 * i + j)) & 1) << (3 * j + i) for i in range(3) for j in range(3))


def square_costs(twist):
    # Exhaust all 4^9 directional answer arrays; remember optimal costs only after
    # indexing by the full 9-position error mask. Do not posit a line bound here.
    cheap = [[13] * 10 for _ in range(512)]
    restricted = {}
    terms = {row: local(row, twist) for row in CODES}
    count = 0
    for u, v, w in product(CODES, repeat=3):
        count += 1
        bu, au, mu = terms[u]
        bv, av, mv = terms[v]
        bw, aw, mw = terms[w]
        mask = mu + (mv << 3) + (mw << 6)
        A = au + av + aw
        B = bu + bv + bw
        if B < cheap[mask][A]:
            cheap[mask][A] = B
        if twist and B <= 2 and A == 0:
            # Charge *every* unrelated rotation whose answer changes.
            c = sum(x != y for pair in ((u, v), (v, w), (w, u)) for x, y in zip(*pair))
            assert c == 2 * mask.bit_count()
            restricted[mask] = min(c, restricted.get(mask, 10))
    front = []
    for mask, prices in enumerate(cheap):
        best = 13
        for a, b in enumerate(prices):
            if b < best:
                front.append((mask, b, a))
                best = b
        assert best < 13
    return front, restricted, count


def prefix_max(values, lengths):
    n = prod(lengths)
    stride = n
    for length in lengths:
        stride //= length
        for i in range(n):
            if (i // stride) % length and values[i - stride] > values[i]:
                values[i] = values[i - stride]


def square_audit():
    data = [square_costs(t) for t in (False, True)]
    stats = []
    for i, j in product(range(2), repeat=2):
        frontier = data[i][0]
        trans = [(transpose(m), b, a) for m, b, a in data[j][0]]
        lengths = (13, 10, 13, 10)
        best = [-1] * prod(lengths)
        for m, b, a in frontier:
            base = (b * 10 + a) * 130
            for n, d, e in trans:
                idx = base + d * 10 + e
                size = (m | n).bit_count()
                if best[idx] < size:
                    best[idx] = size
        prefix_max(best, lengths)
        for idx, (b, a, d, e) in enumerate(product(*(range(l) for l in lengths))):
            r, c = cap(i, b, a, 3), cap(j, d, e, 3)
            assert best[idx] == 3 * (r + c) - r * c
        stats.append(dict(panel=[i, j], budget_cells=len(best),
                          retained_price_pairs=len(frontier) * len(trans)))
    cm = data[1][1]
    best = [-1] * 100
    for m, c in cm.items():
        for n, d in cm.items():
            idx = 10 * c + d
            best[idx] = max(best[idx], (m | transpose(n)).bit_count())
    prefix_max(best, (10, 10))
    for c, d in product(range(10), repeat=2):
        a, b = min(c // 2, 3), min(d // 2, 3)
        assert best[10 * c + d] == a + b - (a == b == 3)
    return dict(directional_tables=[x[2] for x in data],
                same_mask_nondominated=[len(x[0]) for x in data],
                mixed_panels=stats, cross_caps=[best[i:i+10] for i in range(0,100,10)])


def set_at(t, i, x):
    return t[:i] + (x,) + t[i+1:]


def seal(row):
    return sum(a << (2*j) for j, a in enumerate(row))


def ask(code, i):
    return (code >> (2 * i)) & 3


def cross_example(p, ks):
    assert p >= 3 and len(ks) == p
    cube = tuple(product(range(3), repeat=p))
    atlas = {a: list(a) for a in cube}
    witnesses = [TRUTH, (0,2,2), (0,2,1), (1,2,0)]
    for i, k in enumerate(ks):
        base = set_at((0,) * p, (i + 1) % p, 1)
        for j in range(3):
            a = set_at(base, i, j)
            atlas[a][i] = witnesses[k][j]
    frozen = {a: seal(v) for a, v in atlas.items()}
    bad = 0
    for a in cube:
        errors = sum(ask(frozen[a], j) != a[j] for j in range(p))
        assert errors <= 1
        bad += errors
    assert bad == sum(ks)
    for i, k in enumerate(ks):
        relation = 0
        nuisance = 0
        for a in cube:
            if a[i] == 0:
                row = tuple(ask(frozen[set_at(a, i, j)], i) for j in range(3))
                relation += local(row, True)[0]
            for j in range(p):
                if j != i:
                    nxt = set_at(a, j, ROT[a[j]])
                    nuisance += ask(frozen[a], i) != ask(frozen[nxt], i)
        assert relation == (2 if k else 0)
        assert nuisance == 2 * (p - 1) * k

# Coordinates in the basis 1, ω with ω^2 = -1 - ω.
TONES = ((1,0), (0,1), (-1,-1), (0,0))


def raw(h, g, row):
    pilot = tuple(g * (i == h) for i in range(10))
    return (pilot, tuple(((g*x, g*y), (g, 0)) for x, y in (TONES[j] for j in row)))


def rotate(t):
    a, b = t
    return (-b, a - b)


def conjugate(t):
    a, b = t
    return (a - b, -b)


def physical():
    observed = set()
    for h, g, row in product(range(10), (1, 2), product(range(4), repeat=3)):
        z = raw(h, g, row)
        assert z not in observed
        observed.add(z)
        pilot, pairs = z
        for i, (tone, base) in enumerate(pairs):
            for f, perm in ((rotate, ROT), (conjugate, CONJ), (lambda _: (0,0), (3,)*4)):
                expected = raw(h, g, set_at(row, i, perm[row[i]]))
                assert (pilot, set_at(pairs, i, (f(tone), base))) == expected
            assert {raw(h, g, set_at(row, i, 3))} == {
                (pilot, set_at(raw(h,g,set_at(row,i,v))[1], i, ((0,0),base))) for v in range(3)}
    assert len(observed) == 1280
    return len(observed)


def seal_physical(z, odd):
    # The row is produced without seeing which question will be asked.
    pilot, pairs = z
    g = max(pilot)
    h = pilot.index(g)
    phases = tuple(TONES.index((x // g, y // g)) for (x,y), _ in pairs)
    if g == 1 or BOTTOM in phases or h < 6:
        return seal(phases)
    a, b = divmod(h-6, 2)
    u = (a, b, a ^ b ^ odd)
    return seal(tuple((phases[i] + u[i]) % 3 for i in range(3)))


def catalogue(odd):
    s = tuple(product((1, 2), product(range(4), repeat=3)))
    seals = {(h, g, a): seal_physical(raw(h, g, a), odd)
             for h in range(10) for g, a in s}
    assert len(set(seals.values())) == 64
    assert set(seals[h,1,a] for h, _, a in seals) == set(range(64))
    def answer(h, g, a, i):
        return ask(seals[h,g,a], i)
    # Entire trajectories at each fixed chart code, pooled over parent h.
    cols = [[bytes(answer(h, g, a, i) for g, a in s) for i in range(3)] for h in range(10)]
    projected = [Counter(tuple(t[i] for i in pair) for t in cols)
                 for k in (1,2) for pair in combinations(range(3),k)]
    single = [0] * 3
    paired = [0] * 3
    triple = none = count = 0
    erased = searched = 0
    types = Counter()
    for h in range(10):
        for g, a in s:
            y = tuple(answer(h, g, a, i) for i in range(3))
            assert (g == 2 and BOTTOM not in a) or y == a
            assert all((a[i] == BOTTOM) == (y[i] == BOTTOM) for i in range(3))
            erased += a.count(BOTTOM)
            searched += 3 - a.count(BOTTOM)
            if g != 2 or BOTTOM in a:
                continue
            count += 1
            hits = tuple(y[i] == a[i] for i in range(3))
            triple += all(hits)
            none += not any(hits)
            for i in range(3):
                single[i] += hits[i]
            for r, (i, j) in enumerate(combinations(range(3), 2)):
                paired[r] += hits[i] and hits[j]
            for i in range(3):
                # Anchor N at a_i=0, all R transports, C only at 1, erasure,
                # and every off-axis R. Count full joint answers and known labels.
                tests = [('R',2,set_at(a,i,ROT[a[i]])), ('erase',2,set_at(a,i,3))]
                if a[i] == 1:
                    tests.append(('C',2,set_at(a,i,CONJ[a[i]])))
                if a[i] == 0:
                    tests.append(('N',1,a))
                tests += [('off',2,set_at(a,j,ROT[a[j]])) for j in range(3) if i != j]
                for t, gp, ap in tests:
                    yp = answer(h, gp, ap, i)
                    types[t, i, a, ap, y[i], yp] += 1
    assert count == 270 and single == [216]*3 and paired == [189]*3
    assert triple == (162 if odd else 189) and none == (27 if odd else 0)
    sums = {}
    for (t, i, a, ap, u, v), n in types.items():
        if t not in sums:
            sums[t] = [0,0,0]
        rule = {'N':u,'R':ROT[u],'off':u,'C':CONJ[u],'erase':BOTTOM}[t]
        sums[t][0] += n
        sums[t][1] += n * (rule == v)
        sums[t][2] += n * (u == a[i] and v == ap[i])
    counts = dict(single_hits=single,pair_hits=paired,triple_hits=triple,
                  triple_rate=str(Fraction(triple,count)), all_wrong=none,
                  complete_high=count, erased_asks=erased, answerable_asks=searched,
                  sealed_codes=len(set(seals.values())),
                  primitive_counts_relationpass_bothright=sums)
    return projected, types, counts


def main():
    tris = [triangle(t) for t in (False, True)]
    square = square_audit()
    skew = {}
    for p in (3,4):
        cnt = 0
        for ks in product(range(4),repeat=p):
            cross_example(p,ks)
            cnt += 1
        skew[p] = cnt
    n = physical()
    f, u, even = catalogue(0)
    g, v, odd = catalogue(1)
    assert f == g and u == v
    assert len(f) == 6 and sum(x.total() for x in f) == 60
    print(json.dumps(dict(triangle_by_B_A_bad_count=tris, square=square,
                          skew_k_vectors=skew, raw_roots_per_system=n,
                          matched_column_multisets=len(f),
                          matched_edge_histogram_cells=len(u),
                          matched_edge_events=u.total(),
                          even=even, odd=odd), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

