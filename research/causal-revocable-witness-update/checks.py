"""Integer-only replay independent of Lean. No third-party libraries."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import comb
import json

if not __debug__:
    raise RuntimeError("Python assertions disabled")


def distance(a, b):
    return (a ^ b).bit_count()


def domination():
    # Exhaust all six-sets on physical five-bit strings. Smaller covers
    # would extend to a six-set. Separately verify that seven suffice.
    balls = [sum(1 << v for v in range(32) if distance(v, u) <= 1)
             for u in range(32)]
    histogram = Counter()
    for a, b, c, d, e, f in combinations(balls, 6):
        covered = (a | b | c | d | e | f).bit_count()
        histogram[covered] += 1
    assert sum(histogram.values()) == comb(32, 6)
    assert max(histogram) < 32
    seven = next((0,) + S for S in combinations(range(1, 32), 6)
                 if all(any(distance(x, c) <= 1 for c in (0,) + S) for x in range(32)))
    assert len(set(seven)) == 7
    # Independent parity-side test in actual Q5, without normalizing by translation.
    sides = [[u for u in range(32) if u.bit_count() % 2 == p] for p in range(2)]
    holes = Counter()
    for A in combinations(sides[0], 3):
        B = [v for v in sides[1] if all(distance(v, a) > 1 for a in A)]
        holes[len(B)] += 1
        assert len(B) >= 3
        if len(B) == 3:
            assert any(x not in A and all(distance(x, b) > 1 for b in B) for x in sides[0])
    return dict(six_sets=sum(histogram.values()), maximum_covered=max(histogram),
                seven_centers=seven, even_triples_holes=dict(holes))


def archive(theta, a, m=4):
    # Each ordinary group has two raw addresses, followed by one reserve address.
    rows = [theta if ((a >> i) & 1) == loc else None
            for i in range(m) for loc in (0, 1)]
    return tuple(rows + [theta])


def recover(A):
    theta = A[-1]
    rails = sum((A[2*i+1] is not None) << i for i in range(len(A)//2))
    return theta, rails


def audit(A, event, report):
    value, regular, slot = report
    m = len(A)//2
    if A[slot] != value:
        return False
    if event is None:
        return regular == 1
    return event == slot//2 and regular == int(event < m)


def all_reports():
    rows = [archive(theta, a) for theta in range(2) for a in range(16)]
    assert len(set(rows)) == 32
    outputs = tuple(product(range(2), range(2), range(9)))
    signatures, post, verdicts = {}, set(), 0
    for A in rows:
        assert sum(audit(A, None, z) for z in outputs) == 5
        required = []
        for j in range(5):
            valid = [z for z in outputs if audit(A, j, z)]
            assert len(valid) == 1
            post.add(valid[0])
            required.append(valid[0])
            verdicts += len(outputs)
        signatures[A] = required
    assert len(post) == 18
    pairs = 0
    for a, b in combinations(rows, 2):
        assert signatures[a] != signatures[b]
        pairs += 1
    return dict(archives=len(rows), pre_report_tests=len(rows)*len(outputs),
                post_report_tests=verdicts, distinct_forced_reports=len(post),
                distinguishable_pairs=pairs)


# Route numbers are physical addresses, 2*i + rail for ordinary group i.
ROUTE = (0, 0, 2, 2, 4, 4, 6, 7, 6, 7, 5, 5, 3, 3, 1, 1)
CENTER = (0, 6, 4, 12, 2, 10, 8, 14, 1, 7, 5, 13, 3, 11, 9, 15)


def reachable(c, good, n, h):
    return [u for u in range(1 << n) if distance(c, u) <= h and good(u)]


def independent_matching():
    # Fit the supplied end routing independently: no update table and no
    # prescribed encoder. A vertex qualifies only if it is legal at time
    # zero and all four ordinary responses are reachable in one flip.
    allowed = []
    for a in range(16):
        A = archive(0, a)
        valid = []
        for c in range(16):
            if not audit(A, None, (0, 1, ROUTE[c])):
                continue
            if all(reachable(c, lambda u: audit(A, j, (0, 1, ROUTE[u])), 4, 1)
                   for j in range(4)):
                valid.append(c)
        assert CENTER[a] in valid
        allowed.append(valid)

    @lru_cache(None)
    def count(used):
        if used.bit_count() == 16:
            return 1
        return sum(count(used | 1 << u) for u in allowed[used.bit_count()]
                   if not (used >> u) & 1)

    total = count(0)
    assert total > 0 and sorted(CENTER) == list(range(16))
    return dict(permitted_centers_per_archive=[len(s) for s in allowed],
                admissible_permutations=total)


def init(A):
    theta, a = recover(A)
    return (theta << 4) | CENTER[a]


def read(u, h, old=False):
    c, theta = u & 15, (u >> 4) & 1
    use_reserve = (u >> 5 == 1) if h == 1 else (c in (0, 15) and not old)
    return (theta, int(not use_reserve), 8 if use_reserve else ROUTE[c])


def step(u, j, h):
    # An updater sees the current state and the event only. Find the
    # ordinary target by searching the radius-one table; ties prefer stay.
    c = u & 15
    if j == 4:
        if h == 1:
            return u | 32
        return (u & 16) | (0 if distance(c, 0) <= 2 else 15)
    a = CENTER.index(c)
    slot = 2*j + ((a >> j) & 1)
    w = min(reachable(c, lambda v: ROUTE[v] == slot, 4, 1),
            key=lambda v: (distance(c, v), v))
    if h == 2:
        w = {0: 1, 15: 14}.get(w, w)
    return (u & 16) | w


def replay(h):
    edits = Counter()
    outputs, calls, old_pointer = set(), 0, 0
    for theta, a in product(range(2), range(16)):
        A = archive(theta, a)
        u = init(A)
        assert audit(A, None, read(u, h, old=True))
        y, _, addr = read(u, h)
        assert y == theta == A[addr]
        old_pointer += 1
        for j in range(5):
            v = step(u, j, h)
            assert 0 <= v < (1 << (7-h))
            assert distance(u, v) <= h
            after = read(v, h)
            assert audit(A, j, after) and after[0] == theta
            assert A == archive(theta, a)
            edits[distance(u, v)] += 1
            outputs.add(after)
            calls += 1
    assert len(outputs) == 18
    return dict(bits=7-h, transitions=calls, flip_counts=dict(edits),
                same_reader_old_addresses=old_pointer)


def smaller(m):
    # For 1..3 ordinary groups, explicit witnesses matching the larger of
    # the two information cuts. A different initial/terminal reader is allowed.
    route, centers = {
        1: ((0, 1, 2, 2), (0, 1)),
        2: ((0, 2, 3, 1, 4, 4, 4, 4), (0, 1, 2, 3)),
        3: ((6, 0, 2, 4, 5, 3, 1, 6), (3, 2, 1, 7, 0, 6, 5, 4))
    }[m]
    assert len(set(centers)) == 1 << m
    low = len(route).bit_length()-1
    post = 2*(2*m+1)
    bits = 1+low
    assert 1 << low == len(route)
    assert bits == max(m+1, (post-1).bit_length())
    paths = 0
    for theta, a in product(range(2), range(1 << m)):
        A = archive(theta, a, m)
        u = (theta << low) | centers[a]
        assert audit(A, None, (theta, 1, route[centers[a]]))
        for j in range(m+1):
            def good(v):
                s = route[v & ((1 << low)-1)]
                return audit(A, j, (v >> low, int(s < 2*m), s))
            assert reachable(u, good, bits, 1)
            paths += 1
    return dict(ordinary_groups=m, installed_bits=bits, paths=paths)


print(json.dumps(dict(domination=domination(), audit=all_reports(),
                      matching=independent_matching(), constructions=[replay(1), replay(2)],
                      smaller=[smaller(m) for m in range(1, 4)]), indent=2, sort_keys=True))
