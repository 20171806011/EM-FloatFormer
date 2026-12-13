"""Exact finite cross-checks using only the Python standard library.

A. Independent backwards physical solver. One bit per full physical board;
   one table per *realized* descendant support summary. No charge formula
   is used inside the solver. Signals precede writes.
B. Exact continuous one-symbol water filling over every row partition.
C. Independent four-leaf continuous optimizer via rational dual vertices.
D. Direct trajectory replay for a uniform binary family.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
import json
from math import comb, gcd

if not __debug__:
    raise RuntimeError("Python assertions disabled")


def rich(p, r, soft):
    if r < 2:
        return r
    return r + max(0, p - (1 if soft and p < r else 2))


def physical(p, tail, A):
    addresses = [A**i for i, b in enumerate(tail, 1) for _ in range(b)]
    r = len(addresses)
    best, count = r, 0
    for k in range(2, r+1, 2):
        count += addresses[-k]
        best = max(best, r-k+min(p, count))
    return best


def pulse(G, p, r, A, soft):
    """Can all r+G rows vary with a single remaining A-symbol receipt?"""
    if A < 3:
        return False
    q, t = divmod(G, A-2)
    charge = 2*(q+int(t != 0))
    return (p >= G+charge and r >= charge) or (
        soft and 1 <= t and 2*t+2 <= A and p == G+2*q+1 and r >= 2*q+t+2)


def two(G, p, r, b, soft):
    """Two binary receipts; b of r slots are on the last receipt."""
    odd = G % 2
    return (p >= 2*G+odd and b >= G+odd) or (
        soft and odd and p == 2*G and b >= G+1 and r >= G+2)


def board_oracle(d):
    # Each row has two physical bits. 00 and 11 remain distinct.
    bits = 2*d
    count = 1 << bits
    universe = (1 << count)-1
    shifts = []
    for j in range(bits):
        h = 1 << j
        mask = universe // ((1 << h)+1)
        assert mask.bit_count() == count//2
        shifts.append((h, mask))

    @lru_cache(maxsize=4000)
    def expand(mask, b):
        if not b or not mask or mask == universe:
            return mask
        m = expand(mask, b-1)
        x = m
        for h, low in shifts:
            x |= ((m & low) << h) | ((m >> h) & low)
        return x

    if d <= 3:
        for u in range(count):
            for b in range(4):
                assert expand(1 << u, b) == sum(1 << v for v in range(count)
                                                if (u ^ v).bit_count() <= b)
    # Two-bit OR of all descendant targets: 01,10 certain; 11 variable.
    targets = [sum(v << (2*i) for i, v in enumerate(row))
               for row in product((1, 2), repeat=d)]
    leaf = {t: 1 << t for t in targets}

    def merge(table, b, A):
        # For each possible symbol we first select its own new board.
        # Only then must all the children agree on ONE old board.
        child = {s: expand(m, b) for s, m in table.items()}
        result = child
        for _ in range(A-1):
            out = {}
            for x, u in result.items():
                for y, v in child.items():
                    common = u & v
                    if common:
                        k = x | y
                        out[k] = out.get(k, 0) | common
            result = out
        return result

    def possible(table, p):
        return bool(table.get(count-1, 0) & expand(1, p))

    return leaf, merge, possible


def all_profiles():
    cases = states = yes = 0
    subset = Counter()
    domains = []
    for d, h in ((1, 5), (2, 5), (3, 5), (4, 4), (5, 3), (6, 2)):
        leaf, merge, possible = board_oracle(d)
        domains.append([d, h])
        for A in (2, 3, 4):
            layer = {(): leaf}
            for depth in range(h+1):
                next_layer = {}
                for tail, table in layer.items():
                    states += 1
                    r = sum(tail)
                    for p in range(d+2):
                        observed = possible(table, p)
                        predicted = d <= physical(p, tail, A)
                        assert observed == predicted, (A, d, p, tail, predicted, observed)
                        if d > r and depth == 1:
                            assert observed == pulse(d-r, p, r, A, False)
                            subset['one_symbol_positive_tests'] += 1
                        if d > r and depth == 2 and A == 2:
                            assert observed == two(d-r, p, r, tail[-1], False)
                            subset['two_binary_positive_tests'] += 1
                        cases += 1
                        yes += observed
                    if depth < h:
                        for b in range(4):
                            next_layer[(b,)+tail] = merge(table, b, A)
                layer = next_layer
    return dict(row_depth_max=domains, alphabets=[2, 3, 4], slots=[0, 1, 2, 3],
                prefix_p='0..d+1', profiles=states, decisions=cases, yes=yes, **subset)


def partitions(n, bound=None):
    if n == 0:
        yield ()
        return
    for k in range(1, min(n, bound or n)+1):
        for z in partitions(n-k, k):
            yield (k,)+z


def water(sizes, M):
    # Exact minimum of max load, with total load M and box caps sizes.
    for i, n in enumerate(reversed(sizes)):
        if M <= (len(sizes)-i)*n:
            return Q(M, len(sizes)-i)
        M -= n
    raise AssertionError


def single_exact():
    records = decisions = rich_tests = gaps = 0
    for d in range(1, 23):
        # For each number of nonempty adverse classes, store optimal margins
        # over all partitions into that many classes and all masses <= p.
        best = [[[0]*(d+1) for _ in range(2)] for _ in range(d+1)]
        for part in partitions(d):
            records += 1
            for M in range(d+1):
                level = water(part, M)
                scores = (M-2*((level.numerator+level.denominator-1)//level.denominator),
                          int((M-2*level)//1))
                for soft, score in enumerate(scores):
                    row = best[len(part)][soft]
                    row[M] = max(row[M], score)
        for a in range(1, d+1):
            for soft in (0, 1):
                y = best[a][soft]
                for p in range(d+1):
                    y[p] = max(y[p], best[a-1][soft][p], y[max(0, p-1)])
        for A in range(2, max(2, d)+1):
            for p in range(d+3):
                h, f = [z[min(p, d)] for z in best[min(A, d)]]
                assert h <= f <= h+1
                for r in range(d+1):
                    for soft, margin in enumerate((h, f)):
                        observed = d-r <= margin
                        expected = d <= r or pulse(d-r, p, r, A, soft)
                        assert observed == expected, (d, A, p, r, soft, margin)
                        if A >= d:
                            assert observed == (d <= rich(p, r, soft))
                            rich_tests += 1
                        decisions += 1
                    gaps += h < d-r <= f
    return dict(max_rows=22, partitions=records, decisions=decisions,
                rich_tests=rich_tests, strict_soft_gains=gaps)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def det3(M):
    (a, b, c), (d, e, f), (g, h, i) = M
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)


def ray(triple):
    # Null direction of three hyperplanes in four leaf weights.
    v = [(-1)**i*det3([r[:i]+r[i+1:] for r in triple]) for i in range(4)]
    if max(v) <= 0:
        v = [-x for x in v]
    if min(v) < 0 or max(v) == 0:
        return None
    k = gcd(*v)
    return tuple(x//k for x in v)


def dual_vertices(rows, cones):
    planes = {tuple(int(i == j) for i in range(4)) for j in range(4)}
    planes.update(rows)
    for x, y in combinations(rows, 2):
        for s in (-1, 1):
            planes.add(tuple((a+s*b)//2 for a, b in zip(x, y)))
    vertices = {ray(t) for t in combinations(sorted(planes), 3)} - {None}
    # On every chamber the sum of the p largest absolute products is linear.
    # The cone columns are signed copies of a subset of the full rows.
    raw = sorted({(sum(v), tuple(abs(dot(r, v)) for r in rows)) for v in vertices})
    folded = sorted({(sum(v), tuple(max(0, dot(r, v)) for r in cones)) for v in vertices})
    return raw, folded


def scores_at_depth_two(d, rows, vertices):
    # best[b][p] = greatest integer guaranteed score with p old slots,
    # over all four-leaf matrices whose paired distances permit b.
    best = [[-1]*(d+1) for _ in range(d+1)]
    records = 0
    for hist in combinations_with_replacement(range(len(rows)), d):
        b = max(sum(rows[i][a] != rows[i][a+1] for i in hist) for a in (0, 2))
        scores = [0]+[d]*d
        for den, coeff in vertices:
            vals = sorted((coeff[i] for i in hist), reverse=True)
            total = 0
            for p, x in enumerate(vals, 1):
                total += x
                scores[p] = min(scores[p], total//den)
        y = best[b]
        for p in range(d+1):
            y[p] = max(y[p], scores[p])
        records += 1
    for b in range(1, d+1):
        for p in range(d+1):
            best[b][p] = max(best[b][p], best[b-1][p])
    return best, records


def binary_continuous():
    # Up to global sign there are 7 nonconstant four-leaf patterns.
    rows = [(1,)+x for x in product((-1, 1), repeat=3) if x != (1, 1, 1)]
    # Separately require each negative set to be ONE proper prefix subtree
    # and the initial coordinate to be nonnegative.
    cones = [tuple(-1 if i in node else 1 for i in range(4))
             for node in ((0, 1), (2, 3), (0,), (1,), (2,), (3,))]
    vertices, signed = dual_vertices(rows, cones)
    records = folded = cases = exceptions = 0
    for d in range(1, 10):
        best, size = scores_at_depth_two(d, rows, vertices)
        other, size2 = scores_at_depth_two(d, cones, signed)
        records += size
        folded += size2
        assert best == other, (d, best, other)
        for b in range(d+1):
            for p in range(d+1):
                for r in range(b, d):
                    G = d-r
                    observed = best[b][p] >= G
                    assert observed == two(G, p, r, b, True), (d, p, r, b, best[b][p])
                    assert two(G, p, r, b, False) == (d <= physical(p, (r-b, b), 2))
                    exceptions += observed and not two(G, p, r, b, False)
                    cases += 1
    assert records == comb(16, 7)-1
    assert folded == comb(15, 6)-1
    return dict(max_rows=9, rational_dual_profiles=len(vertices),
                cone_dual_profiles=len(signed), cone_histograms=folded,
                four_leaf_histograms=records, positive_tests=cases,
                strict_soft_gains=exceptions)


def uniform():
    examples = []
    for r in range(2, 13):
        p = 2**(r-1)
        d = p+r-2
        full = (1 << p)-1
        active_pos = active_neg = 0
        common = {}
        for index in range(p):
            x = full
            for i in range(1, r+1):
                prefix = index >> max(0, r-1-i)
                old = x
                if i <= r-2:
                    x |= 1 << (p+2*(i-1)+(prefix & 1))
                elif i == r-1:
                    x ^= 1 << index
                else:
                    x |= 1 << (p+2*(r-2)+index)
                assert (old ^ x).bit_count() == 1
                assert common.setdefault((i, prefix), x) == x
            assert x.bit_count() == d
            pos = x & full
            neg = x >> (p+2*(r-2))
            for j in range(r-2):
                pair = 3 & (x >> (p+2*j))
                assert pair in (1, 2)
                if pair == 1:
                    neg |= 1 << (p+j)
                else:
                    pos |= 1 << (p+j)
            assert pos & neg == 0 and (pos | neg).bit_count() == d
            active_pos |= pos
            active_neg |= neg
        assert (active_pos & active_neg).bit_count() == d
        assert physical(p, (1,)*r, 2) == rich(p, r, False) == d
        examples.append([p, r, d])
    return dict(binary_unit_profiles_p_r_width=examples, trajectories=sum(e[0] for e in examples))


if __name__ == '__main__':
    print(json.dumps(dict(physical_oracle=all_profiles(), one_receipt=single_exact(),
                          binary_two=binary_continuous(), unit=uniform()),
                     indent=2, sort_keys=True))
