"""Exact arithmetic and independent finite cross-checks for the flush model."""
from functools import cache
from itertools import combinations
from math import comb
import json
from physical import masks, inspect, solve


def submasks(mask):
    a = mask
    while True:
        yield a
        if not a:
            return
        a = (a - 1) & mask


@cache
def hit(worlds, d):
    """Direct selection of d-sets. No graph bound or signature formula."""
    if not worlds:
        return 0
    S = worlds[0]
    return 1 + min(hit(tuple(B for B in worlds if D & ~B), d)
                   for D in submasks(S) if D.bit_count() == d)


@cache
def price(n, s, d):
    if s > n:
        return 0
    if not d:
        return 1
    if d == 1:
        return n - s + 1
    if d == 2:
        small, extra = divmod(n, s - 1)
        return (s-1-extra)*comb(small, 2) + extra*comb(small+1, 2)
    if d == s:
        return comb(n, s)
    assert n <= 6
    return hit(tuple(masks(n, s)), d)


def cost(k, s, d, q):
    return sum(comb(q,t)*price(k-q,s-t,max(0,d-t))
               for t in range(min(q,s)+1))


def physical_grid():
    cases = impossible = cells = states = 0
    discounts = absorbed = 0
    for k in range(7):
        for s in range(k+1):
            for r in range(s+2):
                d = max(0, s-r)
                for q in range(k+1):
                    need = cost(k,s,d,q)
                    assert (need == cost(k,s,0,q)) == (
                        s == k or r >= s or k-q <= r+1)
                    assert (need < comb(k,s)) == (
                        0 < s < k and r > 0 and k-q >= 2)
                    discounts += need < comb(k,s)
                    absorbed += need == cost(k,s,0,q)
                    for l in sorted({max(0,d-1),d,d+1,s}):
                        expected = need if l >= d else None
                        actual, n, z = solve(k,s,r,l,range(q))
                        assert actual == expected, (k,s,r,l,q,expected,actual)
                        cases += 1
                        impossible += actual is None
                        states += n
                        cells += z
    return dict(cases=cases, infeasible=impossible, dp_states=states,
                summed_distinct_groups=cells, discount_cases=discounts,
                absorption_cases=absorbed)


@cache
def literal_actions(k, B, r, l, Q):
    # Every possible physical early / late pair. This is a table for
    # one world, *not* an enumeration of minimum hitting families.
    tape = tuple((j,(B >> j) & 1) for j in range(k) if Q & (1 << j))
    controllers = set()
    for E in range(1 << k):
        if E.bit_count() > r or E & ~B:
            continue
        for A in range(1 << k):
            if A.bit_count() <= l and not A & E and A | E == B:
                controllers.add((tape,A))
    return frozenset(controllers)


def restricted_supports():
    cases = families = discounts = 0
    for k in range(5):
        for s in range(k+1):
            layer = masks(k,s)
            for qmask in range(1 << k):
                for d in range(s+1):
                    data = [literal_actions(k,B,s-d,d,qmask) for B in layer]

                    @cache
                    def common(mask):
                        low = mask & -mask
                        x = data[low.bit_length()-1]
                        return x if mask == low else x & common(mask ^ low)

                    @cache
                    def partitions(mask):
                        if not mask:
                            return 0
                        low = mask & -mask
                        return 1 + min(partitions(mask ^ part) for part in submasks(mask)
                                       if part & low and common(part))

                    for mask in range(1,1 << len(layer)):
                        block = [B for i,B in enumerate(layer) if mask >> i & 1]
                        got = partitions(mask)
                        predicted = sum(hit(tuple(B for B in block if B & qmask == R), d)
                                        for R in submasks(qmask))
                        assert got == predicted, (k,s,d,block,qmask,got,predicted)
                        joint = any((B & qmask) == (C & qmask) and
                                    (B & C).bit_count() >= d
                                    for B,C in combinations(block,2))
                        assert (got < len(block)) == joint
                        discounts += joint
                        cases += 1
                        families += qmask == d == 0
                    common.cache_clear()
                    partitions.cache_clear()
    return dict(cases=cases, nonempty_families=families,
                pair_sharing_cases=discounts)


def encode(k, s, d, q, B):
    """Concrete read, early payment and saved tag for debt <= 2."""
    board = inspect(k,B)
    pattern = B & ((1 << q) - 1)
    known = [j for j in range(q) if B >> j & 1]
    unasked_lit = [j for j in range(q,k) if B >> j & 1]
    debt = known[:d]
    missing = d - len(debt)
    if missing == 1:
        debt += unasked_lit[:1]
    elif missing == 2:
        # Balanced residue classes on the unqueried positions.
        a,b = next((a,b) for a,b in combinations(unasked_lit,2)
                   if (a-b) % (len(unasked_lit)-1) == 0)
        debt = [a,b]
    due = sum(1 << j for j in debt)
    assert len(debt) == due.bit_count() == d and not due & ~B
    early = B ^ due
    assert early.bit_count() == s-d and not early & board
    return board | early, (pattern,due)


def decoder(tag, j):
    """No board or old receipts."""
    pattern,due = tag
    return (0 if j is None else (pattern >> j) & 1),due


def exercise(k, s, d, q, worlds):
    tags = set()
    paths = branches = 0
    for B in worlds:
        after,tag = encode(k,s,d,q,B)
        tags.add(tag)
        for j in [None, *range(q)]:
            bit,A = decoder(tag,j)
            assert bit == (0 if j is None else (B >> j) & 1)
            assert A.bit_count() == d and not after & A and after | A == B
            branches += 1
        paths += 1
    return paths,branches,len(tags)


def realization():
    cases = paths = branches = 0
    for k in range(12):
        for s in range(k+1):
            worlds = masks(k,s)
            for d in range(min(s,2)+1):
                for q in range(k+1):
                    n,b,h = exercise(k,s,d,q,worlds)
                    assert h == cost(k,s,d,q)
                    paths += n
                    branches += b
                    cases += 1
    return dict(cases=cases, input_runs=paths, branches_including_none=branches)


def ranks(cs):
    money = rank = 0
    out = [0]
    for c in reversed(cs):
        money += c
        rank = min(money,rank+1)
        out.append(rank)
    return out[::-1]


def scale():
    checks = 0
    for m in range(3,121):
        assert m+3 == cost(2*m,m,2,0)
        assert 2*m+2 == cost(2*m,m,2,1)
        assert 2**m <= comb(2*m,m)
        assert ranks([0]*(2*m-1)+[m-2,2]) == ranks([0]*(2*m)+[m])
        for q in range(2*m+1):
            value = cost(2*m,m,2,q)
            if 2 <= q <= m:
                assert value == 2**q + (m-q) + q*(m-q+1)
            assert (value == cost(2*m,m,0,q)) == (q >= m+1)
            checks += 1
    # No enumeration of the 100-site layer. Force each of the 53 pair
    # labels on a test board by taking one member of every other class.
    classes = [list(range(i,100,49)) for i in range(49)]
    Bs = [sum(1 << i for i in [a,b]+[y[0] for y in classes if y != x])
          for x in classes for a,b in combinations(x,2)]
    assert len(Bs) == 53 and all(B.bit_count() == 50 for B in Bs)
    assert exercise(100,50,2,0,Bs) == (53,53,53)
    large = [cost(100,50,2,q) for q in range(3)] + [comb(100,50)]
    assert large == [53,102,150,100891344545564193334812497256]
    return dict(center_q_cases=checks, constructed_large_boards=len(Bs),
                hundred_labels=large, hundred_bits=[(a-1).bit_length() for a in large])


if __name__ == '__main__':
    results = dict(physical_grid=physical_grid(), restricted=restricted_supports(),
                   construction=realization(), scale=scale())
    print(json.dumps(results,sort_keys=True,indent=2))
