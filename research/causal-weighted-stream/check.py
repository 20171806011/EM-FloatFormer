#!/usr/bin/env python3
"""Exact checks. No imported proof machinery; no randomness or external libraries."""
from fractions import Fraction as Q
from functools import lru_cache
from collections import Counter
from itertools import accumulate, product
from math import isqrt
import json

def width2(p, widths, lattice=False):
    a = 0
    d = 0
    for q, w in zip(p, widths):
        a += q
        d = a if w == 1 else min(d+q, (a+d)//2 if lattice else Q(a+d,2))
    return d

# Each mask stores exactly the reachable integer sums of a label; masks
# are not convexified. Only exchange of the two label names is quotiented.
stats = Counter()
@lru_cache(None)
def all_tables(p, widths):
    if not p:
        return frozenset({(1,)})
    out = set()
    for family in all_tables(p[:-1], widths[:-1]):
        rows = [mask << z for mask in family for z in range(p[-1]+1)]
        for mapping in product(range(widths[-1]), repeat=len(rows)-1):
            dst = [rows[0], 0]
            for row, label in zip(rows[1:],mapping):
                dst[label] |= row
            out.add(tuple(sorted(x for x in dst if x)))
            stats['update_tables_mod_label_swap'] += 1
    return frozenset(out)

def diameter(mask):
    return mask.bit_length() - (mask & -mask).bit_length()

def check_lattice():
    for n in range(1,5):
        for p in product(range(3), repeat=n):
            for widths in product((1,2), repeat=n):
                tables = all_tables(p,widths)
                true = min(max(diameter(x) for x in f) for f in tables)
                got = width2(p,widths,lattice=True)
                assert true == got, (p,widths,true,got)
                real = width2(p,widths)
                assert 0 <= real-true <= n
                stats['grid_instances'] += 1
                stats['distinct_support_families'] += len(tables)
    assert width2([1], [2], True) == 0 < width2([1], [2])
    # A zero-increment cut may force a lossy rewrite.
    assert width2([1,0],[2,1]) == 1

def union_certificate(p, widths):
    # Sort by left endpoint, independently of clock order.
    a = tuple(accumulate(p))
    segments = [(v-Q(v,w),v,i) for i,(v,w) in enumerate(zip(a,widths))]
    groups = []
    for l,r,i in sorted(segments):
        if not groups or groups[-1][1] < l:
            groups.append([l,r,[i]])
        else:
            groups[-1][1] = max(r,groups[-1][1])
            groups[-1][2].append(i)
    U = sum(r-l for l,r,_ in groups)
    cost = 0
    cursor = 0
    for l,r,inds in groups:
        i = min(inds)
        j = max(inds)
        assert i == cursor and sorted(inds) == list(range(i,j+1))
        cursor = j+1
        k = min(widths[t] for t in inds)
        inc = Q(a[i],2*k) + Q(a[j]-a[i],2)
        assert inc <= r-l
        cost += inc
    assert cost <= U and cursor == len(a)
    # Compute both longest paths, including harmonic certificate strengthened
    # by endpoint-only block relaxations.
    d = [Q(0)]
    h = [Q(0)]
    for t, (v,w) in enumerate(zip(a,widths),1):
        opts = []
        weighted = []
        for i in range(t):
            q = v - (a[i-1] if i else 0)
            opts.append(d[i]+min(q,Q(v,w)))
            weighted.append(h[i]+(Q(q*v,v+(w-1)*q) if q else 0))
        d.append(max(opts))
        h.append(max(weighted))
    assert d[-1] == U
    assert U/8 <= h[-1]/4 <= cost
    if max(widths) <= 2:
        e = Q(width2(p,widths),2)
        assert h[-1]/4 <= e <= cost
        stats['variable_compared_to_exact_real'] += 1
    if len(set(widths)) == 1:
        F = sum(min(v,Q(b,widths[0])) for v,b in zip(p,a))
        assert U == F
        if widths[0] <= 2:
            assert e <= F/2
    stats['union_and_block_instances'] += 1
    stats['components'] += len(groups)

def F(p,w):
    return sum(min(q,Q(a,w)) for q,a in zip(p,accumulate(p)))

def check_order():
    for w in range(1,513):
        n = isqrt(w)
        hi = [w]+[1]*n
        lo = hi[::-1]
        assert F(hi,w) == n+1
        assert F(lo,w) == min(w,1+Q(n,w))+Q(n*(n+1),2*w)
        assert 1 <= F(lo,w) <= 3
        stats['permutation_instances'] += 1
    for L in range(1,121):
        e = Q(1,2**L)
        for t in range(1,12):
            p = [Q(1,2**(2**i-1)) for i in range(t)]
            k = min(t,(L+1).bit_length())
            assert k == sum(q >= e for q in p)
            w1 = int(4*k/e)
            w2 = int(2/e)
            assert F(p,w1)/2 <= e and F(p[::-1],w2)/2 <= e
            if k >= 2:
                assert F(p,w1) >= Q(k,w1)
            stats['dyadic_precision_horizon_cases'] += 1

def main():
    assert __debug__, 'Use normal Python, without -O.'
    check_lattice()
    for n in range(1,5):
        for p in product((0,1,3),repeat=n):
            for w in product((1,2,4,9),repeat=n):
                union_certificate(p,w)
    check_order()
    out = dict(stats)
    out['continuous_two_label_errors'] = {
        'weights_1_1': str(width2((1,1),(2,2))/2),
        'weights_1_half': str(width2((1,Q(1,2)),(2,2))/2),
        'weights_half_1': str(width2((Q(1,2),1),(2,2))/2),
    }
    print(json.dumps(out, indent=2, sort_keys=True))
if __name__ == '__main__':
    main()
