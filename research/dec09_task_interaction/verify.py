#!/usr/bin/env python3
"""Exact Walsh-pilot interaction invariant audit; Python standard library."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod

BIAS = [Q(-1), Q(-3,4), Q(-1,4), Q(0), Q(1,4), Q(3,4), Q(1)]
WEIGHTS = [(1,1,1), (2,1,1), (4,1,1), (0,2,3), (1,3,5),
           (3,1,5), (0,0,0), (6,6,1), (0,1,0), (1,4,3), (1,4,4)]


def pilots(m):
    n = 2**(m-1).bit_length()
    return tuple(tuple((-1)**((i&j).bit_count()) for j in range(n)) for i in range(m))


def decode_waveforms(m):
    bank = pilots(m)
    n = len(bank[0])
    truths = tuple(product((-1, 1), repeat=m))
    waves = []
    decoded = []
    for x in truths:
        shaped = tuple(sum(a*b for a,b in zip(x, chip)) for chip in zip(*bank))
        waves.append(shaped)
        recovered = tuple(sum(a*b for a,b in zip(shaped, v)) // n for v in bank)
        decoded.append(recovered)
    assert tuple(decoded) == truths and len(set(waves)) == 2**m
    return tuple(decoded)


def mass_counts(states, theta):
    d, a = theta.denominator, theta.numerator
    return [d+a*prod(x) for x in states], d*len(states)


def cylinder(states, masses, indices):
    tally = Counter()
    for x, mass in zip(states, masses):
        tally[tuple(x[j] for j in indices)] += mass
    return tally


def partitions(ids):
    if not ids:
        yield ()
        return
    i, *tail = ids
    for part in partitions(tail):
        yield ((i,),) + part
        for k in range(len(part)):
            yield part[:k] + ((i,) + part[k],) + part[k+1:]


def marginal_errors(states, counts, part):
    # First principles: separately optimize each late answer within a code cell.
    m = len(states[0])
    wr = [0]*m
    for cell in part:
        for i in range(m):
            plus = sum(counts[j] for j in cell if states[j][i] > 0)
            minus = sum(counts[j] for j in cell if states[j][i] < 0)
            wr[i] += min(plus, minus)
    return tuple(wr)


def pareto(points):
    return {x for x in points if not any(y != x and
        all(a <= b for a,b in zip(y,x)) for y in points)}


def composition(total, dim):
    if dim == 1:
        yield (total,)
        return
    for a in range(total+1):
        for xs in composition(total-a, dim-1):
            yield (a,) + xs


def deterministic_neighbor_witness(states, counts, theta, assignment_count):
    m = len(states[0])
    majority = 1 if theta >= 0 else -1
    keep = {x for x in states if prod(x) == majority}
    bad = [x for x in states if prod(x) != majority]
    assignment = [i for i,n in enumerate(assignment_count) for _ in range(n)]
    assert len(bad) == len(assignment)
    chosen = dict(zip(bad, assignment))
    wr = [0]*m
    for x,n in zip(states,counts):
        if x in keep:
            est = x
        else:
            k = chosen[x]
            est = tuple(-a if j == k else a for j,a in enumerate(x))
            assert est in keep
        for i,(a,b) in enumerate(zip(x,est)):
            wr[i] += n*(a != b)
    return tuple(wr)


def adaptive_pairs(states, masses, first, when_neg, when_pos):
    out = Counter()
    for x,p in zip(states,masses):
        v = x[first]
        j = when_neg if v < 0 else when_pos
        trace = ((first,v),) if j is None else ((first,v),(j,x[j]))
        out[trace] += p
    return out


def main():
    cylinders = neighbors = 0
    for m in range(3, 7):
        states = decode_waveforms(m)
        for theta in BIAS:
            counts, denominator = mass_counts(states, theta)
            for size in range(m):
                for axes in combinations(range(m), size):
                    actual = cylinder(states, counts, axes)
                    assert len(actual) == 2**size
                    assert set(actual.values()) == {denominator//2**size}
                    cylinders += 1
            assert sum(n*prod(x) for x,n in zip(states,counts)) == theta*denominator
            k = 2**(m-1)
            assignments = composition(k, m) if m <= 4 else [
                tuple(k if j == i else 0 for j in range(m)) for i in range(m)
            ] + [tuple(k//m + (i < k % m) for i in range(m))]
            for sizes in assignments:
                got = deterministic_neighbor_witness(states, counts, theta, sizes)
                assert got == tuple(min(counts)*n for n in sizes)
                neighbors += 1

    states = decode_waveforms(3)
    all_parts = list(partitions(list(range(8))))
    assert len(all_parts) == len({frozenset(map(frozenset,p)) for p in all_parts}) == 4140
    attempts = marginal_checks = 0
    for theta in BIAS:
        counts, denominator = mass_counts(states, theta)
        neutral, neutral_denom = mass_counts(states, Q(0))
        for first in range(3):
            options = [None] + [i for i in range(3) if i != first]
            for neg, pos in product(options, repeat=2):
                a = adaptive_pairs(states, counts, first, neg, pos)
                b = adaptive_pairs(states, neutral, first, neg, pos)
                assert {k:Q(v,denominator) for k,v in a.items()} == {
                    k:Q(v,neutral_denom) for k,v in b.items()}
                attempts += 1
        rates = [(len(p),marginal_errors(states,counts,p)) for p in all_parts]
        two_bit_set = {r for c,r in rates if c <= 4}
        simplex = {tuple(min(counts)*z for z in a) for a in composition(4,3)}
        assert pareto(two_bit_set) == simplex
        for weights in WEIGHTS:
            total = sum(weights)
            expected = [Q(total,2),
                        min(Q(total-max(weights),2),Q(total,4)),
                        (1-abs(theta))*Q(min(weights),2),Q(0)]
            for b in range(4):
                got = min(sum(a*w for a,w in zip(r,weights)) for c,r in rates if c <= 2**b)
                assert Q(got,denominator) == expected[b]
                marginal_checks += 1
        uniform = [min(sum(r) for c,r in rates if c <= 2**b) for b in range(4)]
        print(f"m=3 theta={theta}: uniform mixture rates by bits 0..3 " +
              str([str(Q(j,3*denominator)) for j in uniform]) +
              f"; exact deterministic two-bit Pareto points={len(simplex)}")
    print(f"{cylinders} complete proper-marginal tables; {attempts} adaptive transcript comparisons")
    print(f"{neighbors} deterministic neighbor-simplex witnesses, m=3..6")
    print(f"{marginal_checks} exact weighted rate checks using 4140 partitions per m=3 bias")
    print("checks passed; synthetic integer pilots only, no recordings or model calls")


if __name__ == "__main__":
    main()
