#!/usr/bin/env python3
"""Exact synthetic audit. No inputs, network calls, packages or random numbers."""
from fractions import Fraction
from functools import cache
from math import comb
import json


def subset(i, j):
    return (i & j) == i


def closure(n, t, w):
    """No envelope formulas here. Propagate actual audited labels on the 2n-cube."""
    length = 1 << (2*n)
    mask = (1 << n) - 1
    true = bytearray(length)
    false = bytearray(length)
    for z in range(length):
        x, y = z & mask, z >> n
        if (x ^ y).bit_count() <= w:
            (true if x.bit_count() >= t else false)[z] = 1
    for i in range(2*n):
        bit = 1 << i
        for z in range(length):
            if z & bit:
                true[z] |= true[z ^ bit]
                false[z ^ bit] |= false[z]
    return true, false


def all_readers(n, t, true, false):
    """Count and optimize over ALL monotone completions on the full cube.
    Branching at a point fixes the upper set to 1 OR the lower set to 0.
    Memoization is only over unresolved vertices. Used through n=3."""
    cube = range(1 << (2*n))
    mask = (1 << n)-1
    down = [sum(1 << j for j in cube if subset(j, z)) for z in cube]
    up = [sum(1 << j for j in cube if subset(z, j)) for z in cube]
    free = sum(1 << z for z in cube if not (true[z] or false[z]))
    pos = sum(1 << z for z in cube if (z & mask).bit_count() >= t)

    @cache
    def recur(rem):
        if not rem:
            return 1, 0
        pivot = (rem & -rem).bit_length() - 1
        a, b = down[pivot] & rem, up[pivot] & rem
        c0, e0 = recur(rem ^ a)
        c1, e1 = recur(rem ^ b)
        return c0 + c1, max(e0 + (pos & a).bit_count(),
                            e1 + (~pos & b).bit_count())

    return recur(free)


def matching(left, right):
    """Unit-weight bipartite matching, independent of the proposed reader."""
    edges = {x: [z for z in right if subset(x, z)] for x in left}
    owner = {}

    def augment(x, seen):
        for z in edges[x]:
            if z not in seen:
                seen.add(z)
                if z not in owner or augment(owner[z], seen):
                    owner[z] = x
                    return True
        return False

    return sum(augment(x, set()) for x in left)


def fiber_count(n, m, w):
    """Closed form for the count of wrong X for each minority size m of Y."""
    t = (n+1)//2
    return sum(comb(m, a)*sum(comb(n-m, j) for j in range(t-a, n-m+1))
               for a in range(min(m+1, t-w)))


def fair_risk(n, w):
    # Use complement symmetry. x and y are independent fair n-bit strings.
    assert n % 2
    return Fraction(2*sum(comb(n, m)*fiber_count(n, m, w)
                          for m in range((n+1)//2)), 4**n)


def correlated_example(n, w):
    """X fair; Y flips each X bit independently with probability 1/10.
    Two achievable risks, not a claim of optimality in the correlated law."""
    t = (n+1)//2
    miss_lower, miss_clip = 0, 0
    for size_x in range(t, n+1):
        for a in range(t-w):  # common ones
            for c in range(n-size_x+1):  # Y-only ones
                mass = (comb(n, size_x)*comb(size_x, a)*comb(n-size_x, c)
                        * 9**(a+n-size_x-c))
                miss_lower += mass
                if a+c < t:
                    miss_clip += mass
    lo, clip = Fraction(miss_lower, 20**n), Fraction(2*miss_clip, 20**n)
    assert lo > clip
    return dict(n=n, w=w, flip_rate="1/10", lower_reader=str(lo),
                clipped_reader=str(clip))


def audit():
    counts = {"width_instances": 0, "packet_checks": 0,
              "boundary_set_checks": 0, "matching_fibers": 0,
              "global_all_reader_instances": 0}
    examples, enumeration = {}, {}
    for n in (1, 2, 3, 4, 5, 7):
        rows = range(1 << n)
        cube = range(1 << (2*n))
        mask = (1 << n)-1
        for t in (range(1, n+1) if n < 7 else [4]):
            maj = 2*t == n+1
            label = [int((z & mask).bit_count() >= t) for z in cube]
            boundary = []
            for z in cube:
                # Detect boundary by trying to toggle just this one answer.
                if all(label[z ^ (1 << j)] == label[z] ^ 1
                       for j in range(2*n) if ((z >> j) & 1) == label[z]):
                    boundary.append(z)
            sizes = [((z & mask) ^ (z >> n)).bit_count() for z in boundary]
            assert len(sizes) == comb(n+1, t)
            assert max(sizes) == max(t, n+1-t) and min(sizes) > 0
            counts["boundary_set_checks"] += 1

            for w in range(n+1):
                true, false = closure(n, t, w)
                clip = bytearray(len(cube))
                for z in cube:
                    x, y = z & mask, z >> n
                    assert true[z] == (label[z] and (x & y).bit_count()+w >= t)
                    assert false[z] == (not label[z] and
                                        (mask ^ (x | y)).bit_count()+w >= n+1-t)
                    assert not (true[z] and false[z])
                    clip[z] = true[z] or (not false[z] and y.bit_count() >= t)
                    if (x ^ y).bit_count() <= w:
                        assert clip[z] == label[z]
                    # Every lower cover of a zero must also be a zero.
                    if not clip[z]:
                        assert not any(clip[z ^ (1 << j)] for j in range(2*n)
                                       if z & (1 << j))
                assert (sum(true)+sum(false) == len(cube)) == (w >= max(sizes))
                counts["packet_checks"] += len(cube)
                counts["width_instances"] += 1

                if n <= 3:
                    total, best = all_readers(n, t, true, false)
                    counts["global_all_reader_instances"] += 1
                    assert (total == 1) == (w >= max(sizes))
                    if maj:
                        assert Fraction(best, 4**n) == fair_risk(n, w)
                        enumeration[f"n={n},w={w}"] = dict(
                            passing_readers=total, max_errors=best, packets=4**n)
                if not maj:
                    continue
                pointwise = 0
                simultaneous = 0
                for y in rows:
                    at = y << n
                    fp = [x for x in rows if not label[at+x] and not false[at+x]]
                    fn = [x for x in rows if label[at+x] and not true[at+x]]
                    independent = len(fp)+len(fn)-matching(fp, fn)
                    achieved = sum(clip[at+x] != label[at+x] for x in rows)
                    m = min(y.bit_count(), n-y.bit_count())
                    assert achieved == independent == fiber_count(n, m, w)
                    pointwise += len(fp)+len(fn)
                    simultaneous += achieved
                    counts["matching_fibers"] += 1
                assert Fraction(simultaneous, 4**n) == fair_risk(n, w)
                if (n, w) in ((3, 0), (3, 1), (5, 1), (7, 1)):
                    examples[f"n={n},w={w}"] = {
                        "pointwise_possible": str(Fraction(pointwise, 4**n)),
                        "max_single_reader": str(Fraction(simultaneous, 4**n)),
                        "audited_packets": 2**n*sum(comb(n, i) for i in range(w+1)),
                        "all_packets": 4**n}
    return counts, examples, enumeration


def main():
    if not __debug__:
        raise RuntimeError("run without -O; checks are assertions")
    counts, examples, enumeration = audit()
    table = {}
    for n in (3, 5, 9, 17, 31, 63, 127):
        t = (n+1)//2
        widths = sorted({0, 1, n//4, n//4+1, n//2, t})
        table[str(n)] = {str(w): str(fair_risk(n, w)) for w in widths}
    output = {"checked": counts, "direct_examples": examples,
              "exhaustive_majority": enumeration,
              "independent_fair_risk_by_n_and_w": table,
              "correlated_counterexample": correlated_example(63, 1)}
    print(json.dumps(output, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
