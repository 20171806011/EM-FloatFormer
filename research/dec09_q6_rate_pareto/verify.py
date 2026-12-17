#!/usr/bin/env python3
"""Exhaust all canonical partitions of a six-record pulse source."""
from collections import Counter
from fractions import Fraction as F
from itertools import product

FIXTURE = ((1, 0), (1, 1), (1, 6), (3, 1), (3, 3), (3, 4))
WAVEFORMS = tuple(tuple(a if n == j else 0 for n in range(7)) for a, j in FIXTURE)


def independent_receipt(waveform):
    nonzero = [(v, j) for j, v in enumerate(waveform) if v != 0]
    assert len(nonzero) == 1
    return nonzero[0]


RECEIPTS = tuple(independent_receipt(w) for w in WAVEFORMS)


def partitions(xs):
    if not xs:
        yield ()
        return
    i, *tail = xs
    for part in partitions(tail):
        yield ((i,),) + part
        for k in range(len(part)):
            yield part[:k] + ((i,) + part[k],) + part[k+1:]


def failures(part, radius):
    en = et = 0
    for cell in part:
        hypotheses = [RECEIPTS[i] for i in cell]
        en += min(sum(abs(a - y) >= 1 for a, _ in hypotheses) for y in (1, 3))
        et += min(sum(abs(j - y) > radius for _, j in hypotheses) for y in range(7))
    return en, et


def pareto(items):
    return sorted(x for x in set(items) if not any(
        y != x and y[0] <= x[0] and y[1] <= x[1] for y in items))


def best_field(rows, which, radius, cap):
    return min(failures(p, radius)[which] for p in rows if len(p) <= cap)


def split(rows, bits, radius):
    return pareto([(best_field(rows, 0, radius, 2**a),
                    best_field(rows, 1, radius, 2**(bits-a))) for a in range(bits+1)])


def primary_at_read(waveform, code_by_pulse):
    # Position supplied by acquisition clock. Exactly one pulse, so the
    # initial message aliases the label-zero valid terminal representation.
    m = 0
    reached = {m}
    for i, sample in enumerate(waveform):
        if sample != 0:
            m = code_by_pulse[(sample, i)]
        reached.add(m)
    return m, reached


def zero_cover(population, radius):
    for count in range(1, 7):
        for centers in product(range(7), repeat=count):
            if all(any(abs(j-y) <= radius for y in centers) for j in population):
                return count
    raise AssertionError(population)


def main():
    assert RECEIPTS == FIXTURE and len(set(WAVEFORMS)) == 6
    all_partitions = tuple(partitions(list(range(6))))
    assert len(all_partitions) == len({
        frozenset(frozenset(c) for c in p) for p in all_partitions}) == 203
    assert Counter(map(len, all_partitions)) == {1:1, 2:31, 3:90, 4:65, 5:15, 6:1}
    expected = {1: [(3,3)], 2: [(0,2),(1,1)], 3: [(0,1),(1,0)], 4: [(0,0)]}
    print("r=1 bin, risks as failure counts out of 6; peak payload excludes public sample clock")
    for c, oracle in expected.items():
        p = pareto([failures(x, 1) for x in all_partitions if len(x) <= c])
        assert p == oracle
        print(f"shared max {c} labels: {p}")

    split_expected = [[(3,3)],[(0,3),(3,1)],[(0,1),(3,0)],[(0,0)]]
    for b, oracle in enumerate(split_expected):
        got = split(all_partitions, b, 1)
        assert got == oracle
        print(f"private fixed fields {b} bits: {got}")

    for c in (2, 3, 4):
        admissible_errors = [(0, 2), (1, 1)] if c == 2 else (
            [(0, 1), (1, 0)] if c == 3 else [(0, 0)])
        winners = {err: next(p for p in all_partitions
                             if len(p) <= c and failures(p, 1) == err)
                   for err in admissible_errors}
        for err, part in winners.items():
            codes = {i: label for label, cell in enumerate(part) for i in cell}
            lookup = dict(zip(FIXTURE, (codes[i] for i in range(6))))
            actual = [primary_at_read(w, lookup) for w in WAVEFORMS]
            assert tuple(x for x, _ in actual) == tuple(codes[i] for i in range(6))
            assert all(0 <= y < c for _, path in actual for y in path)

    for c in (2, 3):
        heads = ((1, 1), (3, 3)) if c == 2 else ((1, 1), (1, 6), (3, 3))
        tags = [0,0,0 if c == 2 else 1,c-1,c-1,c-1]
        for j in range(101):
            route = F(j, 100)
            losses = [F(0), F(0)]
            for i, (a, d) in enumerate(RECEIPTS):
                for code, weight in ((tags[i], 1-route),(0,route)) if i == 3 else ((tags[i], 1),):
                    pa, pd = heads[code]
                    losses[0] += weight * (a != pa)
                    losses[1] += weight * (abs(d-pd) > 1)
            assert losses == [route, F(4-c)-route]
    print("fixed-head stochastic routes: 202 exact checks, no shared seed; peak-state witnesses passed")

    print("delay radius | L cover H cover all cover | shared zero labels bits | split zero bits")
    table = [(3,3,5,6,3,4),(2,2,3,4,2,3),(2,1,2,3,2,2),(1,1,1,2,1,1)]
    for r, oracle in enumerate(table):
        tl = zero_cover([j for a,j in FIXTURE if a == 1], r)
        th = zero_cover([j for a,j in FIXTURE if a == 3], r)
        tt = zero_cover([j for _,j in FIXTURE], r)
        shared = min(len(p) for p in all_partitions if failures(p, r) == (0,0))
        shared_bits = (shared-1).bit_length()
        split_bits = next(b for b in range(5) if split(all_partitions, b, r) == [(0,0)])
        assert (tl, th, tt, shared, shared_bits, split_bits) == oracle
        print(f"{r} | {tl} {th} {tt} | {shared} {shared_bits} | {split_bits}")
    print("203 partitions; all checks passed; no model, hardware or recording runs")


if __name__ == "__main__":
    main()
