#!/usr/bin/env python3
"""Exact finite replay. No captured waveforms, model, or random seeds."""
from itertools import combinations, permutations, product
from math import comb, factorial


def bits(alphabet):
    return (alphabet - 1).bit_length()


def response(columns, q, v, offset=0):
    """Build physical sign branches first, then answer the late question."""
    y = offset
    for j, col in enumerate(columns):
        if v >> j & 1:
            y ^= col
    return (q & y).bit_count() % 2


def suffice(values, mask):
    """Verifier checks complete report fibers without the support formula."""
    seen = {}
    for v, answer in enumerate(values):
        receipt = v & mask
        if receipt in seen and seen[receipt] != answer:
            return False
        seen[receipt] = answer
    return True


def audit_claim(values, claim, n):
    return (
        suffice(values, claim),
        all(not suffice(values, claim ^ (1 << j))
            for j in range(n) if claim >> j & 1),
    )


def permutation_case():
    m, n = 3, 7
    canonical = tuple(range(1, n + 1))
    signatures, basis_signatures, prof = set(), set(), set()
    tests = 0
    for cols in permutations(canonical):
        # Flip probes are independent physical evaluations relative to zero.
        row = tuple(
            sum((response(cols, q, 1 << j) != response(cols, q, 0)) << j
                for j in range(n))
            for q in range(1, 1 << m)
        )
        signatures.add(row)
        basis_signatures.add(tuple(row[(1 << k) - 1] for k in range(m)))
        prof.add(tuple(s.bit_count() for s in row))
        tests += len(row)
    assert len(signatures) == len(basis_signatures) == factorial(n) == 5040
    assert prof == {(4,) * 7}
    fibers, flips = 0, 0
    for offset in range(1 << m):
        for q in range(1, 1 << m):
            vals = [response(canonical, q, v, offset) for v in range(1 << n)]
            assert vals.count(0) == vals.count(1) == (1 << (n - 1))
            resolving = [mask for mask in range(1 << n) if suffice(vals, mask)]
            fibers += 1 << n
            opt = min(mask.bit_count() for mask in resolving)
            opts = [mask for mask in resolving if mask.bit_count() == opt]
            assert opt == 4 and len(opts) == 1
            claim, = opts
            assert audit_claim(vals, claim, n) == (True, True)
            for v, answer in enumerate(vals):
                for j in range(n):
                    assert (answer != vals[v ^ (1 << j)]) == bool(claim >> j & 1)
                    flips += 1
    cols3 = (1, 2, 3)
    plans = []
    for q in (1, 2, 3):
        vals = [response(cols3, q, v) for v in range(8)]
        plans.append({mask for mask in range(8) if audit_claim(vals, mask, 3) == (True, True)})
    assert plans == [{0b101}, {0b110}, {0b011}]
    assert next(iter(plans[0])) ^ next(iter(plans[1])) == next(iter(plans[2]))
    print(f"colorful m={m}, n={n}: {len(signatures)} exact signatures; {bits(len(signatures))} request bits; "
          f"{bits(len(signatures)*(1<<m))} bits with private offset and subsequent answer")
    print(f"all nonzero queries: same report cost 4, fair unresolved target; {tests} colored signatures checked")
    print(f"independent exhaustive affine worlds: {fibers} resolving-set tests, {flips} one-flip comparisons")
    print("joint query cancellation: {0,2} xor {1,2} -> minimal {0,1}; union is not minimal")
    for mm, t in ((2, 1), (3, 2), (4, 1), (5, 1), (6, 1)):
        types = (1 << mm) - 1
        nn = types * t
        states = factorial(nn) // (factorial(t) ** types)
        print(f"m={mm}, multiplicity={t}, n={nn}: d={t*(1<<(mm-1))}, exact request bits={bits(states)}")


def sparse_case():
    n, d, m = 4, 2, 2
    demands = tuple(frozenset(s) for s in combinations(range(n), d))
    triples = tuple(frozenset(range(n)) - {q} for q in range(n))
    one_min = min(w for w in range(1, n+1)
                  if any(all(any(s <= triples[i] for i in ids) for s in demands)
                         for ids in combinations(range(n), w)))
    assert one_min == 3
    worlds = tuple(product(demands, repeat=m))
    # Independent decoding with zero slack requires all 6^2 pairs.
    for left, right in worlds:
        cols = tuple((i in left) + 2 * (i in right) for i in range(n))
        for q, support in ((1, left), (2, right)):
            values = [response(cols, q, v) for v in range(1 << n)]
            spec = sum(1 << i for i in support)
            assert [r for r in range(1 << n) if audit_claim(values, r, n) == (True, True)] == [spec]
    labels = list(product(range(n), repeat=m))
    all_worlds = (1 << len(worlds)) - 1
    cover = [sum((s <= triples[i] and t <= triples[j]) << k
                 for k, (s, t) in enumerate(worlds)) for i, j in labels]
    lossless_best = len(labels)
    num_best = 0
    rectangle_dual_checks = 0
    for code in range(1 << len(labels)):
        union = 0
        for i, scene in enumerate(cover):
            if code >> i & 1:
                union |= scene
        touches = all(
            any(code >> (n*i+j) & 1 for i in rows for j in cols)
            for rows in combinations(range(n), 2)
            for cols in combinations(range(n), 2)
        )
        rectangle_dual_checks += 1
        assert (union == all_worlds) == touches
        if union == all_worlds:
            count = code.bit_count()
            if count < lossless_best:
                lossless_best, num_best = count, 0
            if count == lossless_best:
                num_best += 1
    assert lossless_best == 7
    assert num_best == 96
    retained_complement = ({0,1,2}, {0,3}, {1,3}, {2,3})
    explicit = sum(1 << (n*i+j) for i,j in labels if j not in retained_complement[i])
    assert explicit.bit_count() == lossless_best
    assert all(any(explicit >> (n*i+j) & 1 for i in rows for j in cols)
               for rows in combinations(range(n), 2)
               for cols in combinations(range(n), 2))
    assert comb(n, d) ** m == len(worlds)
    print(f"sparse n=4,d=2,tasks=2: minimal upfront plans {len(worlds)} labels ({bits(len(worlds))} bits)")
    print(f"one extra pilot/query: independent {one_min**2} labels ({sum(bits(one_min) for _ in range(m))} separately packed bits), "
          f"joint {lossless_best} labels ({bits(lossless_best)} bits)")
    print(f"exact optima={num_best}; {rectangle_dual_checks} codebooks verified against both direct coverage and rectangle dual")


if __name__ == "__main__":
    permutation_case()
    sparse_case()

