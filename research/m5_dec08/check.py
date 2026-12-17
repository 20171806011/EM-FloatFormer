#!/usr/bin/env python3
"""Independent exhaustive checks of the five-sheet obstruction. Python stdlib."""
from functools import lru_cache
from itertools import combinations, permutations, product
import json

STARTS = (
    ((1, 0, 3, 5, 2), (2, 0, 4, 5, 3)),
    ((0, 1, 5, 3, 2), (0, 2, 5, 4, 3)),
)


def members(mask, n):
    return [x for x in range(n) if (mask >> x) & 1]


def cell_plan(starts, cell, gap):
    """Return one action per query, or None if one query has no action."""
    rows = members(cell, len(starts[0][0]))
    plan = []
    for columns in starts:
        for a, column in enumerate(columns):
            if all(abs(column[x] - column[y]) >= gap
                   for x, y in combinations(rows, 2)):
                plan.append(a)
                break
        else:
            return None
    return plan


def min_partition(n, allowed):
    @lru_cache(None)
    def solve(left):
        if left == 0:
            return ()
        best = None
        cell = left
        while cell:
            if cell & (left & -left) and allowed(cell):
                attempt = (cell,) + solve(left ^ cell)
                if best is None or len(attempt) < len(best):
                    best = attempt
            cell = (cell - 1) & left
        assert best is not None
        return best

    return solve((1 << n) - 1)


def partition_from_obstructions(n, bad):
    return min_partition(n, lambda cell: all(cell & m != m for m in bad))


def direct_protocol_ok(encoder, actions):
    """No subset test: exercise actual label, query, and action tuple."""
    return all(encoder[x] != encoder[y] or
               abs(STARTS[q][actions[encoder[x]][q]][x] -
                   STARTS[q][actions[encoder[x]][q]][y]) >= 2
               for q in range(2) for x, y in combinations(range(5), 2))


def audit_example():
    n = 5
    bad = {m for m in range(1, 1 << n) if cell_plan(STARTS, m, 2) is None}
    minimal = sorted(m for m in bad if not any(s != m and s & m == s for s in bad))
    assert minimal == sorted([15] + [16 + (1 << i) for i in range(4)])
    values = {}
    for k in [2, 3, 4]:
        cut = [m for m in minimal if m.bit_count() <= k]
        cells = partition_from_obstructions(n, cut)
        values[str(k)] = [members(m, n) for m in cells]
        assert len(cells) == (3 if k == 4 else 2)
    assert all(cell_plan(STARTS, m, 1) is not None for m in range(1, 1 << n))
    full = (1 << n) - 1
    assert all(len(min_partition(n, lambda m: cell_plan((columns,), m, 2)
                                 is not None)) == 2 for columns in STARTS)
    assert cell_plan(STARTS, full, 2) is None
    probes = list(product(range(2), repeat=2))
    candidates = [(e, a) for e in product(range(2), repeat=n)
                  for a in product(probes, repeat=2)]
    assert not any(direct_protocol_ok(e, a) for e, a in candidates)
    assert direct_protocol_ok((0, 0, 0, 1, 2), ((1, 1), (0, 0), (0, 0)))
    return dict(starts=STARTS, minimal_bad=[members(m, n) for m in minimal],
                optimal_partitions_by_max_test_size=values,
                binary_protocols_rejected=len(candidates),
                noiseless_messages=1, robust_messages_by_single_query=[2, 2])


def audit_row_minimality():
    """Arbitrary hereditary feasible families, regardless of sensor geometry.

    For n<=4 include all possibly forbidden subsets of sizes 2,...,n.
    Enumerating forbidden families can represent a hereditary family more
    than once. Each mask is one candidate forbidden list; this duplication
    is harmless. Singletons are always feasible.
    """
    counts = {}
    for n in range(1, 5):
        candidates = [m for m in range(1 << n) if m.bit_count() >= 2]
        two_needed = 0
        for flags in range(1 << len(candidates)):
            bad = [m for i, m in enumerate(candidates) if flags >> i & 1]
            short = [m for m in bad if m.bit_count() <= 3]
            k_short = len(partition_from_obstructions(n, short))
            if k_short == 2:
                assert len(partition_from_obstructions(n, bad)) == 2
                two_needed += 1
        counts[n] = dict(tested_lists=1 << len(candidates), short_optimum_two=two_needed)
    return counts


def audit_span_minimality():
    """Five injective starts in span <=4 give a permutation of 0,...,4.

    By renaming rows it suffices to test the first four as candidate leaves.
    For a single query, test every ordered pair of such columns for a
    minimal obstruction on these four rows. This applies to every query
    of a multi-query protocol since at least one query must fail the cell.
    """
    perms = tuple(permutations(range(5)))
    pairs = tuple(combinations(range(4), 2))
    blockers = {p: {edge for edge in pairs if abs(p[edge[0]] - p[edge[1]]) < 2}
                for p in perms}
    assert min(map(len, blockers.values())) == 2
    candidates = 0
    for left, right in product(perms, repeat=2):
        if all(len(set(edge) | set(other)) == 4
               for edge in blockers[left] for other in blockers[right]):
            candidates += 1
    assert candidates == 0
    max_span = max(max(col) - min(col) for query in STARTS for col in query)
    assert max_span == 5
    return dict(ordered_pairs_checked=len(perms)**2, span_four_witnesses=candidates,
                exhibited_max_span=max_span)


if __name__ == '__main__':
    print(json.dumps(dict(example=audit_example(),
                          row_lower_bound=audit_row_minimality(),
                          span_lower_bound=audit_span_minimality()), indent=2))
