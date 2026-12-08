"""Exact solver parameterized by the largest conflict component (Blocks.lean).

Usage: python3 block_solver.py --gap 2 < rows.json
The input is [[q0a0,q0a1,q1a0,q1a1], ...], as for one_bit.py.
Output: minimum label count, label-to-plan table, row-to-label map and blocks.
The empty instance uses zero labels. Run --self-check for an independent
comparison against global set partitions.
"""
import argparse
from itertools import combinations, combinations_with_replacement, product
import json
import random
import sys

from one_bit import PLANS, validate_table


def components(rows, gap):
    """Union of the four column conflict graphs, in O(n log n) comparisons.

    For a sorted column, any conflicting pair is joined by a chain of
    consecutive values at distance <gap. Each consecutive conflict actually
    occurs for a plan selecting that column.
    """
    parent = list(range(len(rows)))

    def root(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for c in range(4):
        ids = sorted(range(len(rows)), key=lambda i: rows[i][c])
        for x, y in zip(ids, ids[1:]):
            if rows[y][c] - rows[x][c] < gap:
                parent[root(x)] = root(y)
    groups = {}
    for i in range(len(rows)):
        groups.setdefault(root(i), []).append(i)
    return sorted(groups.values(), key=lambda ids: (-len(ids), ids[0]))


def local_graphs(rows, ids, gap):
    """Four bit-neighborhoods per local vertex, one per complete plan."""
    neighbors = [[0] * 4 for _ in ids]
    for i, j in combinations(range(len(ids)), 2):
        x, y = rows[ids[i]], rows[ids[j]]
        for p, (a, b) in enumerate(PLANS):
            if abs(x[a] - y[a]) < gap or abs(x[2+b] - y[2+b]) < gap:
                neighbors[i][p] |= 1 << j
                neighbors[j][p] |= 1 << i
    return neighbors


def fit(graph, palette):
    """Find a local coloring for these *globally chosen* plan slots.

    The only symmetry pruning is within equal-plan labels. In order of
    first use those slots can always be renamed as consecutive ordinals.
    An explicit DFS stack also handles components deeper than Python's
    recursion limit.
    """
    n, k = len(graph), len(palette)
    if n <= k:
        return list(range(n))
    order = sorted(range(n), key=lambda x: -sum(mask.bit_count() for mask in graph[x]))
    chosen = [-1] * n
    next_slot = [0] * n
    occupied = [0] * k
    depth = 0
    while depth >= 0:
        x = order[depth]
        for s in range(next_slot[depth], k):
            p = palette[s]
            if s and p == palette[s-1] and not occupied[s-1]:
                continue
            if occupied[s] & graph[x][p]:
                continue
            chosen[x] = s
            occupied[s] |= 1 << x
            next_slot[depth] = s+1
            depth += 1
            if depth == n:
                return chosen
            next_slot[depth] = 0
            break
        else:
            depth -= 1
            if depth >= 0:
                prev = order[depth]
                occupied[chosen[prev]] ^= 1 << prev
                chosen[prev] = -1
    return None


def solve(rows, gap=1):
    validate_table(rows, gap)
    groups = components(rows, gap)
    graphs = [local_graphs(rows, ids, gap) for ids in groups]
    limit = max(map(len, groups), default=0)
    for k in range(1 if groups else 0, limit+1):
        # Nondecreasing tuples enumerate each four-part multiplicity vector
        # exactly once, including zero counts, in a deterministic order.
        for slots in combinations_with_replacement(range(4), k):
            labels = [None] * len(rows)
            for ids, graph in zip(groups, graphs):
                local = fit(graph, slots)
                if local is None:
                    break
                for x, s in zip(ids, local):
                    labels[x] = s
            else:
                return dict(messages=k, counts=[slots.count(i) for i in range(4)],
                            plans=[list(PLANS[i]) for i in slots], labels=labels,
                            blocks=groups)
    raise AssertionError("one distinct local index per row in each block always works")


def reference(rows, gap):
    """Unsplit set partitions; derive a fresh legal action for each query/cell."""
    def cell_ok(cell):
        return all(any(all(abs(rows[i][2*q+a]-rows[j][2*q+a]) >= gap
                           for i, j in combinations(cell, 2))
                       for a in range(2)) for q in range(2))

    best = len(rows)
    def visit(next_row, cells):
        nonlocal best
        if len(cells) >= best:
            return
        if next_row == len(rows):
            best = len(cells)
            return
        for i, cell in enumerate(cells):
            larger = cell+(next_row,)
            if cell_ok(larger):
                visit(next_row+1, cells[:i]+(larger,)+cells[i+1:])
        visit(next_row+1, cells+((next_row,),))
    visit(0, ())
    return best


def self_check():
    trials = 0
    def check(rows, gap):
        nonlocal trials
        answer = solve(rows, gap)
        k, plans, labels = answer["messages"], answer["plans"], answer["labels"]
        assert k == reference(rows, gap) and len(plans) == k and len(labels) == len(rows)
        assert all(0 <= s < k for s in labels)
        assert all(labels[i] != labels[j] or
                   all(abs(rows[i][2*q+a]-rows[j][2*q+a]) >= gap
                       for q, a in enumerate(plans[labels[i]]))
                   for i, j in combinations(range(len(rows)), 2))
        trials += 1
        return answer

    binary_rows = tuple(product(range(2), repeat=4))
    for size in range(4):
        for rows in combinations_with_replacement(binary_rows, size):
            for gap in (0, 1, 2):
                check(rows, gap)
    rng = random.Random(20261208)
    for _ in range(150):
        rows = [tuple(rng.randrange(-2, 5) for _ in range(4))
                for _ in range(rng.randrange(1, 8))]
        check(rows, rng.choice((1, 2, 3)))
    split = [(0,0,0,0), (2,0,2,2), (10,10,10,10), (10,12,12,12)]
    assert check(split, 1)["messages"] == 2
    assert check(split[:2], 1)["messages"] == check(split[2:], 1)["messages"] == 1
    five = [(1,2,0,0),(0,0,1,2),(3,4,5,5),(5,5,3,4),(2,3,2,3)]
    assert check(five, 2)["messages"] == 3
    return dict(global_oracle_agreements=trials, incompatible_block_optima=[1,1],
                common_optimum=2, five_row_gap_two=3)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gap", type=int, default=1)
    parser.add_argument("--self-check", action="store_true")
    args = parser.parse_args()
    data = self_check() if args.self_check else solve(json.load(sys.stdin), args.gap)
    print(json.dumps(data, indent=2))


if __name__ == "__main__":
    main()
