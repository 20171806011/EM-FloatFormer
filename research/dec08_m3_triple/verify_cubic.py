"""Check the cubed-density argument on finite integer-labelled graphs.

Use exact arithmetic. Select offsets and representatives by finite minimization,
independently of the Lean proof. The small inputs include all nonempty 3x3 graphs.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import product
import json


def neighborhoods(edges):
    rows, cols = defaultdict(set), defaultdict(set)
    for i, j in edges:
        rows[i].add(j)
        cols[j].add(i)
    return rows, cols


def density(edges):
    rows, cols = neighborhoods(edges)
    return Fraction(len(edges), len(rows) + len(cols))


def densest_small(edges):
    # For given vertex sets, keeping every available edge maximizes density.
    rows, cols = [sorted(group) for group in neighborhoods(edges)]
    best, score = edges, density(edges)
    for a in range(1, 1 << len(rows)):
        for b in range(1, 1 << len(cols)):
            subset = {(i, j) for h, i in enumerate(rows) if (a >> h) & 1
                      for k, j in enumerate(cols) if (b >> k) & 1 and (i, j) in edges}
            if subset and density(subset) > score:
                best, score = subset, density(subset)
    return best


def choose_blocks(groups, b, area):
    # Each group is the complete row (or column) neighborhood of one vertex.
    # Count the loss two ways: actual wedges for all shifts and common neighbors.
    def block(label, offset):
        return (label - offset) // b

    lists = [sorted(labels) for labels in groups.values()]
    labels = set().union(*lists)
    per_offset = [
        sum(block(i, shift) != block(j, shift) for row in lists for i in row for j in row)
        for shift in range(b)
    ]
    shared_charge = 0
    for i in labels:
        for j in labels:
            if i == j:
                continue
            distance = abs(i-j)
            common = sum(i in group and j in group for group in groups.values())
            assert (common-1)*distance <= area
            shared_charge += common*min(b, distance)
    assert sum(per_offset) == shared_charge <= len(labels)**2*(b+area)
    shift = min(range(b), key=per_offset.__getitem__)
    owners = {}
    lost = 0
    for v, neighbors in groups.items():
        blocks = [block(w, shift) for w in neighbors]
        candidates = sorted(set(blocks))
        owners[v] = min(candidates, key=lambda h: (-blocks.count(h), h))
        lost += sum(h != owners[v] for h in blocks)
    min_degree = min(map(len, lists))
    assert lost * min_degree <= per_offset[shift]
    return shift, owners, lost


def check_step(edges, b):
    E = len(edges)
    rows, cols = neighborhoods(edges)
    A = len(rows) + len(cols)
    D = Fraction(E, A)
    assert all(len(neighbors) >= D for side in (rows, cols) for neighbors in side.values())
    area = 0
    for i, left in rows.items():
        for k, right in rows.items():
            common = left & right
            if common:
                area = max(area, abs(i-k)*(max(common)-min(common)))
    y, row_owner, rl = choose_blocks(rows, b, area)
    x, col_owner, cl = choose_blocks(cols, b, area)
    tiles = defaultdict(set)
    for i, j in edges:
        hi, hj = (i-x)//b, (j-y)//b
        if row_owner[i] == hj and col_owner[j] == hi:
            tiles[hi, hj].add((i, j))
    kept = sum(map(len, tiles.values()))
    assert kept >= E-rl-cl
    used = sum(sum(map(len, neighborhoods(tile))) for tile in tiles.values())
    assert used <= A
    if tiles:
        child = max(tiles.values(), key=density)
        after = density(child)
        loss = Fraction(2*A, 1)/D*(1+Fraction(area,b))
        assert after >= D-loss and after**3 >= D**3-3*loss*D**2
        return [E, str(D), b, kept, len(child), str(after)]
    assert E <= rl+cl
    return [E, str(D), b, 0, 0, None]


def main():
    cells = list(product((-5, 0, 7), (-4, 1, 9)))
    cases = 0
    for mask in range(1, 1 << len(cells)):
        edges = {edge for k, edge in enumerate(cells) if mask & (1 << k)}
        dense = densest_small(edges)
        for b in (1, 2, 5, 13):
            check_step(dense, b)
            cases += 1
    # A regular union of four separated complete graphs is already densest:
    # every subgraph has maximum degree at most k, hence density at most k/2.
    k = 8
    fixture = {(64*h+i, -64*h+j) for h in range(4) for i,j in product(range(k),repeat=2)}
    test = check_step(fixture, 16)
    assert test == [256, "4", 16, 256, 64, "4"]
    print(json.dumps({"small_graph_stages": cases, "disjoint_blocks": test}, indent=2))


if __name__ == "__main__":
    main()
