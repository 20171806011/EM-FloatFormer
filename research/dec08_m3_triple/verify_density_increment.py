"""Independent exact checks on the finite, unweighted density-increment step.

python -B verify_density_increment.py
All thresholds and inequalities use integers or Fractions. The fixtures test
finite graph statements, including repeated endpoints and negative bin labels.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import ceil
import json


def incidence(edges):
    rows = defaultdict(set)
    cols = defaultdict(set)
    for i, j in edges:
        rows[i].add(j)
        cols[j].add(i)
    return rows, cols


def rectangle_constant(rows):
    """Smallest product bound, using the extreme common column pair."""
    budget = 0
    for i, ni in rows.items():
        for k, nk in rows.items():
            if k <= i:
                continue
            common = ni & nk
            if common:
                budget = max(budget, (k-i) * (max(common)-min(common)))
    return budget


def audit_stage(edges, threshold):
    E = len(edges)
    rows, cols = incidence(edges)
    A = len(rows) + len(cols)
    D = Fraction(E, A)
    S = Fraction(threshold)
    assert S > 0
    M = rectangle_constant(rows)
    assert M == rectangle_constant(cols)

    # Count near and far choices from each initial edge (the second edge may
    # equal the first). Independent enumeration avoids an assumed wedge sum.
    near = {}
    row_long = col_long = 0
    for i, j in edges:
        nr = sum(abs(l-j) <= S for l in rows[i])
        nc = sum(abs(k-i) <= S for k in cols[j])
        near[i, j] = nr, nc
        row_long += len(rows[i])-nr
        col_long += len(cols[j])-nc
    assert row_long <= len(cols)**2 * (1+M/S)
    assert col_long <= len(rows)**2 * (1+M/S)

    # Each low-degree edge is charged to one of its endpoints. Each bad
    # surviving edge failing a directional test costs at least 3D/16 wedges.
    low = {e for e in edges if 4*len(rows[e[0]]) < D or 4*len(cols[e[1]]) < D}
    assert 4*len(low) <= E
    good = {e for e, counts in near.items() if 16*min(counts) >= D}
    rejected = edges - good - low
    assert 3*D*len(rejected) <= 16*(row_long+col_long)
    if 16*(row_long+col_long) <= Fraction(3,4)*D*E:
        assert 2*len(good) >= E

    b = ceil(S)
    tile = lambda e: (e[0]//b, e[1]//b)
    old = defaultdict(int)
    kept = defaultdict(set)
    for e in edges:
        old[tile(e)] += 1
    for e in good:
        kept[tile(e)].add(e)
    expanded_sum = 0
    active_sum = 0
    densest = None
    for (h, k), local in kept.items():
        ri, cj = incidence(local)
        a = len(ri)+len(cj)
        t = sum(old.get((h+x,k+y),0) for x,y in product((-1,0,1), repeat=2))
        assert D*len(ri) <= 16*t
        assert D*len(cj) <= 16*t
        active_sum += a
        expanded_sum += t
        # Select the densest actual good subgraph, not the densest old cell.
        if densest is None or Fraction(len(local),a) > densest[0]:
            densest = Fraction(len(local),a), len(local), a
    assert expanded_sum <= 9*E
    assert D*active_sum <= 288*E
    if good:
        assert densest[0]*active_sum >= len(good)
    if 2*len(good) >= E:
        assert 576*densest[0] >= D
    if S < 1 and D > 16:
        assert not good
    return {
        "edges": E, "vertices": A, "D": str(D), "S": str(S),
        "rectangle_product": M, "long_wedges": row_long+col_long,
        "low": len(low), "good": len(good), "good_tiles": len(kept),
        "best_density": str(densest[0]) if densest else None,
        "selected_edges": densest[1] if densest else 0,
    }


def main():
    # All nonempty bipartite graphs, both orientations, nonuniform labels.
    cells = list(product((-7,1,12), (-10,-2,3)))
    steps = (Fraction(1,2), Fraction(7,2), Fraction(9))
    cases = 0
    for code in range(1, 1 << len(cells)):
        edges = {e for k,e in enumerate(cells) if (code >> k) & 1}
        for S in steps:
            audit_stage(edges,S)
            cases += 1

    # Four separated dense clusters: the far-wedge cutoff at its proof
    # scale retains every edge but the selected tile has < 1/3 as many.
    dense = {(10_000_000*g+i, -10_000_000*g+j)
             for g in range(4) for i in range(36) for j in range(36)}
    E = len(dense)
    rows, cols = incidence(dense)
    D = Fraction(E, len(rows)+len(cols))
    M = rectangle_constant(rows)
    cutoff = 512 * E * M / D**3
    planted = audit_stage(dense,cutoff)
    assert planted["long_wedges"] == 0 and planted["selected_edges"] * 3 < E
    rejected = audit_stage(dense, Fraction(1,2))
    assert rejected["good"] == 0

    # Rich cores plus thin tails make the pruning and support recount change.
    tails = dense | {(20_000_001+i, 80_000_000+i) for i in range(20)}
    mixed = audit_stage(tails, Fraction(7,2))
    assert 0 < mixed["good"] < len(tails) and mixed["low"] > 0
    print(json.dumps({"exhaustive_stages":cases, "planted":planted,
                      "subunit":rejected, "mixed":mixed},indent=2))


if __name__ == "__main__":
    main()
