#!/usr/bin/env python3
"""Polynomial graph colorability reduction for two late queries, guard gap 2.

Input JSON: {"vertices": n, "edges": [[0,1], ...]}, a finite simple graph.
Default stdout is the four-column table, compatible with block_solver.py.
--colors 3 or 4 sets the graph and label budget. --guards adds two isolated
zones that force occupied AA and BB labels. By default only incident vertices
remain, renumbered in sorted order. Projection colors every deleted isolate
zero; table size is polynomial in the bit length of this edge-list encoding.
--dense reproduces the original n-by-m construction; --compact names the
default. --self-check runs independent graph and actual table solvers.
"""
import argparse
from itertools import combinations, combinations_with_replacement, product
import json
import sys


def validate(n, edges):
    if type(n) is not int or n < 0:
        raise ValueError("vertices must be a nonnegative integer")
    canonical = []
    for pair in edges:
        if len(pair) != 2 or any(type(v) is not int or not 0 <= v < n for v in pair):
            raise ValueError("edges must be pairs of vertices in range")
        u, v = sorted(pair)
        if u == v:
            raise ValueError("expected a loopless graph")
        canonical.append((u, v))
    if len(set(canonical)) != len(canonical):
        raise ValueError("duplicate undirected edge")
    return canonical


def compact_graph(edges):
    ids = sorted({v for edge in edges for v in edge})
    number = {v: i for i, v in enumerate(ids)}
    return ids, [(number[u], number[v]) for u, v in edges]


def reduce_to_table(n, edges, colors=3, guards=False, compact=True):
    if colors not in (3, 4):
        raise ValueError("colors must be 3 or 4")
    edges = validate(n, edges)
    if compact:
        ids, edges = compact_graph(edges)
        n = len(ids)
    d = len(edges)
    rows = []
    for v in range(n):
        for i, pair in enumerate(edges):
            for k in range(colors):
                key = colors*(v*d+i)+k
                first = (2*d+2)*v + 2*i + int(k != 0)
                second = 2*(2*i if k == 0 and v in pair else 2*key+1)
                # The decorated Lean table uses the same two starts on the
                # core. In the plain table the +1 copies translate candidates.
                delta = 0 if guards else 1
                rows.append([first, first+delta, second, second+delta])
    if guards:
        bound = n*(2*d+2) + 4*colors*n*d + 4*d+2
        for target in (0, 1):  # AA and BB have ordinals 0 and 3
            base = bound+2 + 2*(3*target)*(colors+1)
            for i in range(colors+1):
                rows.append([base+(2*i if a == target else 0)
                             for _ in range(2) for a in range(2)])
    return rows


def lift(color, edge_count, kinds=3, palette_size=None):
    budget = kinds if palette_size is None else palette_size
    return [(c+k) % budget for c in color for _ in range(edge_count) for k in range(kinds)]


def project(n, edge_count, labels, kinds=3):
    return [labels[kinds*v*edge_count] for v in range(n)] if edge_count else [0]*n


def column_edges(rows, col):
    """Edges induced by actual scalar starts, independently of the gadgets."""
    order = sorted(range(len(rows)), key=lambda i: rows[i][col])
    edges = set()
    for j, y in enumerate(order):
        k = j-1
        while k >= 0 and rows[y][col] - rows[order[k]][col] < 2:
            x = order[k]
            edges.add((min(x, y), max(x, y)))
            k -= 1
    return edges


def table_graph(rows):
    # This equivalence is restricted to tables with identical conflict
    # relations across candidates at each query; check it before using it.
    forced = set()
    for col in (0, 2):
        edges = column_edges(rows, col)
        if column_edges(rows, col+1) != edges:
            raise ValueError("query has action-dependent conflicts")
        forced.update(edges)
    adj = [set() for _ in rows]
    for x, y in forced:
        adj[x].add(y)
        adj[y].add(x)
    return adj


def solve_colors(adj, budget):
    """Solve an arbitrary simple conflict graph, retaining a row witness.

    The common neighbors of any (budget-1)-clique all have the same color.
    Contracting these equalities preserves all three-colorings. Any
    vertex of degree below the budget can always be reinserted after coloring the
    remainder. Only the remaining core is searched; it is solved exactly.
    """
    n = len(adj)
    parent = list(range(n))

    def root(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def contract_cliques(prefix_size, candidates, common):
        if prefix_size == budget-1:
            items = iter(common)
            first = next(items, None)
            if first is not None:
                for w in items:
                    parent[root(w)] = root(first)
            return
        for u in candidates:
            neighbors = adj[u]
            contract_cliques(prefix_size+1, {v for v in candidates & neighbors if v > u},
                             common & neighbors)

    all_vertices = set(range(n))
    contract_cliques(0, all_vertices, all_vertices)
    ids = [root(x) for x in range(n)]
    graph = {r: set() for r in ids}
    for u, neighbors in enumerate(adj):
        for v in neighbors:
            if ids[u] == ids[v]:
                return None
            graph[ids[u]].add(ids[v])
    low = [u for u, ns in graph.items() if len(ns) < budget]
    removed = []
    while low:
        u = low.pop()
        if u not in graph:
            continue
        ns = graph.pop(u)
        removed.append((u, ns))
        for v in ns:
            graph[v].remove(u)
            if len(graph[v]) == budget-1:
                low.append(v)
    colors = {}
    remaining = set(graph)

    def search():
        if not remaining:
            return True
        choices = {u: set(range(budget)) - {colors[v] for v in graph[u] if v in colors}
                   for u in remaining}
        u = min(remaining, key=lambda x: (len(choices[x]), -len(graph[x]), x))
        remaining.remove(u)
        for c in sorted(choices[u]):
            colors[u] = c
            if search():
                return True
        colors.pop(u, None)
        remaining.add(u)
        return False

    if not search():
        return None
    for u, ns in reversed(removed):
        colors[u] = min(set(range(budget)) - {colors[v] for v in ns})
    return [colors[u] for u in ids]


def table_witness_valid(rows, labels, plans):
    if len(labels) != len(rows) or any(c not in range(len(plans)) for c in labels):
        return False
    # Directly replay the chosen action in each occupied cell.
    for c in set(labels):
        group = [row for row, color in zip(rows, labels) if color == c]
        for q, a in enumerate(plans[c]):
            values = sorted(row[2*q+a] for row in group)
            if any(b-a < 2 for a, b in zip(values, values[1:])):
                return False
    return True


def guard_signature(rows):
    """Actual four-column conflict pairs of the guard part, one graph per plan."""
    return tuple(tuple(sorted(column_edges(rows, a) | column_edges(rows, 2+b)))
                 for a, b in product(range(2), repeat=2))


def audit_guard_menus(guard, colors):
    # Enumerate all unordered complete menus and actual within-cell
    # assignments on each guard zone. Cross-zone pairs must be safe for
    # *every* menu. The retained palette must be the same on both zones.
    width = colors+1
    assert len(guard) == 2*width
    edges = guard_signature(guard)
    assert all(u//width == v//width for graph in edges for u, v in graph)
    accepted = rejected = 0
    for slots in combinations_with_replacement(range(4), colors):
        feasible = True
        for side in range(2):
            bad = [{(x % width, y % width) for x, y in edges[p] if x//width == side}
                   for p in slots]
            ok = any(all(not (labels[x] == s == labels[y])
                         for s, pairs in enumerate(bad) for x, y in pairs)
                     for labels in product(range(colors), repeat=width))
            feasible &= ok
        assert feasible == (0 in slots and 3 in slots)
        if feasible:
            accepted += 1
        else:
            rejected += 1
    return dict(accepted=accepted, rejected=rejected)


def self_check():
    def oracle(n, edges, budget):
        return next((c for c in product(range(budget), repeat=n)
                     if all(c[u] != c[v] for u, v in edges)), None)

    history = {}
    guard_summary = {}
    sharp = {}
    for colors in (3, 4):
        plans = [(0, 0)]+[(1, 1)]*(colors-1)
        width = colors+1
        bare_guards = reduce_to_table(0, [], colors, guards=True)
        expected_guard = guard_signature(bare_guards)
        guard_summary[colors] = audit_guard_menus(bare_guards, colors)
        size_reports = []
        for n in range(6):
            potential = list(combinations(range(n), 2))
            yes = no = max_rows = 0
            for mask in range(1 << len(potential)):
                edges = [e for i, e in enumerate(potential) if mask >> i & 1]
                witness = oracle(n, edges, colors)
                # Keep the historical uncompressed three-color check intact.
                dense = reduce_to_table(n, edges, colors, compact=False)
                assert len(dense) == colors*n*len(edges)
                max_rows = max(max_rows, len(dense))
                dense_code = solve_colors(table_graph(dense), colors)
                assert (dense_code is None) == (witness is None)
                if dense_code is not None:
                    assert table_witness_valid(dense, dense_code, plans)
                    assert table_witness_valid(dense, lift(witness, len(edges), colors), plans)
                    recovered = project(n, len(edges), dense_code, colors)
                    assert all(recovered[u] != recovered[v] for u, v in edges)
                # Solve the default compact, guarded instance from its raw
                # column conflicts. Its core is candidate-independent, and
                # all guard-core pairs must be safe in *each* column.
                rows = reduce_to_table(n, edges, colors, guards=True)
                core, guard = rows[:-2*width], rows[-2*width:]
                assert all(not core or max(r[c] for r in core)+2 <= min(r[c] for r in guard)
                           for c in range(4))
                assert guard_signature(guard) == expected_guard
                code = solve_colors(table_graph(core), colors)
                assert (code is None) == (witness is None)
                if code is None:
                    no += 1
                else:
                    yes += 1
                    ids, remapped = compact_graph(edges)
                    recovered = project(len(ids), len(edges), code, colors)
                    assert all(recovered[u] != recovered[v] for u,v in remapped)
                    assert table_witness_valid(rows, code+[0]*width+[1]*width, plans)
                    extension = lift([witness[v] for v in ids], len(edges), colors)
                    assert table_witness_valid(rows, extension+[0]*width+[1]*width, plans)
                if n == colors+1 and len(edges) == n*(n-1)//2:
                    # Negative at k; explicit legal k+1 certificate proves
                    # the optimum on K_(k+1) is exactly k+1.
                    assert code is None
                    extension = lift(range(n), len(edges), colors, n)
                    assert table_witness_valid(rows, extension+[0]*width+[1]*width,
                                               plans+[(1,1)])
                    sharp[colors] = dict(clique=n, guarded_minimum=n)
            size_reports.append(dict(vertices=n, yes=yes, no=no, max_rows=max_rows))
        history[colors] = dict(graphs=sum(r['yes']+r['no'] for r in size_reports),
                               by_size=size_reports)
    # The edge-list representation can name an arbitrarily high isolated ID.
    # This check would require exponentially many rows without compaction.
    assert reduce_to_table(2**100, [(4, 2**99)], 4) == reduce_to_table(2, [(0,1)], 4)
    return dict(**history[3], four_color=history[4], guard_menus=guard_summary,
                sharp_negative=sharp, compact_large_id=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-check", action="store_true")
    parser.add_argument("--colors", type=int, choices=(3, 4), default=3)
    parser.add_argument("--guards", action="store_true")
    size = parser.add_mutually_exclusive_group()
    size.add_argument("--dense", dest="compact", action="store_false")
    size.add_argument("--compact", dest="compact", action="store_true")
    parser.set_defaults(compact=True)
    opts = parser.parse_args()
    if opts.self_check:
        answer = self_check()
    else:
        graph = json.load(sys.stdin)
        answer = reduce_to_table(graph["vertices"], graph["edges"], opts.colors, opts.guards, opts.compact)
    print(json.dumps(answer, separators=(",", ":")))


if __name__ == "__main__":
    main()
