"""Exact finite checks for the sparse-block moving-triple argument."""

import json
from collections import Counter, defaultdict
from itertools import product


def clone_graph(edges, degree):
    """Split stars independently at the two ends, preserving physical labels."""
    rows = defaultdict(list)
    cols = defaultdict(list)
    for i, j in edges:
        rows[i].append(j)
        cols[j].append(i)
    row_clone = {
        (i, j): (i, pos // degree)
        for i, neighbors in rows.items()
        for pos, j in enumerate(sorted(neighbors))
    }
    col_clone = {
        (i, j): (j, pos // degree)
        for j, neighbors in cols.items()
        for pos, i in enumerate(sorted(neighbors, reverse=True))
    }
    cloned = {(row_clone[edge], col_clone[edge]) for edge in edges}
    assert len(cloned) == len(edges)
    assert {(i[0], j[0]) for i, j in cloned} == edges
    return cloned


def check_corners(edges, degree, width, sparse_cap, stats):
    cloned = clone_graph(edges, degree)
    rows = defaultdict(set)
    cols = defaultdict(set)
    for i, j in cloned:
        rows[i].add(j)
        cols[j].add(i)
    for side in (rows, cols):
        for neighbors in side.values():
            assert len(neighbors) <= degree
            assert len({label for label, _ in neighbors}) == len(neighbors)
        original = {label for label, _ in side}
        assert degree * len(side) <= degree * len(original) + len(edges)
    if len(rows) > len({i for i, _ in edges}) or len(cols) > len({j for _, j in edges}):
        stats["graphs_with_splits"] += 1

    dots = {(i, ip): len(rows[i] & rows[ip]) for i in rows for ip in rows}
    total = sum(dots.values())
    assert total == sum(len(star) ** 2 for star in cols.values())
    long = {pair: b for pair, b in dots.items() if abs(pair[0][0] - pair[1][0]) > width}
    retained = sum(long.values())
    moment = sum(b * b for b in long.values())
    assert total - retained <= (2 * width + 1) * len(edges)
    assert retained * retained <= len(rows) ** 2 * moment

    rectangles = []
    for i, j in cloned:
        for ip in cols[j]:
            for jp in rows[i] & rows[ip]:
                dx = abs(i[0] - ip[0])
                dy = abs(j[0] - jp[0])
                rectangles.append((i, j, ip, jp, dx, dy))
    assert sum(dx > width for *_, dx, dy in rectangles) == moment
    max_area = max(dx * dy for *_, dx, dy in rectangles)
    radius = max_area // (width + 1)
    short_cols = Counter()
    opposite = defaultdict(set)
    for i, j, ip, jp, dx, dy in rectangles:
        if dx <= width:
            continue
        if dy <= width:
            short_cols[i, j] += 1
            stats["proper_long_row_short_col"] += int(dy > 0)
        else:
            assert dx <= radius and dy <= radius
            opposite[i, j].add((ip, jp))
            stats["proper_long_both"] += 1
    for i, j in cloned:
        nearby_cols = {jp for jp in rows[i] if abs(jp[0] - j[0]) <= width}
        assert len(nearby_cols) <= 3 * sparse_cap
        assert short_cols[i, j] <= 3 * sparse_cap * degree
        window = {
            (ip, jp) for ip, jp in cloned
            if abs(ip[0] - i[0]) <= radius and abs(jp[0] - j[0]) <= radius
        }
        assert opposite[i, j] <= window
    assert sum(short_cols.values()) + sum(map(len, opposite.values())) == moment
    stats["checked_subgraphs"] += 1
    stats["long_wedges"] += retained
    stats["long_rectangles_including_repetitions"] += moment


def check_graph(edges, stats):
    row_labels = {i for i, _ in edges}
    col_labels = {j for _, j in edges}
    vertices = len(row_labels) + len(col_labels)
    degree = (len(edges) + vertices - 1) // vertices
    for width in (1, 2, 3):
        row_sizes = Counter(i // width for i in row_labels)
        col_sizes = Counter(j // width for j in col_labels)
        tile_sizes = Counter((i // width, j // width) for i, j in edges)
        for sparse_cap in (1, 2):
            heavy_rows = {block for block, size in row_sizes.items() if size > sparse_cap}
            heavy_cols = {block for block, size in col_sizes.items() if size > sparse_cap}
            row_light = {(i, j) for i, j in edges if i // width not in heavy_rows}
            col_light = {(i, j) for i, j in edges if j // width not in heavy_cols}
            heavy = len(edges - (row_light | col_light))
            assert heavy <= len(heavy_rows) * len(heavy_cols) * max(tile_sizes.values())
            stats["block_partitions"] += 1
            if 4 * heavy > len(edges):
                stats["heavy_threshold_exceeded"] += 1
                continue
            if heavy:
                stats["light_selection_after_positive_removal"] += 1
            if len(row_light) > len(col_light):
                selected = {(j, i) for i, j in row_light}
            else:
                selected = col_light
            assert 8 * len(selected) >= 3 * len(edges)
            check_corners(selected, degree, width, sparse_cap, stats)


def main():
    stats = Counter()
    slots = tuple(product((0, 1, 4), (-3, -2, 2, 5)))
    for mask in range(1, 1 << len(slots)):
        edges = {edge for bit, edge in enumerate(slots) if mask & (1 << bit)}
        check_graph(edges, stats)
    stats["exhaustive_nonempty_3x4_graphs"] = (1 << len(slots)) - 1
    for row_labels, col_labels in [
        ((0, 3, 9, 21), (0, 1, 4, 8, 15, 27)),
        ((-20, -7, 0, 4, 13), (-9, -4, 0, 7, 15)),
    ]:
        check_graph(set(product(row_labels, col_labels)), stats)
    stats["additional_full_graphs_with_irregular_coordinates"] = 2
    for name in (
        "graphs_with_splits", "proper_long_row_short_col", "proper_long_both",
        "light_selection_after_positive_removal", "heavy_threshold_exceeded",
    ):
        assert stats[name] > 0, name
    print(json.dumps(dict(stats), sort_keys=True))


if __name__ == "__main__":
    main()
