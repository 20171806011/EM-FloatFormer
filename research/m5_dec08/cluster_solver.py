"""Exact polynomial solver when each plan's conflict graph is a union of cliques.

Input table[q][a][h] consists of integer offsets. For non-cluster input
return a three-history witness, so failure of the fast path is recognizable.
For feasible input the encoder stores only the label, before the query.
"""
from argparse import ArgumentParser
from collections import deque
from itertools import combinations, product
import json
import sys

PLANS = tuple(product(range(2), repeat=2))


def clusters(table, gap):
    """Component IDs, or an induced path (plan, x, y, z) witnessing failure."""
    if gap < 1 or len(table) != 2 or any(len(menu) != 2 for menu in table):
        raise ValueError("expected a positive gap and two queries with two actions")
    size = len(table[0][0])
    if any(len(column) != size for menu in table for column in menu):
        raise ValueError("column lengths differ")
    classes = []
    for index, plan in enumerate(PLANS):
        rows = [tuple(any(abs(table[q][plan[q]][x] - table[q][plan[q]][y]) < gap
                          for q in range(2)) for y in range(size)) for x in range(size)]
        ids = {}
        group = [ids.setdefault(row, len(ids)) for row in rows]
        for x, y in combinations(range(size), 2):
            if rows[x][y] and group[x] != group[y]:
                z = next(z for z in range(size) if rows[x][z] != rows[y][z])
                path = (z, x, y) if rows[x][z] else (x, y, z)
                return None, (index, *path)
        classes.append(group)
    return classes, None


def allocate(classes, copies):
    """Capacitated matching via alternating paths, with explicit local labels."""
    size = len(classes[0])
    owners = {}
    assigned = {}
    for start in range(size):
        queue = deque([start])
        parent = {}
        free = None
        while queue and free is None:
            x = queue.popleft()
            for p in range(4):
                cell = (p, classes[p][x])
                if cell in parent:
                    continue
                parent[cell] = x
                group = owners.setdefault(cell, set())
                if len(group) < copies[p]:
                    free = cell
                    break
                queue.extend(sorted(group))
        if free is None:
            # The reachable histories have fewer neighboring slots than their count.
            reached = {start}.union(*(owners[cell] for cell in parent))
            capacity = sum(copies[p] for p, _ in parent)
            assert capacity < len(reached)
            return None, (sorted(reached), capacity)
        while free is not None:
            x = parent[free]
            previous = assigned.get(x)
            owners[free].add(x)
            assigned[x] = free
            if previous is not None:
                owners[previous].remove(x)
            free = previous
    encoder = [None] * size
    for (p, _), group in owners.items():
        for ordinal, x in enumerate(sorted(group)):
            encoder[x] = (p, ordinal)
    return encoder, None


def allocations(total):
    for aa in range(total + 1):
        for ab in range(total - aa + 1):
            for ba in range(total - aa - ab + 1):
                yield aa, ab, ba, total - aa - ab - ba


def solve(table, gap):
    classes, path = clusters(table, gap)
    if path is not None:
        return {"open_path": path}
    size = len(classes[0])

    def with_budget(total):
        for counts in allocations(total):
            encoder, _ = allocate(classes, counts)
            if encoder is not None:
                return {"messages": total, "counts": counts, "encoder": encoder}
        return None

    lo, hi = -1, size
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if with_budget(mid) is None:
            lo = mid
        else:
            hi = mid
    return with_budget(hi)


def valid(table, gap, encoder):
    return all(encoder[x] != encoder[y] or all(
        abs(table[q][PLANS[encoder[x][0]][q]][x] - table[q][PLANS[encoder[x][0]][q]][y]) >= gap
        for q in range(2)) for x, y in combinations(range(len(encoder)), 2))


def self_check():
    from check import cell_plan, min_partition

    # Every (ordered) quadruple of the five different partitions on three rows,
    # realized by integer columns. Include both guard gaps as separate tests.
    columns = ((0, 0, 0), (0, 0, 2), (0, 2, 0), (0, 2, 2), (0, 2, 4))
    passed, rejected = 0, 0
    for col in product(columns, repeat=4):
        table = (col[:2], col[2:])
        for gap in (1, 2):
            result = solve(table, gap)
            if "open_path" in result:
                p, x, y, z = result["open_path"]
                def clash(u, v):
                    return any(abs(table[q][PLANS[p][q]][u] - table[q][PLANS[p][q]][v]) < gap
                               for q in range(2))
                assert clash(x, y) and clash(y, z) and not clash(x, z)
                rejected += 1
            else:
                optimum = len(min_partition(3, lambda s: cell_plan(table, s, gap) is not None))
                assert result["messages"] == optimum and valid(table, gap, result["encoder"])
                passed += 1
    four_zones = {}
    for width in (1, 2, 3, 4, 8, 16):
        table = tuple(tuple(tuple(2 * (zone * width + (i if PLANS[zone][q] == a else 0))
                                  for zone in range(4) for i in range(width))
                            for a in range(2)) for q in range(2))
        result = solve(table, 2)
        assert result["messages"] == min(4, width) and valid(table, 2, result["encoder"])
        classes, _ = clusters(table, 2)
        fixed = [max(groups.count(g) for g in set(groups)) for groups in classes]
        assert fixed == [width] * 4
        four_zones[str(width)] = {"optimum": result["messages"], "any_fixed_plan": width}
    return {"agree_with_subset_dp": passed, "verified_open_paths": rejected,
            "four_zones": four_zones}


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--gap", type=int, choices=(1, 2), default=2)
    parser.add_argument("--self-check", action="store_true")
    args = parser.parse_args()
    if args.self_check:
        result = self_check()
    else:
        rows = json.load(sys.stdin)
        if not isinstance(rows, list) or any(
                not isinstance(row, list) or len(row) != 4 or
                any(type(value) is not int for value in row) for row in rows):
            parser.error("expected JSON rows of four integer starts")
        table = tuple(tuple(tuple(row[2*q+a] for row in rows)
                            for a in range(2)) for q in range(2))
        result = solve(table, args.gap)
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
