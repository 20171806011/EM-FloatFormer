#!/usr/bin/env python3
"""Exact zero-error whole-lineage audit games. Python 3.10+, standard library."""
import argparse
from functools import cache
from itertools import combinations, product
import json


def horizon(rows, times, threshold):
    for t in range(times):
        if sum((x >> t) & 1 for x in rows) < threshold:
            return t
    return times


def possible(rows, times, budget):
    """Each admissible world exactly once, by its exact support of changed rows."""
    for cost in range(min(budget, len(rows)) + 1):
        for changed in combinations(range(len(rows)), cost):
            alternatives = [[x for x in range(1 << times) if x != rows[i]] for i in changed]
            for replacements in product(*alternatives):
                world = list(rows)
                for i, value in zip(changed, replacements):
                    world[i] = value
                yield tuple(world)


class AuditGame:
    """Exponential reference solver. Each bit in state represents one possible world."""

    def __init__(self, rows, times, threshold, budget, worlds=None):
        self.proxy = tuple(rows)
        self.times = times
        if times < 0 or budget < 0 or any(not 0 <= x < 1 << times for x in rows):
            raise ValueError("Rows must fit the specified time grid and k must be nonnegative")
        self.worlds = list(possible(rows, times, budget) if worlds is None else worlds)
        self.outputs = [horizon(w, times, threshold) for w in self.worlds]
        self.full = (1 << len(self.worlds)) - 1
        self.groups = [{} for _ in rows]
        self.classes = {}
        for j, (world, h) in enumerate(zip(self.worlds, self.outputs)):
            bit = 1 << j
            self.classes[h] = self.classes.get(h, 0) | bit
            for i, value in enumerate(world):
                groups = self.groups[i]
                groups[value] = groups.get(value, 0) | bit
        self.solve = cache(self._solve)

    def labels(self, state):
        return tuple(h for h, cls in self.classes.items() if state & cls)

    def branches(self, state, row):
        return [(value, state & group) for value, group in self.groups[row].items()
                if state & group]

    def choices(self, state):
        for i in range(len(self.proxy)):
            children = self.branches(state, i)
            if len(children) >= 2:
                yield 1 + max(self.solve(child)[0] for _, child in children), i

    def _solve(self, state):
        if len(self.labels(state)) == 1:
            return 0, None
        return min(self.choices(state))

    def fixed(self):
        """Find the smallest row set hitting every pair with different outputs."""
        for size in range(len(self.proxy) + 1):
            for audits in combinations(range(len(self.proxy)), size):
                seen = {}
                for world, h in zip(self.worlds, self.outputs):
                    key = tuple(world[i] for i in audits)
                    if seen.setdefault(key, h) != h:
                        break
                else:
                    return audits
        raise AssertionError("Full row observation determines H")

    def policy(self, state):
        depth, row = self.solve(state)
        if depth == 0:
            return {"H": self.labels(state)[0]}
        return {"query": row, "depth": depth, "answers": {
            row_word(x, self.times): self.policy(child) for x, child in self.branches(state, row)
        }}


def row_word(value, times):
    return ''.join(str((value >> t) & 1) for t in range(times))


def incidence(n, edges):
    rows = [0] * n
    for t, (u, v) in enumerate(edges):
        assert 0 <= u < v < n
        rows[u] |= 1 << t
        rows[v] |= 1 << t
    return tuple(rows)


class GraphGame:
    """Ordered vertex-cover formula and the actual adaptive upper-bound policy."""
    def __init__(self, n, edges):
        self.n = n
        self.edges = tuple(edges)
        self.proxy = incidence(n, edges)
        self.neighbors = [set() for _ in range(n)]
        for u, v in edges:
            self.neighbors[u].add(v)
            self.neighbors[v].add(u)
        self.full = frozenset(range(n))
        self.solve = cache(self._solve)

    def _solve(self, remaining):
        choices = []
        for v in remaining:
            degree = len(self.neighbors[v] & remaining)
            if degree:
                clean_cost, _ = self.solve(remaining - {v})
                choices.append((1 + max(degree, clean_cost), v))
        return min(choices) if choices else (0, None)

    def order(self):
        remaining = self.full
        order = []
        while True:
            _, v = self.solve(remaining)
            if v is None:
                return tuple(order)
            order.append(v)
            remaining = remaining - {v}

    def run(self, world, order):
        seen = set()
        estimated = list(self.proxy)
        for v in order:
            seen.add(v)
            estimated[v] = world[v]
            if estimated[v] != self.proxy[v]:
                for u in self.neighbors[v] - seen:
                    estimated[u] = world[u]
                    seen.add(u)
                break
        return horizon(estimated, len(self.edges), 1), len(seen)


def deletion_worlds(graph):
    """Restricted adversary for independent lower bounds; all changed rows become zero."""
    active = [i for i, x in enumerate(graph.proxy) if x]
    for k in range(3):
        for deleted in combinations(active, k):
            truth = list(graph.proxy)
            for i in deleted:
                truth[i] = 0
            yield tuple(truth)


def small_general_check():
    # Independent feasibility by an explicit bounded-depth decision tree over tuples.
    def wins(panels, unused, queries, times, q):
        if len({horizon(w, times, q) for w in panels}) == 1:
            return True
        if not queries:
            return False
        for i in unused:
            answers = {}
            for w in panels:
                answers.setdefault(w[i], []).append(w)
            if all(wins(group, unused - {i}, queries - 1, times, q)
                   for group in answers.values()):
                return True
        return False

    count = 0
    for s in range(3):
        for t in range(3):
            all_worlds = list(product(range(1 << t), repeat=s))
            for p in all_worlds:
                for k in range(s + 1):
                    admissible = [w for w in all_worlds if sum(x != y for x,y in zip(w,p)) <= k]
                    for q in range(s + 2):
                        game = AuditGame(p,t,q,k)
                        assert sorted(game.worlds) == admissible
                        depth = next(d for d in range(s + 1)
                                     if wins(admissible, set(range(s)), d, t, q))
                        fixed = game.fixed()
                        different = [(a,b) for a,b in combinations(admissible, 2)
                                     if horizon(a,t,q) != horizon(b,t,q)]
                        exact = min(len(indices) for size in range(s + 1)
                                    for indices in combinations(range(s), size)
                                    if all(any(a[i] != b[i] for i in indices) for a,b in different))
                        assert (depth, exact) == (game.solve(game.full)[0], len(fixed))
                        count += 1
    print(f"Cartesian worlds, depth feasibility and pair hitting versus general solver: {count} cases")


def graph_check():
    restricted_count = full_count = 0
    for n in range(6):
        pairs = tuple(combinations(range(n), 2))
        for size in range(len(pairs) + 1):
            for edges in combinations(pairs, size):
                graph = GraphGame(n,edges)
                d,_ = graph.solve(graph.full)
                f = sum(bool(x) for x in graph.proxy)
                capacity = (d - 1) * (d + 2) // 2 if d else 0
                assert f <= capacity
                restricted = AuditGame(graph.proxy, size, 1, 2, deletion_worlds(graph))
                assert restricted.solve(restricted.full)[0] == d and len(restricted.fixed()) == f
                restricted_count += 1
                if n <= 4 and size <= 3:
                    game = AuditGame(graph.proxy, size, 1, 2)
                    assert game.solve(game.full)[0] == d and len(game.fixed()) == f
                    full_count += 1
    print(f"All simple labeled graphs n=0..5 versus row-deletion subgame: {restricted_count}")
    print(f"Full arbitrary-row minimax cross-check for n<=4 and edges<=3: {full_count}")


def stars(degrees):
    edges = []
    offset = 0
    for d in degrees:
        edges.extend((offset, offset+j) for j in range(1,d+1))
        offset += d+1
    return GraphGame(offset, edges)


def examples():
    examples = [
        ('house', [(0,1),(0,2),(0,4),(1,3),(2,4),(3,4)]),
        ('K(2,3)', [(0,1),(0,2),(0,3),(1,4),(2,4),(3,4)]),
    ]
    for name,edges in examples:
        graph = GraphGame(5,edges)
        ntests = actual_max = 0
        order = graph.order()
        for w in possible(graph.proxy, len(edges), 2):
            answer,cost = graph.run(w,order)
            assert answer == horizon(w, len(edges), 1)
            actual_max = max(cost,actual_max)
            ntests += 1
        lower = AuditGame(graph.proxy, len(edges), 1, 2, deletion_worlds(graph))
        root_costs = [v for v,_ in sorted(lower.choices(lower.full), key=lambda pair: pair[1])]
        assert actual_max == lower.solve(lower.full)[0] == graph.solve(graph.full)[0]
        print(f"{name}: row degrees={tuple(r.bit_count() for r in graph.proxy)}, "
              f"H0={len(edges)}, F={len(lower.fixed())}, D={actual_max}, clean order={order}, "
              f"first-query deletion lower bounds={root_costs}, arbitrary worlds replayed={ntests}")
    for degrees in [(1,), (1,1,1), (2,2,2), (4,1,1), (3,2,1), (4,3,2,1), (3,3,3)]:
        graph = stars(degrees)
        d,_ = graph.solve(graph.full)
        formula = max(j+r for j,r in enumerate(sorted(degrees,reverse=True), 1))
        assert d == formula
        order = graph.order()
        # Replay each deletion-world; the failure possibilities use at most two rows.
        worst = 0
        for w in deletion_worlds(graph):
            answer,cost = graph.run(w,order)
            assert answer == horizon(w,len(graph.edges),1)
            worst = max(worst,cost)
        assert worst == d
        print(f"Stars {degrees}: F={graph.n}, D={d}, clean order={order}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rows', nargs='*', help='proxy rows as binary strings, earliest bit first')
    parser.add_argument('--times', type=int, help='optional number of times (also for zero rows)')
    parser.add_argument('--threshold', type=int, default=1)
    parser.add_argument('--budget', type=int, default=2)
    parser.add_argument('--policy', action='store_true', help='print the full optimal decision tree')
    args = parser.parse_args()
    if args.rows is None:
        small_general_check()
        graph_check()
        examples()
        print('All checks passed.')
        return
    times = args.times
    if times is None:
        times = len(args.rows[0]) if args.rows else 0
    if any(len(x) != times or set(x)-set('01') for x in args.rows):
        parser.error('all rows must be binary strings of the declared length')
    rows = [int(x[::-1], 2) if x else 0 for x in args.rows]
    game = AuditGame(rows, times, args.threshold, args.budget)
    print(f"worlds={len(game.worlds)}, H={sorted(game.labels(game.full))}, "
          f"minimum preselection={game.fixed()}, adaptive depth={game.solve(game.full)[0]}")
    if len(game.labels(game.full)) > 1:
        print("First query -> worst-case cost, including that query:",
              {i: cost for cost,i in game.choices(game.full)})
    if args.policy:
        print(json.dumps(game.policy(game.full), indent=2))


if __name__ == '__main__':
    main()
