"""Two late queries, two actions each, one shared bit.

Rows have four integer starts in (q0a0,q0a1,q1a0,q1a1) order. A literal
with number 2*i+b asserts that row i receives label b. The returned JSON
contains a legal protocol, or two opposite paths for each of ten plan pairs.
Standard-library Python; no SAT package. See OneBit.lean and SCC.lean.
"""

from argparse import ArgumentParser
from collections import deque
from itertools import combinations, combinations_with_replacement, product
import json
import random
import sys


PLANS = tuple(product(range(2), repeat=2))
PAIRS = tuple(combinations_with_replacement(PLANS, 2))


def validate_table(rows, gap):
    if type(gap) is not int or gap < 0:
        raise ValueError("gap must be a nonnegative integer")
    if any(len(row) != 4 or any(type(x) is not int for x in row) for row in rows):
        raise ValueError("each row must contain four integer starts")


def conflict(first, second, plan, gap):
    return any(abs(first[2*q + a] - second[2*q + a]) < gap
               for q, a in enumerate(plan))


def implication_graph(rows, gap, plans):
    graph = [[] for _ in range(2*len(rows))]
    reverse = [[] for _ in graph]
    for i, j in combinations(range(len(rows)), 2):
        for b, plan in enumerate(plans):
            if conflict(rows[i], rows[j], plan, gap):
                for x, y in ((i, j), (j, i)):
                    source, target = 2*x + b, 2*y + 1-b
                    graph[source].append(target)
                    reverse[target].append(source)
    return graph, reverse


def scc_ranks(graph, reverse):
    """Iterative Kosaraju, numbering SCCs in topological order."""
    seen = [False] * len(graph)
    finished = []
    for start in range(len(graph)):
        if seen[start]:
            continue
        seen[start] = True
        stack = [(start, iter(graph[start]))]
        while stack:
            node, edges = stack[-1]
            neighbor = next(edges, None)
            if neighbor is None:
                finished.append(node)
                stack.pop()
            elif not seen[neighbor]:
                seen[neighbor] = True
                stack.append((neighbor, iter(graph[neighbor])))
    ranks = [-1] * len(graph)
    next_rank = 0
    for start in reversed(finished):
        if ranks[start] != -1:
            continue
        ranks[start] = next_rank
        pending = [start]
        while pending:
            node = pending.pop()
            for neighbor in reverse[node]:
                if ranks[neighbor] == -1:
                    ranks[neighbor] = next_rank
                    pending.append(neighbor)
        next_rank += 1
    return ranks


def path(graph, start, target):
    previous = {start: None}
    queue = deque([start])
    while queue:
        node = queue.popleft()
        if node == target:
            break
        for neighbor in graph[node]:
            if neighbor not in previous:
                previous[neighbor] = node
                queue.append(neighbor)
    if target not in previous:
        raise AssertionError("expected a path within one SCC")
    result = []
    node = target
    while node is not None:
        result.append(node)
        node = previous[node]
    return result[::-1]


def fixed_pair(rows, gap, plans):
    graph, reverse = implication_graph(rows, gap, plans)
    ranks = scc_ranks(graph, reverse)
    plan_data = [list(p) for p in plans]
    for i in range(len(rows)):
        if ranks[2*i] == ranks[2*i + 1]:
            return dict(plans=plan_data, row=i, forward=path(graph, 2*i, 2*i+1),
                        backward=path(graph, 2*i+1, 2*i))
    labels = [int(ranks[2*i] < ranks[2*i+1]) for i in range(len(rows))]
    return dict(plans=plan_data, labels=labels)


def decide_one_bit(rows, gap=1):
    """Return a certificate; signed starts are equivalent after translation."""
    validate_table(rows, gap)
    refutations = []
    for plans in PAIRS:
        result = fixed_pair(rows, gap, plans)
        if "labels" in result:
            return dict(sat=True, protocol=result)
        refutations.append(result)
    return dict(sat=False, refutations=refutations)


def solve_one_bit(rows, gap=1):
    """Return a pair of plans and a row-to-label assignment, or None."""
    return decide_one_bit(rows, gap).get("protocol")


def verify_certificate(rows, gap, answer):
    """Check local inequalities or literal paths, without running SCC."""
    validate_table(rows, gap)
    if answer["sat"]:
        code = answer["protocol"]
        plans, labels = code["plans"], code["labels"]
        if (len(plans) != 2 or any(tuple(p) not in PLANS for p in plans)
                or len(labels) != len(rows) or any(b not in (0, 1) for b in labels)):
            return False
        return all(labels[i] != labels[j] or
                   not conflict(rows[i], rows[j], plans[labels[i]], gap)
                   for i, j in combinations(range(len(rows)), 2))
    refutations = answer["refutations"]
    if len(refutations) != len(PAIRS):
        return False
    for pair, ref in zip(PAIRS, refutations):
        if tuple(map(tuple, ref["plans"])) != pair:
            return False
        row = ref["row"]
        if not 0 <= row < len(rows):
            return False
        for b, name in enumerate(("forward", "backward")):
            witness = ref[name]
            if not witness or witness[0] != 2*row+b or witness[-1] != 2*row+1-b:
                return False
            if any(not 0 <= v < 2*len(rows) for v in witness):
                return False
            for source, dest in zip(witness, witness[1:]):
                i, bit = divmod(source, 2)
                j, other = divmod(dest, 2)
                if i == j or bit == other or not conflict(rows[i], rows[j], pair[bit], gap):
                    return False
    return True


def exhaustive_one_bit(rows, gap):
    """Independent oracle: enumerate partitions; test whole cells per query."""
    for assignment in product(range(2), repeat=max(0, len(rows)-1)):
        labels = (0,) + assignment if rows else ()
        ok = True
        for b, q in product(range(2), repeat=2):
            cell = [row for row, label in zip(rows, labels) if label == b]
            ok = any(all(abs(x[c] - y[c]) >= gap for x, y in combinations(cell, 2))
                     for c in range(2*q, 2*q + 2))
            if not ok:
                break
        if ok:
            return True
    return False


def self_check():
    counts = {"corpus": 0, "sat": 0, "unsat": 0}

    def compare(rows, gap):
        answer = decide_one_bit(rows, gap)
        assert verify_certificate(rows, gap, answer)
        assert answer["sat"] == exhaustive_one_bit(rows, gap)
        counts["corpus"] += 1
        counts["sat" if answer["sat"] else "unsat"] += 1

    cube = tuple(product(range(2), repeat=4))
    for n in range(5):
        for rows in combinations(cube, n):
            for gap in (1, 2):
                compare(rows, gap)
    rng = random.Random(20261208)
    for _ in range(256):
        n = rng.randrange(1, 9)
        rows = [tuple(rng.randrange(-2, 5) for _ in range(4)) for _ in range(n)]
        compare(rows, rng.randrange(1, 4))
    five = [(1,2,0,0), (0,0,1,2), (3,4,5,5), (5,5,3,4), (2,3,2,3)]
    compare(five, 1)
    compare(five, 2)
    hard = decide_one_bit(five, 2)
    assert not hard["sat"]
    return dict(checked=counts, five_row_refutations=hard["refutations"])


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--gap", type=int, default=1)
    parser.add_argument("--self-check", action="store_true")
    args = parser.parse_args()
    if args.self_check:
        data = self_check()
    else:
        rows = json.load(sys.stdin)
        data = decide_one_bit(rows, args.gap)
        if not verify_certificate(rows, args.gap, data):
            raise AssertionError("invalid SCC certificate")
    print(json.dumps(data, ensure_ascii=False, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
