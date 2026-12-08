"""Minimum deterministic worst-case whole-row audits for a radius-two binary panel."""
from argparse import ArgumentParser
from functools import cache
from itertools import combinations, product


def first_failure(counts, threshold):
    return next((j for j, votes in enumerate(counts) if votes < threshold), len(counts))


def solve_order(words, threshold):
    """Return (optimum, clean-answer order, worst total cost by first discrepancy)."""
    times = len(words[0]) if words else 0
    if threshold < 0 or any(len(w) != times or set(w) - {'0', '1'} for w in words):
        raise ValueError("Use equal-length binary row strings and a nonnegative threshold")
    rows = tuple(tuple(int(bit) for bit in w) for w in words)
    size = len(rows)
    counts = tuple(sum(row[j] for row in rows) for j in range(times))
    proxy_h = first_failure(counts, threshold)
    row_ids = tuple(range(size))

    def clean_terminal(free):
        # For each common admissible mask, use the frozen sharp bounds.
        for k in range(min(2, len(free)) + 1):
            for mask in combinations(free, k):
                for j, c in enumerate(counts):
                    low = c - sum(rows[i][j] for i in mask)
                    if j < proxy_h and low < threshold:
                        return False
                    if j == proxy_h and low + k >= threshold:
                        return False
        return True

    @cache
    def worst_side(free, i):
        unpaid = tuple(r for r in free if r != i)
        maximum = 0
        for a in product((0, 1), repeat=times):
            if a == rows[i]:
                continue
            c = tuple(v + a[j] - rows[i][j] for j, v in enumerate(counts))
            h = first_failure(c, threshold)
            tight_pass = [j for j in range(h) if c[j] == threshold]
            almost_pass = h < times and c[h] + 1 == threshold
            pivots = sum(any(rows[r][j] for j in tight_pass) or
                         bool(almost_pass and not rows[r][h]) for r in unpaid)
            maximum = max(maximum, pivots)
        return maximum

    @cache
    def best(free):
        if clean_terminal(free):
            return 0, ()
        choices = []
        for i in free:
            next_free = tuple(r for r in free if r != i)
            future_cost, future_order = best(next_free)
            cost = 1 + max(future_cost, worst_side(free, i))
            choices.append((cost, (i,) + future_order))
        return min(choices)

    depth, order = best(row_ids)
    free = row_ids
    adverse_costs = []
    for step, i in enumerate(order, start=1):
        adverse_costs.append(step + worst_side(free, i))
        free = tuple(r for r in free if r != i)
    assert max([len(order)] + adverse_costs) == depth
    return depth, order, tuple(adverse_costs)


def margin_neighbors(rows, counts, threshold, h):
    """Interaction adjacency bitsets for a non-tight proxy at its first failure h."""
    neighbors = [0] * len(rows)

    def join_clique(t, vote):
        members = [i for i, row in enumerate(rows) if row[t] == vote]
        clique = sum(1 << i for i in members)
        for i in members:
            neighbors[i] |= clique ^ (1 << i)

    # A passed column can lose the threshold only by losing both supporting votes.
    for t in range(h):
        if counts[t] == threshold + 1:
            join_clique(t, 1)
    # A failed column can instead pass only by converting both absent votes.
    if h < len(counts) and counts[h] == threshold - 2:
        join_clique(h, 0)
    return tuple(neighbors)


def interaction_design(words, threshold):
    """Compute both optimal prices with row subsets and without enumerating replies."""
    t = len(words[0]) if words else 0
    if threshold < 0 or any(len(w) != t or set(w) - {'0', '1'} for w in words):
        raise ValueError("Use equal-length binary row strings and a nonnegative threshold")
    rows = tuple(tuple(map(int, w)) for w in words)
    s = len(rows)
    ids = tuple(range(s))
    if threshold == 0 or threshold > s:
        return (), 0, ()
    counts = tuple(sum(row[j] for row in rows) for j in range(t))
    h = first_failure(counts, threshold)
    tight = any(c == threshold for c in counts[:h]) or (h < t and counts[h]+1 == threshold)
    if tight:
        return ids, s, ids

    neighbors = margin_neighbors(rows, counts, threshold, h)
    required = tuple(i for i in ids if neighbors[i])

    @cache
    def best(free):
        free_mask = sum(1 << i for i in free)
        if not any(neighbors[i] & free_mask for i in free):
            return 0, ()
        choices = []
        for i in free:
            unseen = tuple(r for r in free if r != i)
            later, order = best(unseen)
            unseen_neighbors = (neighbors[i] & free_mask).bit_count()
            choices.append((1 + max(unseen_neighbors, later), (i,) + order))
        return min(choices)

    d, order = best(required)
    return required, d, order


def self_test():
    # This direct game solver enumerates actual truth tables and replies.
    import sys
    from pathlib import Path
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from game_checks import AuditGame, row_word
    from random import Random

    def check(panel, t, q):
        words = [row_word(row, t) for row in panel]
        game = AuditGame(panel, t, q, 2)
        depth, _, _ = solve_order(words, q)
        required, reduced, _ = interaction_design(words, q)
        assert reduced == depth == game.solve(game.full)[0], (words, q)
        assert required == game.fixed(), (words, q)

        rows = [tuple(map(int, word)) for word in words]
        counts = [sum(row[j] for row in rows) for j in range(t)]
        h = first_failure(counts, q)
        if any(c == q for c in counts[:h]) or (h < t and counts[h] == q-1):
            return 0
        # Independent edge oracle: overwrite BOTH entire rows, compute the
        # actual new H, and compare all edges (not just the two optimal prices).
        adverse = tuple(int(j >= h) for j in range(t))
        reference = [0] * len(rows)
        for i, r in combinations(range(len(rows)), 2):
            truth = list(rows)
            truth[i] = truth[r] = adverse
            new_counts = [sum(row[j] for row in truth) for j in range(t)]
            if first_failure(new_counts, q) != h:
                reference[i] |= 1 << r
                reference[r] |= 1 << i
        assert margin_neighbors(rows, counts, q, h) == tuple(reference), (words, q)
        return 1

    tested = graph_checks = 0
    for s, t in ((1, 0), (1, 2), (2, 2), (3, 2), (2, 3)):
        for panel in product(range(1 << t), repeat=s):
            for q in range(s + 2):
                graph_checks += check(panel, t, q)
                tested += 1
    print(f"Small panels: {tested} fixed/adaptive cross-checks; "
          f"{graph_checks} non-tight full graph comparisons.")

    rng = Random(20261208)
    graph_checks = 0
    for _ in range(80):
        s, t = rng.randint(4, 6), rng.randint(2, 3)
        panel = tuple(rng.randrange(1 << t) for _ in range(s))
        graph_checks += check(panel, t, rng.randint(1, s))
    print(f"Seed 20261208, 80 larger panels (4..6 rows, 2..3 ages): "
          f"80 fixed/adaptive cross-checks; {graph_checks} non-tight full graph comparisons.")


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--rows', nargs='+', help='one binary string per source; earliest age on left')
    parser.add_argument('--threshold', type=int, default=1)
    args = parser.parse_args()
    if args.rows:
        required, depth, order = interaction_design(args.rows, args.threshold)
        print(f"Unique minimal preselected rows (0-based): {required}")
        print(f"Optimal worst case: {depth} audits")
        print(f"Query order while all replies match the proxy (0-based): {order}")

    else:
        self_test()
