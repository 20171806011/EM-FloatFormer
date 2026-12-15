from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
import json

def costs(worlds, n):
    @lru_cache(None)
    def visit(indices):
        table = [worlds[i] for i in indices]
        if len({decision for _, decision in table}) == 1:
            return 0
        choices = []
        for j in range(n):
            g = [tuple(i for i in indices if worlds[i][0][j] == v) for v in (0, 1)]
            if all(g):
                choices.append(1 + max(visit(rows) for rows in g))
        return min(choices)
    def projection_always_decides(subset):
        seen = {}
        for bits, ans in worlds:
            sig = tuple(bits[j] for j in subset)
            if sig in seen and seen[sig] != ans:
                return False
            seen[sig] = ans
        return True
    all_indices = tuple(range(len(worlds)))
    return visit(all_indices), next(k for k in range(n+1)
                 if any(projection_always_decides(t) for t in combinations(range(n), k)))

checked = 0
for n in range(7):
    cube = list(product((0, 1), repeat=n))
    for weights in combinations_with_replacement(range(1, 5), n):
        totals = [sum(x*w for x, w in zip(bits, weights)) for bits in cube]
        for threshold in range(sum(weights)+2):
            ys = [int(z >= threshold) for z in totals]
            relevant = sum(any(ys[i] != ys[i ^ (1 << j)] for i in range(1 << n)) for j in range(n))
            assert costs(tuple(zip(cube, ys)), n) == (relevant, relevant)
            checked += 1
worlds = tuple((abc, sum(abc) >= 2) for abc in product((0, 1), repeat=3) if abc[1] <= abc[2])
assert costs(worlds, 3) == (2, 3)
for (a,b,c), y in worlds:
    assert y == (c if a else b)
print(json.dumps({"unit_cost_full_cube_thresholds_checked": checked,"promised_adaptive_depth":2,
                  "promised_fixed_query_count":3},sort_keys=True))
