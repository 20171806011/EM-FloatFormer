"""Exact finite checks independent of Lean or any external solver."""
from collections import Counter
from functools import cache
from itertools import product, permutations, combinations
from math import comb
from pathlib import Path
import json
import re

if not __debug__:
    raise RuntimeError("Python assertions disabled")


def bit(i):
    return 1 << i


def union(xs):
    v = 0
    for x in xs:
        v |= x
    return v


def labels(p, s, a, b, live):
    return s ^ (live and ((a ^ b) == p))


def margins():
    profiles = []
    blinded = points = contrasts = 0
    for p in (0, 1):
        cells = {(s, a, b, l): labels(p, s, a, b, l)
                 for s, a, b, l in product(range(2), repeat=4)}
        points += len(cells)
        rows = []
        for s, row, fixed in product(range(2), repeat=3):
            profile = []
            for live in (0, 1):
                ys = [y for (t, a, b, l), y in cells.items()
                      if (s, fixed, live) == (t, a if row else b, l)]
                assert len(ys) == 2
                profile.extend([sum(ys), ys.count(s)])
                blinded += 1
            assert profile[0]+profile[2] == (1, 3)[s]
            assert profile[1]+profile[3] == 3
            rows.append(profile)
        profiles.append(rows)
        for deploy in range(4):
            out = {(s, a, b, l): s ^ (l & (deploy >> (a ^ b)))
                   for s, a, b, l in cells}
            assert all(out[x] == y for x, y in cells.items() if x[0] == y) == (
                not deploy & bit(1-p))
            assert (out == cells) == (deploy == bit(p))
            contrasts += 1
    assert profiles[0] == profiles[1]
    return dict(raw_labels=points, conditional_lines=blinded, patch_tables=contrasts)


def threshold(d, masks, e):
    # Exhaust every fixed order, computing the cut expression.
    costs = []
    for order in permutations(range(d)):
        left = (1 << d) - 1
        current = 0
        for k, i in enumerate(order):
            pending = sum(bool(M & left) for M in masks)
            current = max(current, (2*e+1)*(k+1)+pending-1)
            left ^= bit(i)
        costs.append(current)
    return min(costs), max(costs)


def game(d, masks, e):
    # State=(per-address (zeros,ones) already seen, jobs already repaired).
    # No deadline formula or preselected order in this minimax recursion.
    m = len(masks)
    full = (1 << m)-1
    direction = [sum(bit(j) for j, M in enumerate(masks) if (M & z).bit_count() & 1)
                 for z in range(1 << d)]
    checked = 0

    @cache
    def possibilities(h):
        nonlocal checked
        worlds = [z for z in range(1 << d)
                  if all(pair[1-((z >> i) & 1)] <= e for i, pair in enumerate(h))]
        assert worlds
        varying = union(direction[z] ^ direction[worlds[0]] for z in worlds)
        safe = full ^ varying
        free = sum(bit(i) for i, pair in enumerate(h) if max(pair) <= e)
        # Check the permission theorem against all compatible mechanisms.
        assert safe == sum(bit(j) for j, M in enumerate(masks) if not M & free)
        checked += 1
        return safe, free

    @cache
    def play(h, done):
        safe, unknown = possibilities(h)
        assert done & ~safe == 0
        if not unknown:
            return m - done.bit_count()
        # Reading a known coordinate or idling can be replaced by reading
        # another unresolved coordinate and ignoring that new answer.
        best = 10**6
        for i in range(d):
            if not unknown & bit(i):
                continue
            # Both responses are feasible until this address is certified.
            worst = 0
            for b in (0, 1):
                c = list(h[i])
                c[b] += 1
                new = h[:i]+(tuple(c),)+h[i+1:]
                now, _ = possibilities(new)
                actions = [done] + [done | bit(j) for j in range(m)
                                    if now & bit(j) and not done & bit(j)]
                worst = max(worst, min(play(new, y) for y in actions))
            best = min(best, worst)
        return 1+best

    value = play(((0, 0),)*d, 0)
    states = play.cache_info().currsize
    play.cache_clear()
    possibilities.cache_clear()
    return value, states, checked


def small_games():
    cases = Counter()
    states = permissions = order_matters = 0
    for d in (1, 2, 3):
        for m in (1, 2, 3):
            for masks in product(range(1, 1 << d), repeat=m):
                if union(masks) != (1 << d) - 1:
                    continue
                for e in ((0, 1, 2) if d <= 2 else (0, 1)):
                    value, visited, seen = game(d, masks, e)
                    lo, hi = threshold(d, masks, e)
                    assert value == lo
                    states += visited
                    permissions += seen
                    cases[e] += 1
                    order_matters += hi > lo
    return dict(cases_by_e=dict(cases), game_states=states,
                permission_comparisons=permissions, nonconstant_order_costs=order_matters)


def graph(name):
    if name == "ring32":
        graph_rows = [{(i+k) % 32 for k in (-2, -1, 1, 2, 16)} for i in range(32)]
        c = 5
    else:
        names = [0, 3, 5, 9, 17]
        for parity in (0, 1):
            names += [x for x in range(32) if x not in names and x.bit_count() % 2 == parity]
        assert len(set(names)) == 32
        graph_rows = [{names.index(y ^ bit(j)) for j in range(5)} for y in names]
        c = 6
    # The graph formula, not the Lean table, is the source for these checks.
    records = Path("GraphFacts.lean").read_text().split("def "+name+" ")[1].split("theorem")[0]
    assert graph_rows == [set(map(int, x.split(","))) for x in re.findall(r"\{([\d,]+)\}", records)]
    seen = {0}
    for _ in range(32):
        seen |= set().union(*(graph_rows[x] for x in seen))
    assert len(seen) == 32
    for i, N in enumerate(graph_rows):
        assert i not in N and len(N) == 5
        assert {x for x, H in enumerate(graph_rows) if i in H} == N
    for m in range(32):
        assert len(set().union(*graph_rows[:m+1])-set(range(m))) <= c+2*m
    if name == "cube32":
        for i, j in combinations(range(32), 2):
            assert len(graph_rows[i] | graph_rows[j]) >= (10 if j in graph_rows[i] else 8)
    return graph_rows, c


def gf2rank(rows):
    basis = {}
    for row in rows:
        while row:
            leading = row.bit_length()-1
            if leading not in basis:
                basis[leading] = row
                break
            row ^= basis[leading]
    return len(basis)


def mix(rows, word):
    return sum(bit(i) for i, support in enumerate(rows) if (support & word).bit_count() % 2)


def replay(rows, order, deployed):
    d = len(rows)
    full = bit(d)-1
    tests = 0
    truth_words = [0, full, full//3] + [bit(i) for i in range(d)]
    for z in truth_words:
        wanted = mix(rows, z)
        assert mix(rows, wanted) == z
        for offset in range(4):
            k = up = solved = 0
            decisions = {}
            corrected = 0
            for t in range(1, max(deployed)+1):
                if t <= 3*d:
                    address, r = divmod(t-1, 3)
                    i = order[address]
                    if r == 0:
                        k = 0
                    k += ((z >> i) & 1) ^ ((i+offset) % 4 == r)
                    if r == 2:
                        solved |= bit(i)
                        if k >= 2:
                            up |= bit(i)
                if t in deployed:
                    j = deployed[t]
                    assert not rows[j] & ~solved
                    val = (up & rows[j]).bit_count() % 2
                    assert val == ((wanted >> j) & 1) and j not in decisions
                    decisions[j] = val
                    physical = bit(2*j+val)
                    assert not corrected & physical
                    corrected |= physical
            assert len(decisions) == d and up == z and corrected.bit_count() == d
            tests += 1
    return tests


def matched(name, b):
    N, c = graph(name)
    d = b*32
    gmask = [((1 << b)-1) << (b*x) for x in range(32)]
    rows = [bit(i) | union(gmask[y] for y in N[i//b]) for i in range(d)]
    cols = [sum(bit(j) for j, row in enumerate(rows) if row & bit(i)) for i in range(d)]
    assert rows == cols and all(row.bit_count() == 5*b+1 for row in rows)
    rank = gf2rank(rows)
    assert rank == d
    # Direct chronological replay: no deadline expression used for scheduling.
    order = list(reversed(range(d)))
    waiting = set(range(d))
    deployed = {}
    t = solved = 0
    while waiting:
        t += 1
        if t <= 3*d and t % 3 == 0:
            solved |= bit(order[t//3-1])
        ready = [j for j in waiting if not rows[j] & ~solved]
        if ready:
            choose = min(ready)
            deployed[t] = choose
            waiting.remove(choose)
    assert t == 3*d+c*b
    tests = replay(rows, order, deployed)
    result = dict(b=b, rank=rank, support_size=5*b+1,
                  polls=3*d, optimal_ticks=t, complete_noisy_runs=tests)
    # Independent lower: min debt among all concrete suffixes of the needed size.
    if b == 2:
        q = 1 if c == 5 else b+1
        candidates = debt_min = 0
        for suffix in combinations(range(d), q):
            debt = union(cols[i] for i in suffix).bit_count()
            if not candidates or debt < debt_min:
                debt_min = debt
            candidates += 1
        assert candidates == comb(d, q)
        assert 3*(d-q+1)+debt_min-1 == t
        result.update(suffix_length=q, suffixes=candidates, minimum_pending=debt_min)
    return result


def noise():
    cases = 0
    for e in range(5):
        for z in (0, 1):
            for count in range(e+1):
                for corrupt in combinations(range(2*e+1), count):
                    votes = [z ^ (r in corrupt) for r in range(2*e+1)]
                    assert (sum(votes) > e) == z
                    cases += 1
        zero = [1]*e + [0]*(e+1)
        one = [1]*e + [0]*e + [1]
        assert zero[:-1] == one[:-1] and sum(zero) == one.count(0) == e
    return cases


if __name__ == "__main__":
    print(json.dumps(dict(margins=margins(), legal_vote_words=noise(), minimax=small_games(),
                          **{s: [matched(s, b) for b in (2, 4, 8)]
                             for s in ("ring32", "cube32")}), sort_keys=True, indent=2))
