"""Exact board and information tree checks. Standard library; no solver dependency."""
from collections import Counter
from itertools import product
import json

if not __debug__:
    raise RuntimeError("assertions disabled")


def bit(i):
    return 1 << i


def ceiling(n, b):
    return (n+b-1)//b


def members(S):
    while S:
        i = S & -S
        yield i.bit_length()-1
        S -= i


def width(S):
    active = 0
    w0 = (S & -S).bit_length()-1
    for w in members(S):
        active |= w ^ w0
    return active.bit_count()


def ideal(m, w):
    return sum(bit(2*i+((w >> i) & 1)) for i in range(m))


class Boards:
    """One bit per physical board, including both-on and both-off rows."""
    def __init__(self, m):
        self.m = m
        self.size = bit(2*m)
        self.all = bit(self.size)-1
        self.lo = [(bit(i), self.all//(bit(bit(i))+1)) for i in range(2*m)]
        self.strict = {}

    def pred(self, states, b):
        # Dilate b times by one physical flip. Starting with states also
        # permits idle slots. Each iteration reads the previous set only.
        for _ in range(b):
            if states in (0, self.all):
                return states
            nxt = states
            for step, mask in self.lo:
                nxt |= ((states & mask) << step) | ((states >> step) & mask)
            states = nxt
        return states

    def protected(self, S):
        if S not in self.strict:
            allowed = self.all
            for w in members(S):
                allowed &= ideal(self.m, w)
            assert S
            # Enumerate all subboards of the intersection.
            states = 1
            q = allowed
            while q:
                states |= bit(q)
                q = (q-1) & allowed
            self.strict[S] = states
        return self.strict[S]


def all_radii(m):
    engine = Boards(m)
    n = bit(m)
    # Direct Hamming distance from every physical board to every target.
    balls = []
    for w in range(n):
        target = ideal(m, w)
        row = []
        for r in range(m+1):
            direct = sum(bit(q) for q in range(engine.size) if (q ^ target).bit_count() <= r)
            assert direct == engine.pred(bit(target), r)
            row.append(direct)
        balls.append(row)
    count = bit(n)
    rad = bytearray(count)
    dims = [width(S) for S in range(count)]
    one_hot_only = sum(bit(ideal(m, w)) for w in range(n))
    differ = 0
    for S in range(1, count):
        for r in range(m+1):
            centers = engine.all
            for w in members(S):
                centers &= balls[w][r]
            if centers:
                rad[S] = r
                differ += not bool(centers & one_hot_only)
                break
        else:
            raise AssertionError("no center at ambient radius")
        assert rad[S] <= dims[S]
        assert (rad[S] == 0) == (S.bit_count() == 1)
    universal = {}
    masks = {}
    for b in range(1, m+2):
        ok = bytearray(count)
        ok[0] = 1
        for S in range(1, count):
            own = ceiling(rad[S], b) == ceiling(dims[S], b)
            ok[S] = own and all(ok[S ^ bit(w)] for w in members(S))
        universal[b] = sum(ok)-1
        masks[b] = ok
    for b, lo in masks.items():
        for k, hi in masks.items():
            if k % b == 0:
                assert all(a <= c for a, c in zip(lo, hi))
    if m == 4:
        # The same three words are not free at 1, free at 2, not free at 3.
        S = bit(3) | bit(4) | bit(8)
        assert [masks[b][S] for b in (1, 2, 3)] == [0, 1, 0]
    return dict(m=m, supports=count-1, physical_boards=engine.size,
                no_best_center_is_a_direction_word=differ, abundant_safe=universal,
                radius_histogram=dict(Counter(rad[1:])))


def oracle(engine, tapes, T, b):
    """Return terminal-only, protected, and independent prefix test.
    At depth t, each possible next symbol is received BEFORE selecting
    that edge's next board. Repeated goals and overlapping supports allowed.
    """
    m = engine.m
    def recurse(items, t):
        S = 0
        for w, _ in items:
            S |= bit(w)
        width_ok = width(S) <= b*(T-t)
        if t == T:
            ans = bit(ideal(m, items[0][0])) if S.bit_count() == 1 else 0
            return ans, ans, width_ok
        branches = {}
        for item in items:
            branches.setdefault(item[1][t], []).append(item)
        loose = engine.all
        safe = engine.protected(S)
        for group in branches.values():
            end, keep, small = recurse(group, t+1)
            loose &= engine.pred(end, b)
            safe &= engine.pred(keep, b)
            width_ok &= small
        assert (safe & ~loose) == 0
        return loose, safe, width_ok
    a, c, d = recurse(tapes, 0)
    result = bool(a & 1), bool(c & 1), d and m <= b*T
    assert result[1] == result[2]
    return result


def tiny(m, k, T):
    engine = Boards(m)
    leaves = tuple(product(range(k), repeat=T))
    counts = Counter()
    for code in product(range(-1, bit(m)), repeat=len(leaves)):
        items = [(w, leaf) for w, leaf in zip(code, leaves) if w >= 0]
        if not items:
            continue
        counts["trees"] += 1
        if len(set(w for w,_ in items)) < len(items):
            counts["repeated_goals"] += 1
        for b in range(1, m+2):
            end, safe, _ = oracle(engine, items, T, b)
            counts["comparisons"] += 1
            counts["strictly_feasible"] += safe
            counts["terminal_not_strict"] += end and not safe
    # One indistinguishable, inconsistent leaf makes both exact goals impossible.
    if m:
        bad = [(0, leaves[0]), (1, leaves[0])]
        assert oracle(engine, bad, T, m) == (False, False, False)
    return dict(m=m, alphabet=k, ticks=T, **dict(counts))


def fork_run(L, k, batches, full):
    # Group A lights its L-1 low coordinates; B,C the two high singletons.
    m, D = L+1, 3*(L+1)+1
    group = [bit(m-2)-1, bit(m-2), bit(m-1)]
    code = [(1,0), (0,1), (0,0)] if k == 2 else [(0,0), (1,1), (2,2)]
    engine = Boards(m)
    tapes = []
    for w in (range(bit(m)) if full else group):
        obs = [0]*(D+m+2)
        if w in group:
            obs[0] = 1
            obs[D], obs[D+1] = code[group.index(w)]
        else:
            obs[1:m+1] = [(w >> j) & 1 for j in range(m)]
        assert set(obs) <= set(range(k))
        tapes.append((w, obs))
    assert len({tuple(obs[:D]) for w, obs in tapes if w in group}) == 1
    assert len({tuple(obs[:D+2]) for _, obs in tapes}) == len(tapes)
    results = []
    for b in batches:
        # All earlier horizons contain a non-singleton terminal leaf.
        # Check every deadline from D through a padded feasible deadline.
        tail = [oracle(engine, tapes, D+i, b)[:2] for i in range(0, ceiling(m, b)+3)]
        end, strict = (next(i for i, pair in enumerate(tail) if pair[p]) for p in (0,1))
        assert tail == [(i>=end, i>=strict) for i in range(len(tail))]
        assert end == max(2 if k == 2 else 1, ceiling(L, b))
        assert strict == max(2 if k == 2 else 1, ceiling(m, b))
        assert (end < strict) == (L % b == 0 and (k >= 3 or 2*b <= L))
        results.append(dict(b=b, terminal=D+end, protected=D+strict))
    return dict(m=m, alphabet=k, cutoff=D, group=group, tags=code,
                full_cube=full, goals=len(tapes), physical_boards=engine.size,
                outcome=results)


def main():
    radii = [all_radii(m) for m in range(5)]
    tiny_rows = [tiny(m, 2, 2) for m in range(4)] + [tiny(4, 3, 1)]
    wires = [
        fork_run(2, 3, [1,2,3], True),
        fork_run(3, 3, [1,2,3,4], True),
        fork_run(4, 2, [2,3,4], True),
        fork_run(8, 2, [2,3,4], False),
    ]
    assert sum(row['supports'] for row in radii) == 65809
    print(json.dumps(dict(physical_radii=radii, tiny=tiny_rows, fork_wires=wires),
                     indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
