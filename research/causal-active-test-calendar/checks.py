"""Two independent exact finite solvers: full lamp boards vs. support widths.

Selectors are encoded as integers; test masks are subsets of latent worlds.
A real all-negative test is integer 0; it is NOT the free idle None.
Costs are worst realized reads, never counts of distinct tests or answer bits.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
import json

if not __debug__:
    raise RuntimeError("Python assertions disabled")

INF = 10**9  # impossible; every calendar checked below has < 1000 ticks


def indices(S):
    while S:
        b = S & -S
        yield b.bit_length()-1
        S ^= b


def choices(n):
    return tuple(tuple(indices(S)) for S in range(1 << n))


def optional(menus):
    return tuple((None,)+tuple(row) for row in menus)


def fixed(menus):
    for seq in product(*optional(menus)):
        yield tuple((a,) for a in seq)


def installed(menus):
    # Installing a test instead of an empty socket never hurts: skip is free.
    for seq in product(*(row or (None,) for row in menus)):
        yield tuple((None,) if a is None else (None, a) for a in seq)


def ideal(d, w):
    return sum(1 << (2*j + ((w >> j) & 1)) for j in range(d))


@lru_cache(None)
def geometry(d):
    count = 1 << (2*d)  # every board, including every 00 and 11 row
    universe = (1 << count) - 1
    shifts = [(1 << j, universe // ((1 << (1 << j))+1)) for j in range(2*d)]

    @lru_cache(8192)
    def expand(M, u):
        # Preimage under <=u bit flips, computed without any target formula.
        if not u or not M or M == universe:
            return M
        A = expand(M, u-1)
        ans = A
        for step, low in shifts:
            ans |= ((A & low) << step) | ((A >> step) & low)
        return ans

    @lru_cache(512)
    def guard(w, L):
        target = ideal(d, w)
        return sum(1 << q for q in range(count) if (q & ~target).bit_count() <= L)

    if d <= 3:
        for x in range(count):
            for u in range(2*d+2):
                assert expand(1 << x, u) == sum(
                    1 << y for y in range(count) if (x ^ y).bit_count() <= u)
    return universe, expand, guard


def machines(d, goals, pulses):
    """The two recursions share only the instance and integer test masks."""
    assert all(0 <= w < 1 << d for w in goals) and goals
    assert len(pulses) < 1000
    total = len(pulses)
    prior = (1 << len(goals))-1
    universe, expand, guard = geometry(d)

    @lru_cache(2048)
    def width(S):
        low, high = (1 << d)-1, 0
        for i in indices(S):
            low &= goals[i]
            high |= goals[i]
        return (low ^ high).bit_count()

    @lru_cache(16384)
    def cut(C, S):
        if not S:
            return 0
        if width(S) > sum(pulses[total-len(C):]):
            return INF
        if not C:
            return 0
        best = INF
        for test in C[0]:
            hit = 0 if test is None else S & test
            cost = int(test is not None)
            val = max(cut(C[1:], S ^ hit), cut(C[1:], hit))
            best = min(best, cost + val)
        return best

    @lru_cache(4096)
    def safe(S, L):
        M = universe
        for i in indices(S):
            M &= guard(goals[i], L)
        return M

    @lru_cache(32768)
    def backward(C, S, L):
        # Entry r is a bitset of old boards admitting a continuation at R=r.
        N = len(C)
        if not S:
            return (universe,)*(N+1)
        if not C:
            M = universe
            for i in indices(S):
                M &= 1 << ideal(d, goals[i])
            return (M,)
        win = [0]*(N+1)
        u = pulses[total-N]
        for test in C[0]:
            pos = S & test if test is not None else 0
            neg = S & ~pos
            bill = 0 if test is None else 1
            a, b = backward(C[1:], neg, L), backward(C[1:], pos, L)
            # A different write may be chosen after each actual answer.
            # But ONE old board must be able to serve both answers.
            for r in range(bill, N+1):
                left = min(r-bill, N-1)
                win[r] |= expand(a[left], u) & expand(b[left], u)
        live = safe(S, L)
        return tuple(M & live for M in win)

    def physical(C, L):
        assert len(C) == total
        prices = backward(C, prior, L)
        assert all(a & ~b == 0 for a, b in zip(prices, prices[1:]))
        return next((r for r, M in enumerate(prices) if M & 1), INF)

    def structural(C):
        assert len(C) == total
        return cut(C, prior) if sum(pulses) >= d else INF

    return physical, structural


def generic():
    # All three-point targets, repetitions included, and all menus of the
    # three nonconstant binary cuts up to row complement.
    rows = tuple(tuple(1 << i for i in row) for row in choices(3))
    trials = 0
    feasible = Counter()
    configs = [(0, (), ()), (1, (0,), (0, 0, 0)), (2, (1,), (0, 1))]
    for d, pulses, goals in configs:
        if not goals:
            goals = (0,)
        C = ((None,),)*len(pulses)
        p, f = machines(d, goals, pulses)
        assert p(C, 0) == f(C)
        trials += 1
    for d in (1, 2):
        for goals in product(range(1 << d), repeat=3):
            schedules = [(), (0,), (1,), (2,), *product(range(3), repeat=2),
                         (1, 1, 1), (1, 0, 2)]
            for pulses in schedules:
                p, f = machines(d, goals, pulses)
                for menu in product(rows, repeat=len(pulses)):
                    C = optional(menu)
                    a, b = p(C, 0), f(C)
                    assert a == b, (goals, pulses, C, a, b)
                    trials += 1
                    feasible['impossible' if a == INF else str(a)] += 1
    return dict(comparisons=trials, boundary_smoke_tests=len(configs),
                exhaustive_min_read_histogram=dict(feasible))


def words(k):
    return tuple((i | ((15 ^ (1 << (2*b+c))) << k))
                 for i in range(1 << k) for b, c in product(range(2), repeat=2))


def calendar(k, menus, extra=0):
    # Latent worlds (i,b,c), in that order. Exactly one exception among the
    # four payload rows, all address digits retained.
    X = tuple(product(range(1 << k), range(2), range(2)))

    def mask(predicate):
        return sum(1 << j for j, x in enumerate(X) if predicate(*x))

    header = tuple((mask(lambda i,b,c: (i >> j) & 1),) for j in range(k))
    gates = tuple(tuple(mask(lambda i,b,c: b and ((G >> i) & 1))
                        for G in offered) for offered in menus)
    tail = ((mask(lambda i,b,c: b),), (mask(lambda i,b,c: c),), ())
    return header + gates + tail + ((),)*extra


def cover(k, menus):
    # Layer-by-layer set-union DP, not a world or physical decision tree.
    all_ = (1 << (1 << k))-1
    reach = {0: 0}
    union = 0
    for row in menus:
        after = reach.copy()
        for G in row:
            union |= G
            for old, cost in reach.items():
                after[old | G] = min(after.get(old | G, INF), cost+1)
        reach = after
    return union == all_, reach.get(all_, INF)


def prediction(k, menus, L, extra=0):
    full, tau = cover(k, menus)
    if extra or (len(menus) >= 3 and L >= 1):
        return (k+2,)*3
    return (k+2 if full else INF, k+2 if tau < INF else INF,
            k+tau+1 if tau < INF else INF)


def prices(p, f, menu, L):
    def price(C):
        v = p(C, L)
        if L == 0:
            assert v == f(C)
        return v
    return (price(optional(menu)), min(map(price, installed(menu))),
            min(map(price, fixed(menu))))


def printable(v):
    return [None if x == INF else x for x in v]


def family():
    observed = Counter()
    trials = 0
    # All gate offers, including no tests and the real empty test, on <=2
    # addresses. Every sequence of such menus of length 0,1,2,3.
    for k in (0, 1):
        rows = choices(1 << (1 << k))
        for g in range(4):
            p, f = machines(k+4, words(k), (1,)*(k+g+3))
            for menus in product(rows, repeat=g):
                menu = calendar(k, menus)
                for L in (0, 1, k+4):
                    a, b = prices(p, f, menu, L), prediction(k, menus, L)
                    assert a == b, (k, g, menus, L, a, b)
                    observed[str(L) + ':' + str(printable(a))] += 1
                    trials += 1
    return dict(instances=trials//3, triples_compared=trials,
                individual_minima=3*trials, histogram=dict(observed))


def examples():
    # Direct physical replays. "repeat" and "clash" have the very same
    # set of informative tests; only the available epochs differ.
    cases = []
    for k in (0, 1, 2, 3):
        cases.append((k, 'absent', ()))
    for g in (1, 2, 3):
        cases.append((2, 'blank'+str(g), ((),)*g))
    singles = tuple(1 << j for j in range(4))
    cases += [
        (2, 'repeat', (singles,)*4),
        (2, 'clash', (singles, (), (), ())),
        (2, 'staggered', tuple((a,) for a in singles)),
        (2, 'incomplete', ((0,1), (2,), (4,5))),
        (2, 'overlap', ((9,6), (5,10), (3,12))),
        (2, 'four clauses, two contradictory units', ((5,10), (0,), (0,))),
        (2, 'four clauses, compatible', ((5,8), (6,10), (0,))),
        (3, 'clash', (tuple(1 << j for j in range(8)), (), ())),
        (3, 'two blocks', ((15,), (), (240,))),
    ]
    result = []
    for k, name, menus in cases:
        row = {'k': k, 'case': name, 'menus': menus}
        for extra in (0, 1):
            menu = calendar(k, menus, extra)
            p, f = machines(k+4, words(k), (1,)*len(menu))
            for L in ((0, 1, k+4) if not extra else (0,)):
                a, b = prices(p, f, menu, L), prediction(k, menus, L, extra)
                assert a == b, (k, menus, L, extra, a, b)
                label = 'one_extra_write' if extra else ('terminal' if L == k+4 else 'L'+str(L))
                row[label] = printable(a)
        result.append(row)
    return result


def formula_tables():
    counts = Counter()
    for k, variables in ((0,3), (1,3), (2,2)):
        n = 1 << k
        all_ = (1 << n)-1
        for flat in product(range(1 << n), repeat=2*variables):
            menus = tuple(zip(flat[::2], flat[1::2]))
            def sat(bits):
                union = 0
                for j, val in enumerate(bits):
                    union |= menus[j][val]
                return union == all_
            solution = any(sat(a) for a in product((0, 1), repeat=variables))
            live = all(any(G & (1 << i) for G in flat) for i in range(n))
            full, price = cover(k, menus)
            assert (full, price < INF) == (live, solution)
            assert not solution or live
            counts['tables'] += 1
            counts['satisfiable' if solution else ('live_unsatisfiable' if live
                                                   else 'empty_clause')] += 1
    return dict(counts)


def witnesses():
    # Construct the two policies on large calendars without a search over
    # 2^(2d) boards. For every latent world, replay the actual tests and flips.
    count = 0
    result = []
    for k in range(2, 10):
        n = 1 << k
        C = k+n
        T = C+3
        totals = Counter()
        for i,b,c in product(range(n), (0,1), (0,1)):
            target = ideal(k+4, i | ((15 ^ (1 << (2*b+c))) << k))
            for mode in ('adaptive', 'fixed', 'repair', 'extra'):
                horizon = T + (mode == 'extra')
                q = seen_address = reads = peak = 0
                first = last = None
                for t in range(horizon):
                    next_q = q
                    if t < k:
                        answer = (i >> t) & 1
                        reads += 1
                        seen_address |= answer << t
                        next_q |= 1 << (2*t+answer)
                    elif t < C:
                        r = t-k
                        if mode == 'adaptive' and r == 0:
                            # Same read time, different real sensor identity.
                            chosen = seen_address
                            first = b if i == chosen else 0
                            reads += 1
                        if mode == 'fixed':
                            chosen = r
                            reply = b if i == chosen else 0
                            reads += 1
                            if seen_address == r:
                                first = reply
                        if mode == 'repair' and r < 4:
                            next_q |= 1 << (2*(k+r)+1)
                        if t == C-1 and mode in ('adaptive', 'fixed'):
                            assert first is not None
                            j = 2*(1-first)
                            next_q |= 1 << (2*(k+j)+1)
                    elif t == C:
                        if mode in ('repair', 'extra'):
                            first = b
                            reads += 1
                        else:
                            j = 2*(1-first)+1
                            next_q |= 1 << (2*(k+j)+1)
                        if mode == 'extra':
                            next_q |= 1 << (2*(k+2*(1-first))+1)
                    elif t == C+1:
                        last = c
                        reads += 1
                        j = 2*first+last
                        if mode == 'repair':
                            next_q &= ~(1 << (2*(k+j)+1))
                        elif mode == 'extra':
                            next_q |= 1 << (2*(k+2*(1-first)+1)+1)
                        else:
                            next_q |= 1 << (2*(k+j))
                    elif t == C+2:
                        j = 2*first+last
                        if mode in ('repair', 'extra'):
                            next_q |= 1 << (2*(k+j))
                        else:
                            next_q |= 1 << (2*(k+(j ^ 1))+1)
                    else:
                        j = 2*first+last
                        next_q |= 1 << (2*(k+(j ^ 1))+1)
                    assert (q ^ next_q).bit_count() <= 1
                    q = next_q
                    peak = max(peak, (q & ~target).bit_count())
                assert q == target
                assert peak == (mode == 'repair')
                assert reads == (k+n+1 if mode == 'fixed' else k+2)
                totals[mode] = max(totals[mode], reads)
                count += 1
        result.append(dict(k=k, horizon=T, worst_reads=dict(totals)))
    return dict(traces=count, by_size=result)


def main():
    return dict(order=['adaptive', 'installed_plus_skip', 'fixed'],
                impossible='null', generic=generic(), family=family(),
                examples=examples(), clause_tables=formula_tables(),
                constructive=witnesses())


if __name__ == '__main__':
    print(json.dumps(main(), sort_keys=True, indent=2))
