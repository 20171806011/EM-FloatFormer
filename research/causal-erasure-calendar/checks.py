"""Exact visible-erasure checks; no random trials, floating point or LP.
A binary test returns one of three labels (false, true, erased). Its pair of
bit masks (positive, erased) is evaluated on the *same* hidden outage
throughout an episode. None is a free idle, not a real all-zero test.
"""
from collections import Counter
from functools import lru_cache
from itertools import product, combinations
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


def machines(d, goals):
    """Independent full-board and support calculations, one flip per tick."""
    assert goals and all(0 <= w < 1 << d for w in goals)
    prior = (1 << len(goals))-1
    universe, expand, guard = geometry(d)

    @lru_cache(4096)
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
        if width(S) > len(C):
            return INF
        if not C:
            return 0
        best = INF
        for test in C[0]:
            yes, lost = test if test is not None else (0, 0)
            follow = max(cut(C[1:], T) for T in
                         (S & yes, S & lost, S & ~(yes | lost)))
            best = min(best, int(test is not None)+follow)
        return best

    @lru_cache(4096)
    def safe(S, L):
        M = universe
        for i in indices(S):
            M &= guard(goals[i], L)
        return M

    @lru_cache(16384)
    def backward(C, S, L):
        # Bit q of entry r: physical board q admits a continuation on budget r.
        n = len(C)
        if not S:
            return (universe,)*(n+1)
        if not C:
            M = universe
            for i in indices(S):
                M &= 1 << ideal(d, goals[i])
            return (M,)
        win = [0]*(n+1)
        for test in C[0]:
            if test is None:
                bill, pos, erased = 0, 0, 0
            else:
                bill = 1
                pos, erased = test
                assert not pos & erased
            A = backward(C[1:], S & pos, L)
            B = backward(C[1:], S & erased, L)
            D = backward(C[1:], S & ~(pos | erased), L)
            # Each actual answer may choose a different successor board.
            # A common current board is needed before that answer arrives.
            for r in range(bill, n+1):
                i = min(r-bill, n-1)
                win[r] |= expand(A[i], 1) & expand(B[i], 1) & expand(D[i], 1)
        live = safe(S, L)
        return tuple(M & live for M in win)

    def solve(C, L):
        values = backward(C, prior, L)
        assert all(a & ~b == 0 for a,b in zip(values, values[1:]))
        ans = next((r for r, mask in enumerate(values) if mask & 1), INF)
        if not L:
            alt = cut(C, prior) if len(C) >= d else INF
            assert alt == ans, (d, C, ans, alt)
        return ans
    return solve


def build(k, masks, f):
    labels = tuple(F for F in range(1 << len(masks)) if F.bit_count() <= f)
    X = tuple(product(range(1 << k), (0,1), (0,1), labels))
    targets = tuple(i | ((15 ^ (1 << (2*b+c))) << k) for i,b,c,_ in X)

    def subset(pred):
        return sum(1 << j for j, w in enumerate(X) if pred(*w))

    def reliable(pred):
        return subset(pred), 0

    header = tuple((reliable(lambda i,b,c,F: (i >> j) & 1),) for j in range(k))
    tail = ((reliable(lambda i,b,c,F: b),), (reliable(lambda i,b,c,F: c),), ())

    def domain(d, G):
        erased = subset(lambda i,b,c,F: (F >> d) & 1)
        yes = subset(lambda i,b,c,F: b and (G >> i) & 1)
        return yes & ~erased, erased

    probes = tuple(domain(d,G) for d,G in enumerate(masks))

    def calendar(menus, extra=0):
        assert k+len(menus)+3+extra < 1000
        return header + tuple(tuple(probes[d] for d in row) for row in menus) + tail + ((),)*extra
    return X, targets, calendar, domain


def all_prices(solve, C, L):
    return (solve(optional(C), L),
            min(solve(u,L) for u in installed(C)),
            min(solve(u,L) for u in fixed(C)))


def structural(k, masks, f, menus, L, extra=0):
    if extra or (L >= 1 and len(menus) >= 3):
        return (k+2,)*3
    # Independently optimize which distinct domain IDs can be installed.
    reach = {0}
    for row in menus:
        reach |= {v | (1 << d) for v in reach for d in row}
    flags = tuple(sum(1 << d for d,G in enumerate(masks) if (G >> i) & 1)
                  for i in range(1 << k))
    def serves(v, a):
        return (v & a).bit_count() > f
    full = all(any(serves(v,a) for v in reach) for a in flags)
    tau = min((v.bit_count() for v in reach if all(serves(v,a) for a in flags)), default=INF)
    return (k+f+2 if full else INF, k+f+2 if tau < INF else INF,
            k+1+tau if tau < INF else INF)


def exhaustive():
    count = Counter()
    for k in (0,1):
        for D in range(3):
            rows = choices(D)
            for masks in product(range(1 << (1 << k)), repeat=D):
                for f in range(D+1):
                    _, targets, calendar, _ = build(k, masks, f)
                    solve = machines(k+4, targets)
                    for g in range(4):
                        for menus in product(rows, repeat=g):
                            count['instances'] += 1
                            C = calendar(menus)
                            for L in (0, 1, k+4):
                                got = all_prices(solve, C, L)
                                expect = structural(k, masks, f, menus, L)
                                assert got == expect, (k, masks, f, menus, L, got, expect)
                                count['minima'] += 3
                                if not L:
                                    a, b, c = got
                                    if a == INF:
                                        count['all_impossible'] += 1
                                    elif b == INF:
                                        count['only_adaptive'] += 1
                                    elif a < c:
                                        count['fixed_pays_more'] += 1
                                    else:
                                        count['all_equal_finite'] += 1
    return dict(count)


def readable(costs):
    return tuple(None if x == INF else x for x in costs)


def targeted():
    cases = []
    for f in (0,1,2,3):
        cases += [
            ('same mask, three domains', 1, (3,3,3), f, ((0,), (1,), (2,))),
            ('one domain replayed', 1, (3,3,3), f, ((0,), (0,), (0,))),
            ('competing slots', 1, (1,1,2,2), f, ((0,2), (1,3), ())),
            ('overlapping masks', 2, (3,12,5,10), f, ((0,1), (1,2), (2,3), (3,0))),
            ('separate domains for both classes', 2, (3,3,12,12), f, ((0,), (1,), (2,), (3,))),
        ]
    cases += [
        ('zero gate ticks', 2, (), 1, ()),
        ('two blank ticks', 2, (), 1, ((),())),
        ('one excess failure over all domains', 1, (3,), 2, ((0,), (0,), (0,))),
        ('clash exactly at two failures', 1, (1,1,1,2,2,2), 2,
         ((0,3), (1,4), (2,5))),
    ]
    out = []
    for name,k,masks,f,rows in cases:
        _, targets, calendar, _ = build(k, masks, f)
        solve = machines(k+4, targets)
        row = dict(case=name, k=k, masks=masks, f=f, slots=rows)
        for L,extra,label in [(0,0,'clean'), (1,0,'repair'), (k+4,0,'terminal'), (0,1,'extra')]:
            cost = all_prices(solve, calendar(rows,extra), L)
            assert cost == structural(k, masks, f, rows, L, extra), (row, cost, label)
            row[label] = readable(cost)
        out.append(row)
    return out


def risk_scan(goals, sequence, limit):
    """All worlds require exact termination. For each subset of at most
    'limit' potentially sacrificed worlds, require zero wrong lamps on every
    other complete trajectory. No preselected vulnerable subset is assumed.
    With one available test per tick, full observation dominates all skips.
    """
    d = 5
    universe, expand, guard = geometry(d)
    prior = (1 << len(goals))-1

    @lru_cache(None)
    def safe(B):
        allowed = universe
        for i in indices(B):
            allowed &= guard(goals[i], 0)
        return allowed

    @lru_cache(None)
    def descend(t, S, B):
        if not S:
            return universe
        if t == len(sequence):
            answer = universe
            for i in indices(S):
                answer &= 1 << ideal(d, goals[i])
            return answer
        pos, lost = sequence[t] or (0,0)
        U = safe(B)
        for child in (S & pos, S & lost, S & ~(pos | lost)):
            if child:
                U &= expand(descend(t+1, child, B & child), 1)
        return U

    sizes = []
    solutions = []
    for cost in range(limit+1):
        checked = 0
        for exception in combinations(range(len(goals)), cost):
            checked += 1
            clean = prior ^ sum(1 << i for i in exception)
            if descend(0, prior, clean) & 1:
                solutions.append(exception)
        sizes.append(checked)
        if solutions:
            return cost, sizes, solutions
    raise AssertionError('even the upper candidate failed')


def full_trace(shared, X, masks, rows):
    """World-by-world replay. Prefix table asserts causal board decisions."""
    by_history = {}
    mistakes = []
    records = {}
    for x, (i,b,c,F) in enumerate(X):
        target = ideal(5, i | ((15 ^ (1 << (2*b+c))) << 1))
        q = 0
        history = ()
        first = last = None
        peak = reads = 0
        for t in range(10):
            next_q = q
            if t == 0:
                answer = i
                address = answer
                next_q |= 1 << answer
            elif t <= 6:
                j = t-1
                d, = rows[j]
                answer = -1 if (F >> d) & 1 else b * ((masks[d] >> i) & 1)
                if first is None and answer >= 0 and (masks[d] >> address) & 1:
                    first = answer
                    next_q |= 1 << (2*(1 + 2*(1-first))+1)
                if address == 0 and first is None and 2 <= j <= 4:
                    # The first two receipts are already erased on this branch.
                    next_q |= 1 << (2*(1 + j-2)+1)
            elif t == 7:
                answer = b
                repair = first is None
                first = answer
                if not repair:
                    next_q |= 1 << (2*(1 + 2*(1-first)+1)+1)
                elif first == 0:
                    next_q |= 1 << (2*(1+3)+1)
                else:
                    next_q &= ~(1 << (2*(1+2)+1))
            elif t == 8:
                answer = c
                last = answer
                j = 2*first+last
                if not repair:
                    next_q |= 1 << (2*(1+j))
                elif first == 0:
                    next_q &= ~(1 << (2*(1+j)+1))
                else:
                    next_q |= 1 << (2*(1+2) + int(j != 2))
            else:
                answer = None
                j = 2*first+last
                if not repair:
                    next_q |= 1 << (2*(1+(j ^ 1))+1)
                elif first == 0:
                    next_q |= 1 << (2*(1+j))
                else:
                    next_q |= 1 << (2*(1+3) + int(j != 3))
            reads += int(answer is not None)
            history += (answer,)
            assert by_history.setdefault(history, next_q) == next_q
            assert (q ^ next_q).bit_count() <= 1
            q = next_q
            peak = max(peak, (q & ~target).bit_count())
        assert reads == 9 and q == target and peak <= 1
        records[i,b,c,F] = history
        if peak:
            mistakes.append(x)
    assert len(mistakes) == (3 if shared else 0)
    return records, tuple(mistakes)


def matched():
    programs = [
        ((1,1,2,2), (0,1,2,2,3,3)),
        ((2,2,1,2), (2,2,0,1,3,3)),
    ]
    reports = []
    histories = []
    for shared, (masks, ids) in enumerate(programs):
        rows = tuple((x,) for x in ids)
        X, goals, calendar, _ = build(1, masks, 1)
        C = calendar(rows)
        solve = machines(5, goals)
        prices = []
        for L,extra in ((0,0), (1,0), (5,0), (0,1)):
            costs = all_prices(solve, calendar(rows,extra), L)
            assert costs == structural(1, masks, 1, rows, L, extra)
            prices.append(readable(costs))
        assert prices[0] == ((None,)*3 if shared else (4,4,6))
        assert prices[1:] == [(3,3,3)]*3
        sequence = tuple(row[0] if row else None for row in C)
        forced = tuple((a,) for a in sequence)
        assert solve(forced, 0) == (INF if shared else 9)
        assert solve(forced, 1) == 9
        optimum, sizes, solutions = risk_scan(goals, sequence, 3)
        records, contaminated = full_trace(shared, X, masks, rows)
        assert contaminated in solutions
        vulnerable = tuple(j for j, (i,b,c,F) in enumerate(X) if not i and F == 4)
        assert set(solutions) == set(combinations(vulnerable, 3 if shared else 0))
        histories.append(records)
        reports.append(dict(shared=bool(shared), domain_ids=ids, mask_by_ID=masks,
                            prices=prices, full_scan_reads=9, atoms=len(X),
                            min_contaminated=optimum, checked_subsets_by_size=sizes,
                            optimal_subsets=len(solutions),
                            witness_contaminated=[X[i] for i in contaminated]))
    faults = (0,1,2,4,8)
    for i,b,c in product(range(2), repeat=3):
        for F in faults:
            counts = [r[i,b,c,F].count(-1) for r in histories]
            assert counts[0] == counts[1] == {0:0, 1:1, 2:1, 4:2, 8:2}[F]
        for t in range(10):
            counts = [Counter(r[i,b,c,F][t] for F in faults) for r in histories]
            assert counts[0] == counts[1]
            assert counts[0][-1] == int(1 <= t <= 6)
    return dict(results=reports, per_world_tick_histograms=80,
                coupled_total_erasure_checks=40)


def changing_mask():
    # Deliberately *outside* the theorem: the same failure ID serves
    # a diagnostic gate and later a different, informative mask.
    X, goals, _, domain = build(0, (1,1), 1)
    diagnostic = domain(0,0)
    probes = (domain(0,1),domain(1,1))
    late_b = sum(1 << j for j,x in enumerate(X) if x[1]), 0
    late_c = sum(1 << j for j,x in enumerate(X) if x[2]), 0
    menu = ((diagnostic,), probes, (late_b,), (late_c,), ())
    solve = machines(4, goals)
    a = all_prices(solve, menu, 0)
    assert a == (3,INF,INF)
    return dict(prices=readable(a), early_informative_slots=1, failure_budget=1)


if __name__ == '__main__':
    for rows in range(4):
        geometry(rows)
    print(json.dumps(dict(mode_order=['adaptive','installed_plus_skip','fixed'],
                          impossible='null', matched=matched(),
                          matched_price_order=['clean','one_wrong','terminal','extra_write'],
                          outside_class=changing_mask(), exhaustive=exhaustive(),
                          targeted=targeted()), sort_keys=True, indent=2))
