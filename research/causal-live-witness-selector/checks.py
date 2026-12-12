"""Integer enumeration independent of Lean and its build system."""
from collections import Counter
from itertools import combinations, product
from math import comb
import json

if not __debug__:
    raise RuntimeError("Python assertions disabled")

D = range(6)
FULL = 63
OWNER = (5, 4, 0, 2, 1, 0, 2, 0, 1, 1, 4, 5, 2, 3, 3, 3)
NEXT = (2, 0, 3, 1, 5, 1, 4, 15, 0, 1, 14, 3, 13, 9, 14, 11)


def bit(i):
    return 1 << i


def erase(s, j):
    return s & ~bit(j)


def members(s):
    return tuple(i for i in D if s & bit(i))


def raw(theta):
    return tuple(theta for _ in D)


def audit(A, eligibility, z):
    value, index = z
    return bool(eligibility & bit(index)) and A[index] == value


def init_local(A, S):
    for c, i in enumerate(OWNER):
        rest = erase(S, i)
        if S & bit(i) and (not rest or rest & bit(OWNER[NEXT[c]])):
            return (A[0] << 4) | c
    raise AssertionError(S)


def next_local(q, j):
    c = q & 15
    return q if j != OWNER[c] else (q & 16) | NEXT[c]


def say_local(q):
    return (q >> 4, OWNER[q & 15])


def init_live(A, S):
    return (A[0] << 5) | (S & 31)


def next_live(q, j):
    return q if j == 5 else erase(q, j)


def say_live(q):
    return (q >> 5, min(members(q & 31), default=5))


def check_local():
    # No assumptions on hidden "state identities": physically compare the words.
    for q, j in product(range(32), D):
        assert (q ^ next_local(q, j)).bit_count() <= 1
    usable_pairs = {(i, OWNER[NEXT[c]]) for c, i in enumerate(OWNER)}
    assert {tuple(sorted(p)) for p in usable_pairs if p[0] != p[1]} == set(combinations(D, 2))
    old = first = second = invalid_after_two = 0
    kinds = Counter()
    for t, S in product((0, 1), range(1, 64)):
        A = raw(t)
        start = init_local(A, S)
        assert audit(A, S, say_local(start))
        old += 1
        for i in D:
            T = erase(S, i)
            if not T:
                continue
            u = next_local(start, i)
            assert audit(A, T, say_local(u))
            first += 1
            kinds['effective' if T != S else 'already_absent'] += 1
            for j in D:
                V = erase(T, j)
                if not V:
                    continue
                v = next_local(u, j)
                second += 1
                invalid_after_two += not audit(A, V, say_local(v))
    assert (old, first) == (126, 744) and invalid_after_two > 0
    u = init_local(raw(0), 7)
    v = next_local(u, 0)
    w = next_local(v, 2)
    assert (u, v, w) == (2, 3, 1)
    assert [say_local(q)[1] for q in (u, v, w)] == [0, 2, 4]
    assert erase(erase(7, 0), 2) == bit(1)
    return dict(start_worlds=old, first=first, first_by_kind=dict(kinds),
                valid_second_histories=second, failures_of_this_table=invalid_after_two,
                all_vertex_instruction_costs=32*6)


def check_closed():
    chains = {q: set() for q in range(64)}
    for t, S in product((0, 1), range(1, 64)):
        q = init_live(raw(t), S)
        chains[q].add((t, S))
        assert audit(raw(t), S, say_live(q))
    paths = legal = 0
    for q, family in chains.items():
        assert family
        for (a, A), (b, B) in combinations(family, 2):
            assert a == b and (A & B) in (A, B)
        for j in D:
            dest = next_live(q, j)
            assert (q ^ dest).bit_count() <= 1
            valid = {(t, erase(S, j)) for t, S in family if erase(S, j)}
            assert valid <= chains[dest]
            paths += 1
            legal += sum(bool(erase(S, j)) for t, S in family)
    assert (paths, legal) == (384, 744)
    return dict(physical_chains=len(chains), sizes=dict(Counter(map(len, chains.values()))),
                closure_tests=paths, legal_updates=legal)


def fixed_cut():
    calls = 0
    for t in (0, 1):
        A = raw(t)
        for w in product(D, repeat=5):
            q = init_live(A, FULL)
            S = FULL
            for j in w:
                q = next_live(q, j)
                S = erase(S, j)
                assert S and audit(A, S, say_live(q))
            calls += 1
    layer = [(t, S) for t in (0, 1) for S in range(64) if S.bit_count() == 3]
    assert len(layer) == 40
    tested = 0
    for (t, S), (u, T) in combinations(layer, 2):
        p, q = members(FULL ^ S), members(FULL ^ T)
        # The same two-event suffix, chosen to isolate a member of S.
        i = min(members(S & ~T)) if S != T else min(members(S))
        suffix = members(erase(S, i))
        assert len(p) == len(q) == 3 and len(suffix) == 2
        live = []
        for sign, word in ((t, p+suffix), (u, q+suffix)):
            V = FULL
            for j in word:
                V = erase(V, j)
            assert V
            live.append({(sign, j) for j in members(V)})
        assert live[0] == {(t, i)} and live[0].isdisjoint(live[1])
        tested += 1
    return dict(all_five_event_calls=calls, triple_layer_pairs=tested)


def tiny():
    # Fix the bit. Three states must output all three addresses (singletons),
    # so they may be named by their reports. Exhaust all 3^9 transition tables.
    # A common deterministic, unclocked transition is used at each date.
    tests = once = twice = 0
    for T in product(range(3), repeat=9):
        a = list(range(8))  # bitsets of suitable states, indexed by live mask
        for depth in (1, 2):
            b = [0]*8
            for S in range(1, 8):
                for v in range(3):
                    if not S & bit(v):
                        continue
                    if all(not erase(S, j) or a[erase(S, j)] & bit(T[3*v+j])
                           for j in range(3)):
                        b[S] |= bit(v)
            if not all(b[1:]):
                break
            if depth == 1:
                once += 1
            else:
                twice += 1
            a = b
        tests += 1
    assert tests == 3**9 and once > 0 and twice == 0
    # Independently enumerate all nonempty chains and all sets of three of them.
    masks = tuple(range(1, 8))
    chains = [set(f) for n in (1, 2, 3) for f in combinations(masks, n)
              if all((x & y) in (x, y) for x, y in combinations(f, 2))]
    covers = closed = 0
    for family in combinations(chains, 3):
        if set.union(*family) != set(masks):
            continue
        covers += 1
        closed += all(any({erase(S, j) for S in f if erase(S, j)} <= g for g in family)
                      for f in family for j in range(3))
    assert covers > 0 and closed == 0
    return dict(transition_tables=tests, valid_once=once, valid_twice=twice,
                chains=len(chains), static_three_covers=covers, closed_three_covers=closed)


def general():
    out = []
    for d in (6, 16, 64, 256):
        # Ceiling logs by integer bit_length. The improved d=6 one-shot table
        # is separate; here only the generic two-address construction is used.
        once_lo = (2*comb(d, 2)-1).bit_length()
        once_hi = 2+2*(d-1).bit_length()
        full_lo = (2*comb(d, d//2)-1).bit_length()
        assert once_lo <= once_hi and full_lo <= d
        out.append([d, once_lo, once_hi, full_lo, d])
    return out


print(json.dumps(dict(local=check_local(), closure=check_closed(), final=fixed_cut(),
                      three=tiny(), generic_intervals=general()), indent=2, sort_keys=True))
