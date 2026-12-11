#!/usr/bin/env python3
"""Exact finite checks, no network, no external packages, no floating point."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
import json

if not __debug__:
    raise SystemExit("run without -O: these are executable assertions")


def maximal(xs):
    """Dominance in a powerset or a tuple of powersets."""
    ys = []
    for x in sorted(set(xs), key=lambda a: (sum(b.bit_count() for b in a), a), reverse=True):
        if not any(all(i & ~j == 0 for i, j in zip(x, y)) for y in ys):
            ys.append(x)
    return set(ys)


def maxmasks(xs):
    return sorted(x[0] for x in maximal((q,) for q in xs))


class Seed:
    """Fully specified pseudorandom stream; not used for statistical inference."""
    def __init__(self):
        self.state = 8803013

    def mod(self, n):
        self.state = (1664525 * self.state + 1013904223) % (1 << 32)
        return (self.state >> 8) % n


def closed_cover_audit():
    # X=3, M=Q=P=O=G=2; support can depend on command, config and actual state.
    # Vary unavailable requests, gate restrictions and successor/counter branches.
    rng = Seed()
    X, B = range(3), range(2)
    mask = (1 << len(X)) - 1
    tested = nonempty = total_suffixes = total_front = exact_pairs = 0
    difficult = 0
    for _ in range(96):
        terminal = tuple(rng.mod(8) | rng.mod(8) for m in B)
        allwins = {terminal}
        front = {terminal}
        for stage in range(3):
            offer = {q: rng.mod(8) | rng.mod(8) for q in B}
            put = {(m, q, g, p, o): rng.mod(2) for m, q, g, p, o in product(B, repeat=5)}
            keylist = list(product(B, repeat=4))
            safe = {k: rng.mod(8) | rng.mod(8) for k in keylist}
            supp = {(*k, x): tuple((rng.mod(2), rng.mod(3))
                                   for _ in range(1 + rng.mod(2))) for k in keylist for x in X}

            # Oracle: exhaust all 2 * 2^(2*2)=32 entire layer tables with each
            # distinct exact suffix winning tuple, retaining all nonmaximal ones.
            direct = set()
            for U, g, table in product(allwins, B, product(B, repeat=4)):
                S = [0, 0]
                for m, x in product(B, X):
                    ok = True
                    for q in B:
                        if offer[q] >> x & 1:
                            p = table[2*m + q]
                            k = (m, q, g, p)
                            ok &= bool(safe[k] >> x & 1)
                            for o, y in supp[(*k, x)]:
                                ok &= bool(U[put[(*k, o)]] >> y & 1)
                    S[m] |= int(ok) << x
                direct.add(tuple(S))

            # Structural DP: one common eligible suffix and shared configuration;
            # maximize safe cell masks per row before combining simultaneous cells.
            possible = set()
            for U, g in product(front, B):
                bymode = []
                for m in B:
                    cell = [mask]
                    for q in B:
                        options = []
                        for p in B:
                            k = (m, q, g, p)
                            row = safe[k]
                            for x in X:
                                for o, y in supp[(*k, x)]:
                                    if not U[put[(*k, o)]] >> y & 1:
                                        row &= ~(1 << x)
                            options.append(row | (mask & ~offer[q]))
                        cell = maxmasks(i & j for i, j in product(cell, options))
                    bymode.append(cell)
                possible.update(product(*bymode))
            front = maximal(possible)
            assert front == maximal(direct)
            for S in product(range(8), repeat=2):
                def covered(T):
                    return any(all(s & ~u == 0 for s, u in zip(S, z)) for z in T)
                assert covered(front) == covered(direct)
                exact_pairs += 1
            # Some tuples cannot be replaced by the product of coordinate unions.
            candidate = tuple(sum((1 << x) for x in X if any(U[m] >> x & 1 for U in front))
                              for m in B)
            difficult += candidate not in front
            tested += 1
            nonempty += any(a | b for a, b in front)
            total_front += len(front)
            total_suffixes += len(direct)
            allwins = direct
    assert difficult > 0
    return dict(games=96, horizons=tested, checked_tuples=exact_pairs,
                nonempty_frontiers=nonempty, distinct_unpruned_tuples=total_suffixes,
                retained_maxima=total_front, unsafe_coordinate_unions=difficult)


def bellman_audit():
    # Two models share their initial receipt. A cheap sensor yields a noisy
    # signal. A second action guesses a Bernoulli variable conditional on it.
    # x=(model,receipt). A zero-probability receipt must never constrain the guess.
    # Include nonzero Bayes risks: outcomes are neither zero nor one in general.
    models = range(2)
    actions = range(2)
    signals = range(2)
    rng = Seed()
    records = 0
    zeros = clashes = test_positive = best_pos = 0
    for _ in range(144):
        w, cost, loss = {}, {}, {}
        for e, a in product(models, actions):
            p = F(rng.mod(5), 4)
            w[e,a,0], w[e,a,1] = p, 1-p
            cost[e,a] = F(rng.mod(4), 12)
            for y in signals:
                t = F(1+rng.mod(5), 6)
                loss[e,a,y,0], loss[e,a,y,1] = t, 1-t
        # Every full-history comparator knows its own model. The candidate does not.
        v = {(e,a,y): min(loss[e,a,y,b] for b in actions)
             for e, a, y in product(models, actions, signals)}
        q = {(e,a): cost[e,a] + sum(w[e,a,y]*v[e,a,y] for y in signals)
             for e, a in product(models, actions)}
        ref = {e: min(q[e,a] for a in actions) for e in models}
        assert min(ref.values()) > 0
        feasible = []
        for width in (1, 2):
            given = range(width)
            gaps = []
            for a, update, guess in product(actions, product(given, repeat=2),
                                            product(actions, repeat=width)):
                g = []
                for e in models:
                    exact = cost[e,a] + sum(w[e,a,y]*loss[e,a,y,guess[update[y]]] for y in signals)
                    residual = q[e,a] - ref[e] + sum(
                        w[e,a,y]*(loss[e,a,y,guess[update[y]]] - v[e,a,y]) for y in signals)
                    assert residual == exact-ref[e] >= 0
                    assert (residual == 0) == (q[e,a] == ref[e] and
                        all(w[e,a,y] == 0 or loss[e,a,y,guess[update[y]]] == v[e,a,y]
                            for y in signals))
                    g.append(residual)
                    records += 1
                gaps.append(max(g))
            # Build optimality-support covers of the two possible signals directly.
            feasible_now = False
            for a in actions:
                if any(q[e,a] != ref[e] for e in models):
                    continue
                served = [{y for y in signals if all(w[e,a,y] == 0 or
                            loss[e,a,y,b] == v[e,a,y] for e in models)} for b in actions]
                feasible_now |= any(set().union(*(served[b] for b in choices)) == set(signals)
                                    for choices in combinations(actions, width))
            assert feasible_now == (min(gaps) == 0)
            feasible.append(feasible_now)
            zeros += feasible_now
            best_pos += min(gaps) > 0
        assert not feasible[0] or feasible[1]
        clashes += not feasible[1]
        test_positive += not feasible[0] and feasible[1]
    return dict(instances=144, policy_model_checks=records, zero_excess_widths=zeros,
                positive_excess_widths=best_pos, both_widths_blocked=clashes,
                second_mode_necessary=test_positive)


def port_masks(r, s):
    """Histories at the last cut: (row i, selected column j)."""
    return [sum(1 << (i*s+j) for j in range(s)) for i in range(r)] + [
            sum(1 << (i*s+j) for i in range(r)) for j in range(s)]


def tree_modes(r, s, cap):
    """Oracle for adaptive reading: compute over ALL reply branches.
    Bases for output 0 and 1 are bitmasks over 2*r*s worlds.
    Each reply may lead to a different continuation, including after a success.
    No assumption about erasure-only transcripts in this oracle.
    """
    n = r*s
    allh = (1 << n)-1
    ports = port_masks(r,s)
    win = [allh, allh << n]
    count = 0
    for _ in range(cap):
        raw = set(win)
        for p in ports:
            a, b = p, p << n
            miss = (allh ^ p) * (1+(1 << n))
            for x, y, z in product(win, repeat=3):
                raw.add((x & a) | (y & b) | (z & miss))
                count += 1
        win = maxmasks(raw)
    both = maxmasks(x & (x >> n) & allh for x in win)
    # Compare to unions of fixed lists of at most cap ports, independently.
    fixed = [0]
    for _ in range(cap):
        fixed = maxmasks(p|t for p in ports for t in fixed)
    assert both == fixed
    return both, count


@lru_cache(maxsize=None)
def tensor_cost(s, d, C):
    """Box cover number, solved exactly by uncovered-point branching.
    C is a canonical tuple of masks for distinct late modes.
    """
    full = (1 << s)-1
    if full in C:
        return 1
    if not C or any(not any(m >> x & 1 for m in C) for x in range(s)):
        return None
    words = list(product(range(s), repeat=d))
    sides = {(i,c): sum(1 << k for k,w in enumerate(words) if c >> w[i] & 1)
             for i,c in product(range(d),C)}
    universe = (1 << len(words))-1
    boxes = set()
    for m in product(C, repeat=d):
        cand = universe
        for i,c in enumerate(m):
            cand &= sides[i,c]
        boxes.add(cand)
    hits = {i: [b for b in boxes if b >> i & 1] for i in range(len(words))}
    @lru_cache(maxsize=None)
    def close(remaining):
        if not remaining:
            return 0
        i = min((i for i in hits if remaining >> i & 1), key=lambda j: len(hits[j]))
        return 1 + min(close(remaining & ~b) for b in hits[i])
    return close(universe)


def min_initial_direct(r, s, d, width, modes):
    """No row-vs-column cost formula here: use actual last-cut world masks.
    Each early label has a mandatory row and one map from challenges to late modes.
    Distinct rows cannot share a label, so independently solve each exact cover.
    """
    best = None
    cases = 0
    for T in combinations(modes, min(len(modes), width)):
        cases += 1
        widths = []
        for i in range(r):
            C = tuple(maxmasks((m >> (s*i)) & ((1 << s)-1) for m in T))
            k = tensor_cost(s, d, C)
            if k is None:
                break
            widths.append(k)
        if len(widths) == r and (best is None or sum(widths) < best):
            best = sum(widths)
    return best, cases


def all_columns(r, s, d, width, cap):
    """Independent reduction: optimize over all column menus (multiplicity allowed)."""
    if width*cap >= r:
        return r, 0, None
    sets = [m for m in range(1 << s) if m.bit_count() <= cap]
    best = None
    n = 0
    by_used = {}
    for C in combinations_with_replacement(sets,width):
        n += 1
        used = sum(m.bit_count() for m in C)
        active = width*cap - used
        k = tensor_cost(s, d, tuple(maxmasks(C)))
        if k is None:
            continue
        value = active + (r-active)*k
        by_used[used] = min(by_used.get(used,value),value)
        if best is None or value < best:
            best = value
    return best, n, by_used


def formula(r,s,d,width,cap):
    assert s % cap == 0
    if width*cap >= r:
        return r
    if width*cap < s:
        return None
    a = width*cap - s
    return a + (r-a)*(s//cap)**d


def direct_partition_check():
    # Small one-read problem, independent of tensor_cost: enumerate ALL old
    # set partitions separately within each mandatory row, then all legal
    # ports satisfying the common action condition for each block/challenge.
    def partitions(xs):
        if not xs:
            yield ()
            return
        for p in partitions(xs[1:]):
            yield ((xs[0],),) + p
            for i in range(len(p)):
                yield p[:i] + ((xs[0],)+p[i],) + p[i+1:]
    r,s,d = 3,2,2
    X = list(product(range(s),repeat=d))
    ps = list(partitions(X))
    best = {}
    for p in product(ps,repeat=r):
        needed = []
        for i,partition in enumerate(p):
            for block in partition:
                for u in range(d):
                    needed.append(set.intersection(*({i,r+x[u]} for x in block)))
        for width in range(1,r+1):
            if any(all(W.intersection(T) for W in needed)
                   for T in combinations(range(r+s), width)):
                best[width] = min(best.get(width,r*len(X)),sum(map(len,p)))
    assert [best.get(w) for w in range(1,4)] == [None,12,3]
    return dict(tag_consistent_partitions=len(ps)**r, optima_width_1_to_3=[None,12,3])


def frontier_audit():
    boxes = cases = oracle = configs = instances = indiv = 0
    for r,s,q in [(1,1,1),(2,3,1),(3,2,1),(4,3,1),(5,2,1),
                  (3,2,2),(4,2,2),(4,3,2),(5,3,2),(5,4,2)]:
        modes, count = tree_modes(r,s,q)
        oracle += count
        for d in (1,2,3):
            for n in range(1,min(3,r)+1):
                direct, nc = min_initial_direct(r,s,d,n,modes)
                via, nm, _ = all_columns(r,s,d,n,q)
                assert direct == via, (r,s,q,d,n,direct,via)
                if s%q == 0:
                    assert direct == formula(r,s,d,n,q)
                    cases += 1
                else:
                    indiv += 1
                configs += nc
                boxes += nm
                instances += 1
    # A deliberate nondivisible instance where redundancy helps.
    v, nm, used = all_columns(10,3,2,3,2)
    assert (v,nm,used) == (30,84,{3:31,4:34,5:37,6:30})
    phys = [a|b for a,b in combinations(port_masks(10,3),2)]
    direct, extra = min_initial_direct(10,3,2,3,phys)
    assert direct == v and extra == 76076
    return dict(verified_instances=instances, divisible=cases, nondivisible=indiv,
                adaptive_reply_combinations=oracle, terminal_dictionaries=configs,
                reduced_column_menus=boxes, nondivisible_witness=dict(
                    r=10,s=3,d=2,read_cap=2,late_modes=3,
                    best_early_by_column_slots=used, reduced_column_menus=nm,
                    physical_dictionaries=extra, minimum=direct),
                one_read_3_by_2=[dict(challenges=d, late_3_modes=3,
                        late_2_modes=3*2**d, late_2_modes_bits=d+2,
                        two_reads_1_mode=3) for d in (1,2,3,8,32)])


def examples():
    # Minimal pairwise merge without a greatest quotient.
    partial = [{0}, {0,1}, {1}]
    merged = [bool(a & b) for a,b in combinations(partial,2)]
    triple = [{0,1}, {1,2}, {0,2}]
    assert merged == [True,False,True]
    assert all(a & b for a,b in combinations(triple,2)) and not set.intersection(*triple)
    # An environment can force a single common successor, not a different one per root.
    conflict = [(1,0),(2,0)]
    assert (3,0) not in maximal(conflict)
    # Two predictive rows suffice as a linear basis for three distinct fair/biased tests.
    rows = [(F(1),F(0)),(F(1,2),F(1,2)),(F(0),F(1))]
    assert tuple((x+y)/2 for x,y in zip(rows[0],rows[2])) == rows[1]
    return dict(partial_merge_AB_AC_BC=merged, triple_pairwise_no_joint=True,
                prediction_distinct_rows=len(set(rows)), prediction_rank=2)


def main():
    print(json.dumps(dict(support=closed_cover_audit(), bellman=bellman_audit(),
                          cuts=frontier_audit(), independent=direct_partition_check(),
                          counterexamples=examples()),indent=2,sort_keys=True))


if __name__ == "__main__":
    main()
