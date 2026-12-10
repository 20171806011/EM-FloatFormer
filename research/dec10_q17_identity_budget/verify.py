#!/usr/bin/env python3
"""Exact integer audit. No radio recordings, model calls, packages, or RNG."""
from collections import Counter
from functools import lru_cache
from itertools import permutations, product
from math import comb, factorial, prod
import json


def residual(n, singles, batches):
    n = max(0, n-singles)
    q = 1 << batches
    a, r = divmod(n, q)
    return factorial(a)**(q-r)*factorial(a+1)**r


@lru_cache(None)
def compositions(n, q):
    if q == 1:
        return ((n,),)
    return tuple((a,)+tail for a in range(n+1) for tail in compositions(n-a, q-1))


@lru_cache(None)
def leaf_max(part, singles, batches):
    """Max number of leaves, using exact possibilities on a labelled uniform leaf.

    The route may differ per child. Given a particular chosen source mask,
    all children have the same fibre-size profile. Consequently each child
    has the same optimal number of subleaves by relabelling current slots.
    """
    best = 1
    if singles:
        for i, n in enumerate(part):
            if n > 1:
                nxt = tuple(sorted(part[:i]+part[i+1:]+(1,n-1)))
                best = max(best, n*leaf_max(nxt,singles-1,batches))
    if batches:
        for cuts in product(*(range(n+1) for n in part)):
            ways = prod(comb(n,k) for n,k in zip(part,cuts))
            if ways > 1:
                nxt = tuple(sorted(a for n,k in zip(part,cuts) for a in (k,n-k) if a))
                best = max(best,ways*leaf_max(nxt,singles,batches-1))
    return best


def rel(old, late):
    return tuple(late.index(i) for i in old)


def set_partitions(xs):
    if not xs:
        yield ()
    else:
        x, *tail = xs
        for blocks in set_partitions(tail):
            yield ((x,),) + blocks
            for i, block in enumerate(blocks):
                yield blocks[:i] + ((x,) + block,) + blocks[i+1:]


def direct_solver(n):
    worlds = tuple(permutations(range(n)))
    universe = tuple(range(len(worlds)))
    targets = tuple(tuple(rel(old, late) for late in worlds) for old in worlds)
    subsets = tuple(
        tuple(tuple((mask >> label) & 1 for label in late) for late in worlds)
        for mask in range(1, (1 << n)-1)
    )
    singles = tuple(
        tuple(late.index(label) for late in worlds) for label in range(n)
    )
    slots = tuple(
        tuple(late[slot] for late in worlds) for slot in range(n)
    )

    @lru_cache(None)
    def solve(old_cell, late_cell, s, t, reversed_single):
        stop = max(Counter(targets[x][y] for x in old_cell for y in late_cell).values())
        best = stop
        ops = ()
        if s:
            ops += tuple((vals,s-1,t) for vals in (slots if reversed_single else singles))
        if t:
            ops += tuple((vals,s,t-1) for vals in subsets)
        for vals, ns, nt in ops:
            buckets = {}
            for y in late_cell:
                buckets.setdefault(vals[y],[]).append(y)
            if len(buckets) > 1:
                best = max(best,sum(solve(old_cell,tuple(cell),ns,nt,reversed_single)
                                    for cell in buckets.values()))
        return best

    partitions = tuple(set_partitions(universe))

    def by_m(s, t, reversed_single=False):
        scores = [0]*len(worlds)
        for blocks in partitions:
            val = sum(solve(b,universe,s,t,reversed_single) for b in blocks)
            scores[len(blocks)-1] = max(scores[len(blocks)-1],val)
        return tuple(max(scores[:i+1]) for i in universe)

    return worlds, partitions, by_m


def two_explicit_three_slot_codes(worlds):
    """Both old memories are the old slot of the fixed name 0."""
    tables = [[[0]*3 for _ in range(3)] for _ in range(2)]
    for old in worlds:
        msg = old.index(0)
        old_rep = next(a for a in worlds if a.index(0) == msg)
        for late in worlds:
            # Forward: instruct NAME 0 to mark; report its new SLOT.
            report = late.index(0)
            late_rep = next(g for g in worlds if g[report] == 0)
            tables[0][msg][report] += rel(old_rep,late_rep) == rel(old,late)
            # Reverse: instruct reader to observe SLOT 0; report its true NAME.
            report = late[0]
            late_rep = next(g for g in worlds if g[0] == report)
            tables[1][msg][report] += rel(old_rep,late_rep) == rel(old,late)
    assert tables == [[[2,2,2]]*3, [[2,1,1]]*3]
    return {"named_lookup": tables[0], "slot_lookup": tables[1]}


def fixed_scores(n, s, t, m):
    p = tuple(permutations(range(n)))
    solos = min(s,n)
    q = 1 << t
    colors = tuple(range(solos)) + tuple(solos+i%q for i in range(n-solos))
    sig = lambda w: tuple(colors[i] for i in w)
    labels = tuple(sorted({sig(w) for w in p}))[:m]
    assert len(labels) == min(m, factorial(n)//residual(n,s,t))
    keep = {x:i for i,x in enumerate(labels)}

    def decoded(old_pattern, new_pattern):
        # Within each block only pair anonymous ranks; never access true names.
        waiting = {}
        for j, color in enumerate(new_pattern):
            waiting.setdefault(color,[]).append(j)
        return tuple(waiting[color].pop(0) for color in old_pattern)

    total = 0
    counts = Counter()
    for old in p:
        code = keep.get(sig(old),0)
        for late in p:
            correct = decoded(labels[code], sig(late)) == rel(old,late)
            total += correct
            counts[code] += correct
    assert total == len(labels)*factorial(n)
    assert set(counts.values()) == {factorial(n)}
    return len(p)**2


def recorded_wave():
    """Integer analogue of four disjoint analysis carriers over two bursts and silence."""
    h = ((1,1,1,1),(1,-1,1,-1),(1,1,-1,-1),(1,-1,-1,1))
    gains = ((1,2,3,4), (-2,1,-4,3), (4,-3,2,-1))
    p = tuple(permutations(range(4)))
    def mixture(w):
        return tuple(tuple(sum(g[k]*h[k][j] for k in (w.index(key) for key in range(4)))
                           for j in range(4)) for g in gains)
    def mark(w, keys):
        return tuple(sum(h[k][j] for k in (w.index(key) for key in keys))
                     for j in range(4))
    assert len({mixture(w) for w in p}) == 1
    for g,y in zip(gains,mixture(p[0])):
        assert tuple(sum(a*b for a,b in zip(y,carrier))//4 for carrier in h) == g
    for w in p:
        for bits in range(16):
            keys = tuple(k for k in range(4) if (bits>>k)&1)
            y = mark(w,keys)
            x = tuple(sum(a*b for a,b in zip(y,carrier))//4 for carrier in h)
            assert x == tuple(int(k in keys) for k in w)
    pairs = {(mixture(a), (0,0,0,0), mixture(b)) for a in p for b in p}
    assert len(pairs) == 1 and len({rel(p[0],b) for b in p}) == len(p)
    return {"passive_transcripts": len(pairs), "world_pairs": len(p)**2,
            "distinct_reattachments": len(p), "named_mask_reports_checked": len(p)*16,
            "coefficient_view_count": len(gains), "active_components_each_burst": 4}


def main():
    composition_checks = 0
    for n,q in product(range(13), (1,2,4,8)):
        values = compositions(n,q)
        assert min(prod(factorial(b) for b in v) for v in values) == residual(n,0,q.bit_length()-1)
        composition_checks += len(values)
    leaves_checks = 0
    for n,s,t in product(range(1,12), range(5), range(4)):
        assert leaf_max((n,),s,t) * residual(n,s,t) == factorial(n)
        leaves_checks += 1
    worlds, partitions, solve = direct_solver(3)
    table = {}
    for s,t in product(range(3),repeat=2):
        scores = solve(s,t)
        assert scores == tuple(min(m, factorial(3)//residual(3,s,t))*factorial(3)
                               for m in range(1,factorial(3)+1))
        table[f"{s},{t}"] = scores
    reverse = solve(1,0,True)
    assert reverse == (6,10,12,14,16,18)
    assert table["1,0"][2] == 18 and reverse[2] == 12
    cases = 0
    for n,s,t in product(range(1,6),range(3),range(3)):
        for m in {1,2,3, factorial(n)//residual(n,s,t),factorial(n)}:
            cases += fixed_scores(n,s,t,m)
    out = {"partitions_of_old_three_slot_permutations":len(partitions),
           "direct_table_correct_pairs_out_of_36_by_message_budget_1_to_6":table,
           "reversed_solo_correct_pairs_out_of_36_by_message_budget_1_to_6":reverse,
           "adaptive_leaf_budget_panels":leaves_checks,
           "balanced_compositions_checked":composition_checks,
           "fixed_constructed_world_pairs_checked":cases,
           "integer_wave_contract":recorded_wave(),
           "explicit_three_slot_code_correct_by_old_message_and_report":
               two_explicit_three_slot_codes(worlds)}
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
