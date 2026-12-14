"""Finite geometry and channel audit; Python 3.10+, standard library only."""
import json
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product

V = tuple(range(4))
T = tuple(range(3))
Y = tuple(range(28))
P = tuple(combinations(V, 2))
BLOCK = tuple(range(len(P)))
S = len(P)
ALL = tuple(permutations(V))
LIVE = tuple((x, v) for x in V for v in T)
EDGES = tuple((i, j) for i in V for j in V if i != j)


def need(test):
    if not test:
        raise AssertionError("certificate mismatch")


def ball(w):
    return (w, w ^ 1, w ^ 2)


def group(a, i):
    if a == S:
        return i
    return P[a][0] if i in P[a] else i


F = tuple((a, d) for a in BLOCK for d in V if group(a, d) == d)
G = F + tuple((S, d) for d in V)


def symbols(action):
    a, d = action
    return tuple(4*a + t for t in V if t != d)


def val(action, i, o, y):
    """Posterior numerator in 1/56. o is a physical ternary receipt."""
    a, d = action
    if group(a, i) != d:
        return 2
    sy = symbols(action)
    return 4 if sy[o] == y else (1 if y in sy else 2)


def law():
    counts = Counter()
    for action in G:
        for i in V:
            tab = [[val(action, i, o, y) for y in Y] for o in T]
            for row in tab:
                need(min(row) > 0 and sum(row) == 56)
                counts.update(row)
            need(all(sum(col) == 6 for col in zip(*tab)))
    need(len(G) == 22 and len(F) == 18)
    return {"actions_G": len(G), "actions_F_distinct": len(F),
            "posterior_mass_histogram_per_56": dict(counts),
            "checked_atoms": sum(counts.values()), "uniform_prior": "1/28",
            "equal_observation_laws": True}


def hall():
    masks = tuple(range(16))
    # A table renaming works iff the dominators at every physical edge
    # include a slot other than that edge's forbidden destination.
    # Rows at installed slot i must reach the original requests i≠q.
    good = {}
    for i in V:
        for M in masks:
            ok = 0
            for n, perm in enumerate(ALL):
                reachable = all(any((M >> r) & 1 and perm[r] != q for r in V)
                                for q in V if i != q)
                if reachable:
                    ok |= 1 << n
            good[i, M] = ok
    count = 0
    for A in product(masks, repeat=4):
        simultaneous = (1 << len(ALL))-1
        for i, M in enumerate(A):
            simultaneous &= good[i, M]
        pair = all(A) and all((x | y).bit_count() >= 2 for x, y in combinations(A, 2))
        need(pair == bool(simultaneous))
        count += int(pair)
    return {"relation_matrices": 16**4, "permutations": len(ALL),
            "passing_relations": count, "directed_edges": len(EDGES)}


def partial():
    # Exact enumeration of all action tuples. It suffices to check each
    # admissible (chosen special set, free fusion block) recoding once.
    cache = set()
    regular = 0
    for heads in product(G, repeat=4):
        J = frozenset(d for a, d in heads if a == S)
        busy = {a for a, d in heads if a != S}
        if len(J) == 4:
            continue
        free = [a for a in BLOCK if a not in busy and not set(P[a]) <= J]
        need(free and len(J) + len(busy) <= 4)
        regular += 1
        if J:
            cache.update((tuple(sorted(J)), a) for a in free)
    checks = 0
    gains = set()
    for J, a in sorted(cache):
        f = {i: group(a, i) for i in J}
        need(len(set(f.values())) == len(J))
        f.update(zip(sorted(set(V)-set(J)), sorted(set(V)-set(f.values())), strict=True))
        perm = list(Y)
        for t in V:
            l, r = 4*S+t, 4*a+f[t]
            perm[l], perm[r] = perm[r], perm[l]
        for i in J:
            g0 = S, i
            g1 = a, f[i]
            rec = [symbols(g1).index(perm[y]) for y in symbols(g0)]
            need(sorted(rec) == list(T))
            possibilities = {0}
            for o in T:
                inc = set()
                for y in Y:
                    u = val(g0, i, o, y)
                    inc.add(u-2)
                    for s in V:
                        v = val(g1, s, rec[o], perm[y])
                        need(v == (u if group(a, s) == f[i] else 2))
                        checks += 1
                possibilities = {b+c for b in possibilities for c in inc}
            for gain in possibilities:
                # At every entry a constant report is obtainable by staying.
                # There is no separate retained gain or matching context.
                for s in V:
                    old = gain if s == i else 0
                    new = max(gain, 0) if group(a, s) == f[i] else 0
                    need(new >= old)
                gains.add(gain)
        for addr in F:
            if addr[0] != a:
                need(all(perm[y] == y for y in symbols(addr)))
    need(regular + len(ALL) == len(G)**4)
    return {"action_tuples": len(G)**4, "partial_tuples": regular,
            "special_bijections": len(ALL), "replacement_templates": len(cache),
            "posterior_recoding_checks": checks,
            "old_row_gains_per_168": sorted(gains)}


def witness(a, b, pi):
    # pi maps a physical incoming slot to the requested task.
    h = P.index(tuple(sorted((pi[a], pi[b]))))
    heads = tuple((h, group(h, i)) for i in pi)
    letters = [d for _, d in heads]
    letters[b], = sorted(set(V)-set(letters))
    code = tuple(4*h + letters[3 ^ y] for y in V)
    need(sorted(letters) == list(V))
    out = {}
    for w in V:
        for o in T:
            # Receive symbol t: take its code; at the miss use the
            # excluded (neutral) letter of the chosen detector instead.
            desired = symbols(heads[w])[o]
            z = code.index(desired)
            if z not in ball(w):
                z = code.index(4*h + heads[w][1])
            need(z in ball(w))
            out[w, o] = code[z]
    deficits = []
    for e in EDGES:
        q, i = e
        w = a if i == b and q != a else i
        need(w in ball(3 ^ q))
        hits = [sum(val(heads[w], j, o, out[w, o]) for o in T) for j in V]
        need(hits[pi[i]] == (10 if e == (a, b) else 12))
        need(min(hits) >= 6)
        deficits.append(12-hits[pi[i]])
    need(sum(deficits) == 2)
    return deficits


def exact_upper():
    for pi in ALL:
        draws = [witness(a, b, pi) for a, b in EDGES]
        need(all(sum(col) == 2 for col in zip(*draws)))
    # Full G code under identity assignment and a realized prefix.
    need({(3 ^ x, x ^ v) for x, v in LIVE} == set(EDGES))
    for x, v in LIVE:
        prior = x & 1
        w = x ^ v
        need(prior in ball(0) and x in ball(prior) and w in ball(x))
        for o in T:
            y = symbols((S,w))[o]
            z = 3 ^ (y % 4)
            need(z in ball(w) and y == 4*S+(3 ^ z))
            need(val((S,w), w, o, y) == 4)
    return {"sensor_to_slot_permutations": len(ALL), "physical_deletion_constructions": 288,
            "uniform_optimum_G": str(1-Q(4,56)),
            "uniform_optimum_F": str(1-Q(12*12-2,12*3*56)),
            "uniform_gap": str(Q(2,12*3*56)),
            "public_worst_gap": str(Q(2,12*3*56)), "pure_worst_gap": str(Q(2,3*56))}


def exact_lower():
    # An ideal action requires all three of its matching labels among
    # the three reachable terminal outputs. Their unordered sets identify
    # the action uniquely. Thus every slot has a *simultaneously* best
    # choice for the number of perfect responses, or no perfect choice.
    support = {}
    for a, d in F:
        tri = frozenset(symbols((a,d)))
        need(tri not in support)
        support[tri] = sum(1 << i for i in V if group(a,i) == d)
    layouts = Counter()
    for code in product(Y, repeat=4):
        row = tuple(support.get(frozenset(code[r] for r in ball(w)), 0) for w in V)
        if row[0] | row[1] | row[2] | row[3] == 15:
            layouts[row] += 1
    need(sum(layouts.values()) == 6*24)
    stats = Counter()
    for old in product(V, repeat=4):
        groups = Counter()
        for x, v in LIVE:
            # All receiving histories with the same (old word, letter)
            # require distinct targets; a common write really is enforced.
            groups[old[x], v] |= 1 << (x ^ v)
        need(sum(m.bit_count() for m in groups.values()) == 12)
        for row, ncode in layouts.items():
            served = sum(max((row[w] & needs).bit_count() for w in ball(p))
                         for (p,v), needs in groups.items())
            stats[served] += ncode
    need(max(stats) == 11 and sum(stats.values()) == 6*24*256)
    # Any omitted terminal code has accuracy at most 2, not 3, on
    # the deficient receipt; a mismatch is even worse in total.
    for a in F:
        for j in V:
            for o in T:
                hits = [val(a,j,o,y) for y in Y]
                need(all(x == 4 or x <= 2 for x in hits))
    return {"terminal_codebooks": 28**4, "codebooks_with_every_topic": sum(layouts.values()),
            "relaxed_old_maps": 4**4, "covered_entries_on_surviving_layouts": dict(stats),
            "best_coverage": max(stats), "minimum_missed_entries": 1}


def main():
    print(json.dumps({"law": law(), "square": hall(), "partial": partial(),
                      "upper": exact_upper(), "lower": exact_lower()},
                     sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
