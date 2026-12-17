"""Exact replay, Python stdlib. Closed sensor endpoints in every robust test.
No random simulations. This is not the separately preregistered holdout.
"""
from fractions import Fraction as F
from itertools import product, combinations
from functools import cache
import json

O = (F(0), F(0))
MENUS = {"none": ((2, 2),), "comp": ((1, 0),), "fixed_x": ((0, 0),),
         "fixed_y": ((1, 1),), "pre": ((0, 0), (1, 1)),
         "post": tuple(product(range(2), repeat=2))}


def vectors(t):
    z = (F(1, t), F(0))
    out = []
    for _ in range(t):
        out.append(z)
        x, y = z
        z = ((3*x-4*y)/5, (4*x+3*y)/5)
    return tuple(reversed(out))


def add(z, v, u):
    return (z[0] + u*v[0], z[1] + u*v[1])


def probe(z, a):
    return (z[0], z[1], F(0))[a]


def point_cloud(vs, U):
    cur = frozenset([O])
    layers = [cur]
    for v in vs:
        cur = frozenset(add(z, v, u) for u in U for z in cur)
        layers.append(cur)
    return layers


def chord(S, q, a, s):
    return max((abs(x[q]-y[q]) for x, y in combinations(S, 2)
                if abs(probe(x, a)-probe(y, a)) <= 2*s), default=F(0))/2


def cells(S, q, a, s):
    """Independent endpoint/open-interval test with primal decoder on each cell."""
    ends = sorted({probe(x, a)+j*s for x in S for j in (-1, 1)})
    cuts = ends + [(x+y)/2 for x, y in zip(ends, ends[1:])]
    worst = F(0)
    for r in cuts:
        vals = [x[q] for x in S if probe(x, a)-s <= r <= probe(x, a)+s]
        if vals:
            g = (max(vals)+min(vals))/2
            worst = max(worst, max(abs(g-t) for t in vals))
    return worst


def value(scores, menu):
    return min((max(scores[q, tag[q]] for q in (0, 1)), tag)
               for tag in MENUS[menu])


def table(S, s, method):
    return {(q, a): method(S, q, a, s) for q in (0, 1) for a in (0, 1, 2)}


def subsets(S):
    for k in range(len(S)+1):
        for z in combinations(sorted(S), k):
            yield frozenset(z)


def maximal(sets):
    # Drop dominated coordinate sets. This is safe only with one shared tail.
    out = []
    for z in sorted(set(sets), key=lambda z: (-len(z), sorted(z))):
        if not any(z <= x for x in out):
            out.append(z)
    return out


def backward(vs, U, adj, safe, bound):
    """Public clock. Families of joint physical obligations, not a table search.
    Each family key is a tuple of physical supports, one per register value.
    A single common future tuple is selected before any predecessor is tested.
    """
    layers = point_cloud(vs, U)
    W = len(adj)
    terminal = maximal(S for S in subsets(layers[-1]) if safe[S][0] <= bound)
    family = {C: [C] for C in product(terminal, repeat=W)
              if frozenset().union(*C) == layers[-1]}
    for t in reversed(range(len(vs))):
        new = {}
        for C, chain in family.items():
            families = []
            for row in adj:
                allowed = [layers[t]]
                for u in U:
                    pre = [frozenset(x for x in layers[t] if add(x, vs[t], u) in C[k])
                           for k in row]
                    allowed = maximal(x & y for x in allowed for y in pre)
                families.append(allowed)
            for D in product(*families):
                if frozenset().union(*D) == layers[t]:
                    new.setdefault(D, [D]+chain)
        family = new
    for D, chain in family.items():
        if O in D[0]:
            # Extract one successor per row. No hidden prefix is consulted.
            rules = []
            for t, v in enumerate(vs):
                rules.append([[next(k for k in adj[m] if all(
                    add(x, v, u) in chain[t+1][k] for x in chain[t][m]))
                    for u in U] for m in range(W)])
            tags = [safe[S][1] for S in chain[-1]]
            return rules, tags
    return None


def forward(vs, U, W, rules):
    A = [frozenset([O])] + [frozenset()]*(W-1)
    for t, v in enumerate(vs):
        B = [set() for m in range(W)]
        for m, cell in enumerate(A):
            for i, u in enumerate(U):
                B[rules[t][m][i]].update(add(x, v, u) for x in cell)
        A = list(map(frozenset, B))
    return A


def replay(row):
    # Independent check from just the physical transition and terminal tags.
    U, vs, adj = row["U"], vectors(row["T"]), row["adj"]
    for layer in row["rules"]:
        assert all(x in adj[m] for m, line in enumerate(layer) for x in line)
    sets = forward(vs, U, len(adj), row["rules"])
    assert all(t in MENUS[row["menu"]] for t in row["tags"])
    risk = max(cells(S, q, tag[q], row["sigma"])
               for S, tag in zip(sets, row["tags"]) for q in (0, 1))
    assert risk == row["err"]


def oracle(vs, U, adj, s):
    """Independent enumeration of all full physical maps, including unused rows."""
    rows = list(product(*(list(product(row, repeat=len(U))) for row in adj)))
    @cache
    def independent(S):
        scores = table(S, s, cells)
        return {k: value(scores, k)[0] for k in MENUS}
    best = {m: F(10) for m in MENUS}
    auto = best.copy()
    for rules in product(rows, repeat=len(vs)):
        terminal = [independent(z) for z in forward(vs, U, len(adj), rules)]
        for m in MENUS:
            score = max(c[m] for c in terminal)
            best[m] = min(best[m], score)
            if len(set(rules)) == 1:
                auto[m] = min(auto[m], score)
    return best, auto, (len(rows)**len(vs), len(rows))


def policies(T, n, adj, s):
    U = tuple(F(i, n) for i in range(n+1))
    vs = vectors(T)
    last = point_cloud(vs, U)[-1]
    values = {S: table(S, s, chord) for S in subsets(last)}
    best, auto, counts = oracle(vs, U, adj, s)
    found = []
    for m in MENUS:
        safe = {S: value(v, m) for S, v in values.items()}
        levels = sorted(set(r for r, tag in safe.values()))
        lo, hi = -1, len(levels)-1
        while hi-lo > 1:
            i = (hi+lo)//2
            if backward(vs, U, adj, safe, levels[i]) is None:
                lo = i
            else:
                hi = i
        assert levels[hi] == best[m]
        rules, tags = backward(vs, U, adj, safe, levels[hi])
        row = dict(T=T, U=U, adj=adj, sigma=s, menu=m, err=levels[hi],
                   rules=rules, tags=tags, stationary_optimum=auto[m])
        replay(row)
        found.append(row)
    return dict(public_tables=counts[0], stationary_tables=counts[1], rows=found)


def exhaustive():
    U = (F(0), F(1, 2), F(1))
    roots = point_cloud(vectors(2), U)[-1]
    assert len(roots) == 9
    checked = 0
    for s in (F(0), F(1, 20), F(1, 10), F(1, 8)):
        for S in subsets(roots):
            test = table(S, s, chord)
            assert test == table(S, s, cells)
            checked += len(test)
            # Explicitly verify skipping is weakly dominated.
            for q in (0, 1):
                assert max(test[q, 0], test[q, 1]) <= test[q, 2]
    v = vectors(2)
    S = frozenset(add(add(O, v[0], a), v[1], b)
                  for a, b in [(0, F(3, 5)), (0, 1), (1, 0)])
    s = F(1, 16)
    assert all(value(table(pair, s, cells), "pre")[0] == 0
               for pair in combinations(S, 2))
    pre = value(table(S, s, cells), "pre")[0]
    post = value(table(S, s, cells), "post")[0]
    assert (pre, post) == (F(1, 10), 0)
    return dict(chord_vs_receipt_tests=checked,
                triple=dict(points=sorted(S), pre=pre, post=post))


def grids():
    # T=2, W=1 analytic continuous optimum from the written proof.
    E = dict(none=F(2, 5), comp=F(11, 32), pre=F(1, 5), post=F(1, 8),
             fixed_x=F(1, 5), fixed_y=F(11, 32))
    s = F(1, 8)
    results = []
    for N in [5, 6, 7, 8, 9, 10, 12]:
        d = F(1, 2*N)
        c = 1-d/s
        U = tuple(F(i, N) for i in range(N+1))
        S = point_cloud(vectors(2), U)[-1]
        sc = table(S, s, chord)
        vals = {}
        for m in MENUS:
            e = value(sc, m)[0]
            assert e <= E[m] <= (e+d)/c
            assert E[m]-e <= d*(1+E[m]/s)
            vals[m] = (e, E[m], (e+d)/c)
        results.append(dict(N=N, grid_continuous_upper=vals))
    return results


def pair_integrals():
    s = F(1, 8)
    rows = []
    for i in range(17):
        D = F(i, 32)
        alpha = max(F(0), 1-D/(2*s))
        ends = sorted({-s, s, D-s, D+s})
        for p in [F(1, 4), F(1, 2), F(3, 4)]:
            # p is the prior on the zero target.
            losses = [F(0), F(0)]
            for l, r in zip(ends, ends[1:]):
                support = [x for x in (0, 1) if abs((l+r)/2-x*D) <= s]
                est = (1-p)*D if len(support) == 2 else (support[0]*D if support else 0)
                for x in support:
                    losses[x] += (r-l)/(2*s)*(est-x*D)**2
            avg = p*losses[0] + (1-p)*losses[1]
            assert avg == alpha*p*(1-p)*D**2
            if p == F(1, 2):
                assert max(losses) == alpha*D**2/4
            rows.append(dict(gap=D, p=p, bayes_MSE=avg, by_world=losses))
    return rows


def binary_clock_gap():
    s, target, U = F(1, 10), F(1, 20), (F(0), F(1))
    vs = vectors(3)
    one = value(table(point_cloud(vs, U)[-1], s, cells), "post")[0]
    assert one == s
    # Validate the claimed tiny witness directly, independently of the DP.
    rule = ((0, 1), (2, 0), (1, 2))
    tags = ((1, 1), (1, 1), (0, 0))
    worlds = forward(vs, U, 3, (rule,)*3)
    err = max(cells(S, q, a[q], s) for S, a in zip(worlds, tags) for q in (0, 1))
    assert err == F(2, 75) <= target
    assert all(worlds)
    return dict(tolerance=target, one_state=one, three_state_witness=err,
                stationary_rows=rule, terminal_tags=tags)


def main():
    assert __debug__, "Assertions must be enabled."
    free = ((0, 1), (0, 1))
    sticky = ((0, 1), (1,))
    print(json.dumps(dict(
        robust=exhaustive(), grids=grids(), uniform_pairs=pair_integrals(),
        binary_clock_gap=binary_clock_gap(),
        loading=[policies(2, 2, free, F(1, 8)), policies(3, 1, free, F(1, 10)),
                 policies(3, 1, sticky, F(1, 10))]),
        default=str, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()

