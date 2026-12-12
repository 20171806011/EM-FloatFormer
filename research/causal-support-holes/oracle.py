"""Support holes: exact plan comparison and minimal signed covers (stdlib)."""
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import gcd, lcm
from collections import Counter, defaultdict
import json

Z, I, H = Q(0), Q(1), Q(1, 2)
ALL = 7                     # bit mask of admissible proofs, labels 0,1,2
@dataclass(frozen=True)
class Node:
    p: Q
    proof: int = ALL
    actions: tuple = ()     # actions[a][o] = (nonnegative probability, subtree)
    def __post_init__(self):
        assert 0 <= self.p <= 1 and 0 < self.proof <= ALL
        for arm in self.actions:
            assert all(0 <= q <= 1 for q, _ in arm) and sum(q for q, _ in arm) == 1

def arm(x, y, q=H):
    return ((q, x), (1 - q, y))

def risk(x):
    return x.p*(1 - x.p)

# Side A: independent implementation of conditions being tested.
@lru_cache(None)
def statistics(x):
    offers = tuple(risk(x) - sum(q*(risk(y) - statistics(y)[0]) for q, y in a)
                   for a in x.actions)
    return max((Z,) + offers), offers


def overlap(bits):
    m = ALL
    for mask in bits:
        m &= mask
    return bool(m)

def same(items):
    return len(set(items)) <= 1

def passes(pop, b=I, w=None, verify=True):
    if w is None:
        w = (I,)*len(pop)
    U, raw = zip(*(statistics(x) for x in pop))
    cut = tuple(min(b, wi*u) for wi, u in zip(w, U))
    present = [x for x, wi in zip(pop, w) if wi]
    T = cut[0]
    if not same(cut) or (T and not same(w)):
        return False
    if T < b and (not same(x.p for x in present) or
                  (verify and not overlap(x.proof for x in present))):
        return False
    for a, values in enumerate(zip(*raw)):
        gaps = [max(Z, T-wi*(u-A)) for wi, u, A in zip(w, U, values)]
        if not same(gaps):
            return False
        if gaps[0] == 0:
            continue
        for align in zip(*(x.actions[a] for x in pop)):
            q, sub = zip(*align)
            if not passes(sub, gaps[0], tuple(r*y for r, y in zip(w, q)), verify):
                return False
    return True

def fixed(x):
    return all(sum(q*y.p for q, y in a) == x.p and
               all(fixed(y) for q, y in a if q) for a in x.actions)

# Side B: enumerate complete deterministic stop/buy trees. No Bellman or signature.
def menu(x, idx=()):
    for a, arm_ in enumerate(x.actions):
        yield (idx, a)
        for o, (_, y) in enumerate(arm_):
            yield from menu(y, idx + ((a, o),))

def plans(x, coords, idx=()):
    # shape, optimal-report bill (intercept first), means at reached stops, masks
    dim = len(coords)
    yield (), (x.p*(1-x.p),) + (Z,)*dim, (x.p,), (x.proof,)
    for a, arm_ in enumerate(x.actions):
        options = [list(plans(y, coords, idx + ((a, o),)))
                   for o, (_, y) in enumerate(arm_)]
        for sub in product(*options):
            bill, forecasts, proofs = [Z]*(dim+1), (), ()
            bill[coords[(idx, a)]] = I
            for (q, _), (_, child, means, receipts) in zip(arm_, sub):
                for i, coef in enumerate(child):
                    bill[i] += q*coef
                forecasts += means if q else (None,)*len(means)
                proofs += receipts if q else (ALL,)*len(receipts)
            yield (a, tuple(z[0] for z in sub)), tuple(bill), forecasts, proofs

def primitive(t):
    g = gcd(*t)
    return tuple(x // g for x in t) if g else t

def det(A):
    if not A:
        return 1
    if len(A) == 1:
        return A[0][0]
    if len(A) == 2:
        return A[0][0]*A[1][1]-A[1][0]*A[0][1]
    return sum((-1 if i % 2 else 1)*v*det([r[:i]+r[i+1:] for r in A[1:]])
               for i, v in enumerate(A[0]) if v)

def vertex(A, d):
    # Homogeneous point (D, X_1,...,X_d), actual tariff X_i/D.
    v = [(-1 if i % 2 else 1)*det([r[:i]+r[i+1:] for r in A]) for i in range(d+1)]
    if v[0] < 0:
        v = [-x for x in v]
    if v[0] > 0 and all(0 <= x <= v[0] for x in v):
        return primitive(tuple(v))

@lru_cache(None)
def arrangement(dim, planes):
    out = set()
    for A in combinations(planes, dim):
        v = vertex(A, dim)
        if v:
            out.add(v)
    assert len(out) >= 2**dim
    return sorted(out)

def minimum(rows, v):
    return min(sum(c*x for c, x in zip(row, v)) for row in rows)

@lru_cache(None)
def bill_table(x):
    coords = {k: i+1 for i, k in enumerate(menu(x))}
    return tuple(plans(x, coords))

def direct(pop):
    keys = tuple(menu(pop[0]))
    coords = {x: i+1 for i, x in enumerate(keys)}
    d = len(keys)
    assert all(tuple(menu(x)) == keys for x in pop)
    raw = [bill_table(x) for x in pop]
    assert len({tuple(z[0] for z in block) for block in raw}) == 1
    L = lcm(*(x.denominator for block in raw for z in block for x in z[1]))
    bills = [[tuple(int(L*x) for x in z[1]) for z in block] for block in raw]
    valid = []
    for i, aligned in enumerate(zip(*raw)):
        if (all(same(x for x in means if x is not None) for means in zip(*(z[2] for z in aligned)))
            and all(map(overlap, zip(*(z[3] for z in aligned))))):
            valid.append(tuple(map(sum, zip(*(block[i] for block in bills)))))
    if not valid:
        return False, len(raw[0]), 0, 0, "empty"
    equations = set()
    for j in range(d):
        unit = (0,)*j + (1,) + (0,)*(d-1-j)
        equations.update({(0,)+unit, (-1,)+unit})
    for rows in bills + [valid]:
        for x, y in combinations(rows, 2):
            plane = primitive(tuple(a-b for a, b in zip(x, y)))
            # Omit planes that are identical everywhere or miss the entire box.
            if not any(plane[1:]):
                continue
            if plane[0]+sum(min(0, v) for v in plane[1:]) > 0:
                continue
            if plane[0]+sum(max(0, v) for v in plane[1:]) < 0:
                continue
            equations.add(plane if next(x for x in plane[1:] if x) > 0
                          else tuple(-x for x in plane))
    points = arrangement(d, tuple(sorted(equations)))
    bad = None
    for v in points:
        gap = minimum(valid, v) - sum(minimum(B, v) for B in bills)
        assert gap >= 0
        if gap and bad is None:
            bad = {"prices": [str(Q(x, v[0])) for x in v[1:]],
                   "gap_exact_reports": str(Q(gap, L*v[0]))}
    return bad is None, len(raw[0]), len(valid), len(points), bad

# Exact min-cardinality set cover of bits. Columns may be chosen repeatedly
# in the recurrence; each chosen column removes at least one remaining bit.
def minimum_cover(goal, candidates):
    if not goal:
        return ()
    masks = sorted(set(y & goal for y in candidates if y & goal),
                   key=lambda x: (-x.bit_count(), x))
    maximal = []
    for y in masks:
        if not any(y | v == v for v in maximal):
            maximal.append(y)
    banks = sorted(((1 << i, [v for v in maximal if v >> i & 1])
                    for i in range(goal.bit_length()) if goal >> i & 1),
                   key=lambda pair: len(pair[1]))
    assert banks[0][1]
    @lru_cache(None)
    def solve(left):
        if not left:
            return ()
        # Pivot on one remaining constraint, not just one remaining graph edge.
        options = next(row for bit, row in banks if left & bit)
        branches = {}
        for mask in options:
            rest = left & ~mask
            if not rest:
                return (mask,)
            branches[rest] = mask
        return min(((mask,) + solve(rest) for rest, mask in branches.items()),
                   key=len)
    return solve(goal)

def column_table(n, edges):
    columns = {}
    for signs in product((-1, 0, 1), repeat=n):
        cross = sum(1 << t for t, (i, j) in enumerate(edges)
                    if signs[i] >= 0 and signs[j] >= 0 and signs[i] != signs[j])
        cover = sum(1 << (2*i + bit) for i, bit in enumerate(signs) if bit >= 0)
        columns[(cross, cover)] = signs
    return columns

def minimum_tags(n, edges, G, table):
    d = len(edges)
    signed = {cross | (s << d): row for (cross, s), row in table.items()
              if (cross & ~G) == 0}
    bicliques = {x & ((1 << d) - 1) for x in signed}
    bc = len(minimum_cover(G, bicliques))
    optimum = minimum_cover(G | (((1 << (2*n))-1) << d), signed)
    assert bc <= len(optimum) <= bc + 2
    return bc, [signed[m] for m in optimum]

def balanced(columns):
    nodes = []
    for row in zip(*columns):
        k = Counter(row)
        assert k[0] and k[1]
        a = tuple((Z if bit < 0 else Q(1, 2*k[bit]), Node(Q(max(0, bit))))
                  for bit in row)
        nodes.append(Node(H, ALL, (a,)))
    return tuple(nodes)

def check_graph(name, n, edges, G, table, totals):
    bc, columns = minimum_tags(n, edges, G, table)
    nodes = balanced(columns)
    assert all(map(fixed, nodes))
    legal = []
    for mask in range(1, 1 << n):
        pop = tuple(x for i, x in enumerate(nodes) if mask >> i & 1)
        feasible, _, _, pts, _ = direct(pop)
        clear = not any(G >> k & mask >> i & mask >> j & 1
                        for k, (i, j) in enumerate(edges))
        assert passes(pop) == feasible == clear
        if feasible:
            legal.append(mask)
        totals.update(subsets=1, vertices=pts, accepted=int(feasible))
    width = len(minimum_cover((1 << n)-1, legal))
    totals.update(graphs=1, **{"tag_minus_bc_"+str(len(columns)-bc): 1})
    if name:
        return dict(n=n, edges=[p for k, p in enumerate(edges) if G >> k & 1],
                    bicliques=bc, tags=len(columns), names=width,
                    columns=[''.join('.' if x < 0 else str(x) for x in c)
                             for c in columns])

def graphs():
    totals, detail = Counter(), {}
    for n in range(1, 6):
        edges = tuple(combinations(range(n), 2))
        table = column_table(n, edges)
        if n <= 4:
            cases = [(None, G) for G in range(1 << len(edges))]
        else:
            def mask(links):
                return sum(1 << edges.index(e) for e in links)
            cases = [("complete", (1 << len(edges))-1),
                     ("matching_and_isolate", mask([(0,1), (2,3)])),
                     ("cycle", mask([(0,1),(1,2),(2,3),(3,4),(0,4)]))]
            special = {G: name for name, G in cases}
            cases = [(special.get(G), G) for G in range(1 << len(edges))]
        for name, G in cases:
            row = check_graph(name, n, edges, G, table, totals)
            if name:
                detail[name] = row
    assert detail["matching_and_isolate"]["names"] == 2
    assert detail["matching_and_isolate"]["tags"] == 4
    assert detail["complete"]["tags"] == 3
    return dict(totals=totals, detail=detail)

# Depth-two and depth-three checks. In all cases absent rows can carry
# arbitrary counterfactual labels; a zero-probability stop is not reported.
def reveal(p):
    return Node(p, ALL, (arm(Node(Z), Node(I), 1-p),))

def slope(q):
    return Node(H, ALL, (arm(reveal(H), reveal(H), q),))

def triple(e):
    return tuple(Node(H, ALL, (((q, Node(Z, mark)), (H-q, Node(Z)), (H, Node(I))),))
                 for q, mark in ((H,3),(H,5),(e,6)))

def spine(y, rate):
    dummy = Node(H)
    return Node(H, ALL, (((rate, y), (1-rate, dummy), (Z,dummy)),))

def dynamic():
    records = {}
    def sweep(key, histories, k=3, binding=False):
        by_set, tally, first = {}, Counter(), None
        for size in range(1, min(len(histories), k)+1):
            for ids in combinations(range(len(histories)), size):
                pop = tuple(histories[i] for i in ids)
                ok, plans, eligible, vertices, conflict = direct(pop)
                assert passes(pop) == ok
                if not ok and first is None:
                    first = dict(indices=ids, detail=conflict)
                if size == 1:
                    assert ok
                if size > 2:
                    pairs = all(by_set[pair] for pair in combinations(ids, 2))
                    if not binding:
                        assert pairs == ok
                    tally.update(pairwise_not_joint=int(pairs and not ok))
                by_set[ids] = ok
                tally.update(cases=1, accepted=int(ok), fixed=int(all(map(fixed, pop))),
                             vertices=vertices, shapes=plans, eligible=eligible)
        records[key] = dict(counts=tally, first_failure=first)
        return by_set

    pair = sweep("slope", [slope(Z), slope(H)])
    assert not pair[(0,1)]
    # Signs for three histories. Only 0 and 2 clash.
    c = balanced([(0,-1,1), (-1,0,0), (1,1,-1)])
    one = sweep("one_edge", c)
    assert one[(0,1)] and one[(1,2)] and not one[(0,2)]
    missing = sweep("proof_missing",triple(Z),binding=True)
    tiny = sweep("proof_positive",triple(Q(1,128)),binding=True)
    assert all(missing.values()) and all(v for s, v in tiny.items() if len(s)<3)
    assert not tiny[(0,1,2)]
    # Reach the same last experiment with equal total public path mass,
    # but pay a different probability of the intermediate tariff.
    deep = [spine(spine(x, r), s) for s, r in ((H,H),(Q(1,4),I),(I,Q(1,4))) for x in c]
    spine_audit = sweep("three_moves", deep, 4)
    assert not spine_audit[(0,3)] and spine_audit[(0,1)]
    # The same observation masks may differ at hidden and live stops.
    moving = [Node(Q(1,10), ALL, (arm(reveal(p), reveal(t), q),))
              for q in (Z,H,I) for p in (Q(1,4),H) for t in (H,Q(3,4))]
    sweep("changing_bit", moving, 3)
    # Full support on the first branch is not required if it is dead.
    inactive = [Node(H, ALL, (arm(Node(H), Node(H), q),)) for q in (Z,H,I)]
    assert all(sweep("inactive", inactive).values())
    return dict(groups=records, totals=sum((d["counts"] for d in records.values()), Counter()))

if __name__ == "__main__":
    print(json.dumps(dict(graphs=graphs(), dynamic=dynamic()), indent=2, sort_keys=True))
