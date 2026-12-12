"""Root-only tests: exact all-prices oracle versus recursive pruning (stdlib)."""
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
    actions: tuple = ()     # actions[a][o] = (positive probability, subtree)
    def __post_init__(self):
        assert 0 <= self.p <= 1 and 0 < self.proof <= ALL
        for arm in self.actions:
            assert all(0 < q <= 1 for q, _ in arm) and sum(q for q, _ in arm) == 1

def arm(x, y, q=H):
    return ((q, x), (1 - q, y))

def risk(x):
    return x.p*(1 - x.p)

# Side A: scalar test being audited, plus the all-node economic comparator.
@lru_cache(None)
def statistics(x):
    offers = tuple(risk(x) - sum(q*(risk(y) - statistics(y)[0]) for q, y in a)
                   for a in x.actions)
    return max((Z,) + offers), offers

def profile(x, b=I, w=I):
    U, A = statistics(x)
    T = min(b, w*U)
    name = (T, w if T else None, x.p if T < b else None)
    proofs = [x.proof] if T < b else []
    rows = []
    for a, v in zip(x.actions, A):
        headroom = max(Z, T-w*(U-v))
        branch = []
        if headroom:
            for q, y in a:
                token, table = profile(y, headroom, w*q)
                branch.append(token)
                proofs.extend(table)
        rows.append((headroom, tuple(branch)))
    return name + (tuple(rows),), tuple(proofs)

def all_nodes(x):
    _, A = statistics(x)
    rows, proofs = [], [x.proof]
    for a, v in zip(x.actions, A):
        children = []
        for q, y in a:
            sub, table = all_nodes(y)
            children.append((q if v > 0 and statistics(y)[0] else None, sub))
            proofs.extend(table)
        rows.append((max(v, Z), tuple(children)))
    return (x.p, tuple(rows)), tuple(proofs)

def overlap(bits):
    m = ALL
    for mask in bits:
        m &= mask
    return bool(m)

def labeltest(pop, fn):
    names, tables = zip(*(fn(x) for x in pop))
    same = len(set(names)) == 1
    if same:
        assert len(set(map(len, tables))) == 1
    return same, same and all(map(overlap, zip(*tables)))

def calibrated(x):
    return all(sum(q*y.p for q, y in a) == x.p and all(calibrated(y) for _, y in a)
               for a in x.actions)

def duty(x, owed=True):
    receipts = [x.proof] if owed else []
    for a, v in zip(x.actions, statistics(x)[1]):
        if v > 0:
            for q, y in a:
                receipts.extend(duty(y, v > q*statistics(y)[0]))
    return tuple(receipts)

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
                forecasts += means
                proofs += receipts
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

def direct(pop):
    keys = tuple(menu(pop[0]))
    coords = {x: i+1 for i, x in enumerate(keys)}
    d = len(keys)
    assert all(tuple(menu(x)) == keys for x in pop)
    raw = [tuple(plans(x, coords)) for x in pop]
    assert len({tuple(z[0] for z in block) for block in raw}) == 1
    L = lcm(*(x.denominator for block in raw for z in block for x in z[1]))
    bills = [[tuple(int(L*x) for x in z[1]) for z in block] for block in raw]
    valid = []
    for i, aligned in enumerate(zip(*raw)):
        if len({z[2] for z in aligned}) == 1 and all(map(overlap, zip(*(z[3] for z in aligned)))):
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

counts = defaultdict(Counter)
samples = {}
def audit(kind, pop, expect=None, name=None):
    same, predicted = labeltest(pop, profile)
    legacy, all_ok = labeltest(pop, all_nodes)
    ok, n, joint, points, conflict = direct(pop)
    assert ok == predicted, (kind, pop, ok, predicted, conflict)
    assert not all_ok or ok
    if expect is not None:
        assert ok == expect, (kind, name, pop, conflict)
    fixed = all(map(calibrated, pop))
    if fixed:
        assert same == legacy
        if legacy:
            assert all(duty(x) == profile(x)[1] for x in pop)
            assert ok == all(map(overlap, zip(*(duty(x) for x in pop))))
    counts[kind].update(cases=1, accepted=int(ok), fixed=int(fixed),
                        root_only_gain=int(ok and not all_ok), affine_vertices=points,
                        plan_families=n, eligible_plans=joint)
    if name:
        samples[name] = dict(root=ok, forced_start=all_ok, fixed_bit=fixed,
                             same_root_economics=same, same_full_economics=legacy,
                             vertices=points, conflict=conflict)
    return ok

def reveal(p, proof=ALL, leaf0=ALL):
    return Node(p, proof, (arm(Node(Z, leaf0), Node(I), 1-p),))

def immutable(delta, proof=ALL, leaf0=ALL):
    return Node(H, ALL, (arm(reveal(H+delta, proof, leaf0), Node(H-delta)),))

def moving(rootp, p, q=H, proof=ALL):
    probe = reveal(p, proof)
    return Node(rootp, ALL, (arm(probe, probe, q),))

def alternative(rootp, p):
    # Same two-action alphabet at the root and the advanced node.
    certain = arm(Node(Z), Node(I))
    partial = arm(Node(p), Node(1-p))
    main = arm(Node(H, ALL, (certain, partial)), Node(Z))
    spare = arm(Node(H), Node(H))
    return Node(rootp, ALL, (main, spare))

def chain(length, mark, i=1):
    # On a receipt list 0...0, continue; every other branch ends now.
    if length == 0:
        return Node(H, mark) if i == 0 else Node(H)
    proof = mark if i == 0 else ALL
    if length == 1:
        return reveal(H, proof)
    return Node(H, proof, (arm(chain(length-1, mark, i-1), Node(H)),))

def run():
    for i in (0, 1, 2, 4, 8, 16, 24, 28, 31):
        d = Q(i, 64)
        audit("bit_boundary", [immutable(d, p) for p in (1, 2)], i == 0,
              "intermediate_"+str(d) if i in (0, 1) else None)
        audit("bit_boundary", [immutable(d, ALL, p) for p in (1, 2)], False,
              "terminal_0" if i == 0 else None)
    # Triple, pairwise nonempty masks; triple intersection empty.
    for d in (Z, Q(1, 64)):
        tri = [immutable(d, p) for p in (3, 5, 6)]
        for pair in combinations(tri, 2):
            audit("triple", pair, True)
        audit("triple", tri, d == 0, "triple_"+str(d))
    for i in (0, 1, 2):
        audit("chain", [chain(3, p, i) for p in (1, 2)], i != 0, "chain_"+str(i))
    audit("tie", [Node(H, ALL, (arm(Node(H, p), Node(H), q),))
                  for p, q in ((1,H), (2,Q(1,3)))], True, "dormant_fixed")
    audit("tie", [Node(Z, ALL, (arm(Node(p), Node(p)),)) for p in (Z,H)],
          True, "zero_vs_negative")
    audit("tie", [Node(Z), Node(H)], False, "same_zero_shift_not_enough")
    audit("tie", [Node(H, p) for p in (1, 2)], False, "same_risk_not_enough")
    audit("tie", [Node(H, ALL, (((q, Node(Z)), (H-q, Node(Z)), (H, Node(I))),))
                  for q in (Q(1,8), Q(1,4))], True, "invisible_terminal_q")
    audit("moving", [moving(Q(1,10), p, H, proof)
                     for p, proof in ((Q(1,4), 1), (H,2))], True, "hidden_p_and_U")
    audit("moving", [moving(Q(1,20), H, q) for q in (H,Q(1,3))],
          False, "exposed_slope")
    for rp in (Q(1,20), Q(1,10)):
        audit("alternatives", [alternative(rp, p) for p in (Q(1,4), Q(1,8))],
              rp == Q(1,20), "partial_"+str(rp))
    # Exhaust pairs in two finite families. No rounding of tariffs.
    for rp in (Q(1,20), Q(1,10), Q(1,8), Q(1,4), H):
        family = [moving(rp, p, q) for p in (Q(1,8), Q(1,4), H, Q(3,4))
                  for q in (H, Q(1,3), Q(2,3))]
        for pair in combinations(family, 2):
            audit("grid_graded", pair)
    fixed = [Node(H, ALL, (arm(reveal(H, u), Node(H), q),))
             for q in (Q(1,8), Q(1,4), H, Q(3,4), Q(7,8)) for u in (1, 2, 3)]
    for pair in combinations(fixed, 2):
        audit("grid_fixed", pair)
    print(json.dumps(dict(groups=counts, examples=samples,
                          totals=sum(counts.values(), Counter())), sort_keys=True,
                     indent=2))

if __name__ == "__main__":
    run()
