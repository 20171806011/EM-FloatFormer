"""Finite independent arithmetic replay. Python 3 standard library only."""
from fractions import Fraction as F
from itertools import product, combinations
from functools import lru_cache
from math import ceil
import json

ZERO, ONE = F(0), F(1)


def ceil_grid(x, q):
    return x if q is None else F(ceil(q*x), q)


def dominates(u, v):
    # None is an unsafe state, never an erased probability mass.
    return all(y is None or (x is not None and x <= y) for x, y in zip(u, v))


def prune(vectors):
    ordered = sorted(set(vectors), key=lambda v: (v.count(None), sum(x for x in v if x is not None)))
    out = []
    for v in ordered:
        if not any(dominates(u, v) for u in out):
            out.append(v)
    return set(out)


# Four scored states (hidden model x bit, visible mode m) share two rows.
# Each phase has one common binary setting g. Cost tables are abstract
# nonnegative gaps for testing the recurrence, not measured physical data.
@lru_cache(None)
def primitive(t, g, s, a, hard):
    x, m = divmod(s, 2)
    legal = not (hard and x == 1 and m == 1 and a == 1 and t == 0)
    desired = x ^ m ^ (g & (1-m)) ^ (t % 2)
    cost = F(int(a != desired), 2+t)
    r = (a ^ m ^ g ^ (t % 2))
    p = F(1, 3) if a == 1 and t == 1 else (F(1, 2) if t == 2 else ONE)
    return legal, cost, ((2*x+r,p), (2*x+1-r,ONE-p))


def step(t, g, choices, v, hard, grid):
    out = []
    for s in range(4):
        q = choices[s % 2]
        value = ZERO
        for a, mu in enumerate([1-q, q]):
            if mu == 0:
                continue
            ok, gap, transitions = primitive(t, g, s, a, hard)
            if not ok or any(p > 0 and v[j] is None for j, p in transitions):
                value = None
                break
            value += mu * (gap + sum(p*v[j] for j, p in transitions if p))
        out.append(None if value is None else ceil_grid(value, grid))
    return tuple(out)


def direct(program, stop, hard, grid):
    """Separate top-down full tree for the fixed program, without profile caching."""
    def tree(s, remaining):
        if not remaining:
            return stop[s]
        t = remaining-1
        g, row0, row1 = program[t]
        p1 = [row0,row1][s%2]
        total = ZERO
        for a, r in enumerate((1-p1,p1)):
            if not r:
                continue
            ok, gap, children = primitive(t, g, s, a, hard)
            if not ok:
                return None
            child_cost = ZERO
            for y, mass in children:
                if not mass:
                    continue
                v = tree(y, t)
                if v is None:
                    return None
                child_cost += mass*v
            total += r*(gap + child_cost)
        return ceil_grid(total, grid)
    return tuple(tree(i, len(program)) for i in range(4))


def closed_zero(stop, hard, depth):
    sets = {frozenset(i for i, v in enumerate(stop) if v == 0)}
    for t in range(depth):
        tmp = set()
        for U, (g,a0,a1) in product(sets, product(range(2), repeat=3)):
            D = set()
            for s in range(4):
                ok, gap, K = primitive(t, g, s, [a0,a1][s%2], hard)
                if ok and not gap and all(j in U for j, p in K if p):
                    D.add(s)
            tmp.add(frozenset(D))
        sets = {D for D in tmp if not any(D < V for V in tmp)}
    return sets


def profile_replay(hard=False):
    values = [ZERO, F(1, 2), ONE]
    steps = list(product((0, 1), values, values))
    stop = (ZERO, ZERO, ZERO, None if hard else ZERO)
    depth = 3
    frontiers = {}
    for grid in (None, 7):
        profiles = {stop}
        widths = []
        for t in range(depth):
            # Every action pair is applied to ONE common suffix.
            profiles = prune(step(t,g,(a0,a1),v,hard,grid)
                for v in profiles for g,a0,a1 in steps)
            widths.append(len(profiles))
        frontiers[grid] = (profiles,widths)
    raw = {None: set(), 7: set()}
    checked = 0
    for program in product(steps, repeat=depth):
        v, u = [direct(program, stop, hard, q) for q in (None, 7)]
        for a,b in zip(v,u):
            assert (a is None) == (b is None)
            if a is not None:
                assert a <= b <= a+F(depth+1,7)
        raw[None].add(v)
        raw[7].add(u)
        checked += 1
    for q in raw:
        assert prune(raw[q]) == frontiers[q][0]
    zero = {frozenset(i for i,z in enumerate(v) if z == 0) for v in frontiers[None][0]}
    zero = {D for D in zero if not any(D<T for T in zero)}
    assert zero == closed_zero(stop,hard,depth)
    root = lambda v: max(v[0],v[2])
    opts = [min(root(v) for v in frontiers[q][0] if v[0] is not None and v[2] is not None)
            for q in (None,7)]
    assert opts[0] <= opts[1] <= opts[0]+F(depth+1, 7)
    return {"programs_direct":checked, "depth":depth, "terminal_unsafe":hard,
            "widths_exact":frontiers[None][1], "widths_grid7":frontiers[7][1],
            "exact_opt":str(opts[0]), "grid7_opt":str(opts[1]),
            "zero_maxima":sorted(sorted(S) for S in zero),
            "distinct_exact":len(raw[None]), "unsafe_profiles":sum(None in v for v in raw[None])}


def assay(p, q):
    # The two terminal decision rows have probabilities x,y of reporting model 1.
    # The first probe choice is forgotten; both branches use the very same x,y.
    opts = []
    for X,Y in product(range(q+1), repeat=2):
        x,y = F(X,q),F(Y,q)
        # Probe 1 with probability z. R0,R1 are affine and parallel in z,
        # so an endpoint is optimal for the fixed terminal pair.
        for z in (0,1):
            r0 = x + p*(1-z)*(y-x)
            r1 = 1-x-p*z*(y-x)
            opts.append(ceil_grid(max(r0,r1),q))
    value = min(opts)
    true = (1-p)/(2-p)
    assert true <= value <= true+F(3,q)
    return str(value)


def star_code(alpha0, alpha, L):
    m = len(alpha)
    ids = range(m)
    U = sorted(ids,key=lambda j:alpha[j])[:L]
    best = 1/(1/alpha0+sum(1/alpha[j] for j in U))
    direct = min(1/(1/alpha0+sum(1/alpha[j] for j in S))
                 for r in range(1,L+1) for S in combinations(ids,r))
    assert direct == best
    c = 1-best/alpha0
    slack = [best/alpha[j] for j in U]
    assert sum(slack) == c
    # Entropy-minimal seed sorted by largest available deficit first.
    law = [1-c+slack[0], *slack[1:]]
    assert sum(law) == 1 and law == sorted(law,reverse=True)
    hub = ZERO
    sat_errors = [ZERO]*m
    for j, budget, l in zip(U,slack,law,strict=True):
        hit = budget/l
        assert 0 < hit <= 1
        hub += l*hit
        sat_errors[j] += l*hit
    weighted = [alpha0*(1-hub)] + [v*e for v,e in zip(alpha,sat_errors)]
    assert max(weighted) == best
    assert all(sum(law[:r]) == 1-c+sum(slack[:r]) for r in range(1,L+1))
    return str(best), list(map(str,law))


def seed_tests():
    tests = 0
    for m in range(1,6):
        for a0 in (ONE,F(2,3)):
            for alpha in product([ONE,F(1,2),F(3,4)], repeat=m):
                for L in range(1,m+1):
                    star_code(a0, alpha, L)
                    tests += 1

    # Independent explicit row policies, including wrong satellite outputs.
    grid = [F(i,3) for i in range(4)]
    laws = [(x,y,1-x-y) for x,y in product(grid,repeat=2) if x+y<=1]
    singles = set()
    for x,r0,r1 in product(grid,laws,laws):
        singles.add((x*r0[0]+(1-x)*r1[0], r0[1],r1[2]))
    assert all(c<=max(1-d0,1-d1) for c,d0,d1 in singles)
    pairs = 0
    for v,w in product(singles,repeat=2):
        for l in grid:
            c,d0,d1 = [l*x+(1-l)*y for x,y in zip(v,w)]
            assert c<=(1-d0)+(1-d1)
            assert max(l,1-l) <= 1-c+max(1-d0,1-d1)
            pairs += 1
    return {"weighted_profiles":tests,"one_seed_distinct_profiles":len(singles),
            "two_seed_profile_mixtures":pairs,
            "equal_weight_three_slots":[star_code(ONE,[ONE]*3,i) for i in [1,2,3]],
            "heterogeneous":[star_code(F(4,5),[F(1,3),F(1,2),F(1)],i)
                             for i in [1,2,3]]}


def main():
    print(json.dumps({"common_suffix":[profile_replay(False),profile_replay(True)],
        "assay_grid_denominators":[1,2,3,4,8,16,32],
        "assay_grids":{str(p): [assay(p,q) for q in (1,2,3,4,8,16,32)]
                       for p in [F(1,3),F(1,2),F(3,4)]},
        "shared_seed":seed_tests()},indent=2,sort_keys=True))


if __name__ == "__main__":
    main()
