"""A vertex audit of all real atom weights in the selected rational cases.

Uses only the archived data, half-L1, an independent polyhedral oracle
and physical cutoffs. No package imports and no floating point.
"""
from fractions import Fraction as F
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("enable assertions")


def parse(x):
    if isinstance(x, str) and x[:1] in "0123456789-":
        return F(x)
    if isinstance(x, dict):
        return {k: parse(v) for k, v in x.items()}
    if isinstance(x, list):
        return tuple(map(parse, x))
    return x


def check(A):
    p, q = A
    assert len(p) == len(q) and sum(p) == sum(q) == 1 and min(p+q) >= 0
    assert all(y or not x for x, y in zip(p, q))


def base(c=F(1, 2)):
    first = (1/(1+c), c/(1+c))
    return first, first[::-1]


def norm(A, u, v):
    return sum(abs(u*p-v*q) for p, q in zip(*A))/2


def loss(A, C):
    return sum(norm(A, u, v) for u, v in zip(*C))


def boundaries(B):
    check(B)
    return sorted({F()} | {q/p for p, q in zip(*B) if p})


@cache
def candidates(B, rho):
    # For each sign sector of u*B.left - v*B.right, the remainder
    # objective is convex. At a vertex of the budget slice, at most
    # two dimensions of the local product face can remain free.
    slopes, pool = boundaries(B), set()
    assert 0 < rho <= 1
    for k in range(1//rho):
        for s in combinations_with_replacement(slopes, k):
            V = 1-rho*k
            U = 1-rho*sum(s)
            if U < 0:
                continue
            locked = tuple((rho*x, rho) for x in s)

            def include(*free):
                atoms = tuple(sorted((*locked, *free)))
                if all(u >= 0 and v >= rho for u, v in free):
                    assert sum(u for u, v in atoms) == sum(v for u, v in atoms) == 1
                    pool.add(atoms)
            include((U, V))  # at most one unlocked atom
            if V >= 2*rho:
                for x in slopes:  # one ratio boundary, one floor
                    u = x*(V-rho)
                    include((u, V-rho), (U-u, rho))
                for x, y in combinations(slopes, 2):  # two distinct ratio boundaries
                    v = (y*V-U)/(y-x)
                    include((x*v, v), (y*(V-v), V-v))
    return tuple(sorted(pool))


@cache
def extended(B):
    # Remove the floor. Split atoms along sector rays then use both
    # normalization equations. Include the v=0 ray for the supremum.
    slopes = boundaries(B)
    pool = {((F(1), F(1)),)}
    for x in slopes:
        if x <= 1:
            pool.add(((x, F(1)), (1-x, F(0))))
    for x, y in combinations(slopes, 2):
        if x <= 1 <= y:
            a = (y-1)/(y-x)
            pool.add(((x*a, a), (y*(1-a), 1-a)))
    return tuple(sorted(pool))


def maximize(A, B, pool):
    @cache
    def diff(uv):
        return norm(A, *uv)-norm(B, *uv)
    return max(sum(map(diff, atoms)) for atoms in pool)


def cases(rows):
    count = strict = 0
    groups, levels = {}, {}
    for w in rows:
        A, H, rho = w["A"], w["probes"], w["floor"]
        check(A)
        B = base(w["c"])
        for C in H:
            check(C)
            assert len(C[1]) == 2 and min(C[1]) >= rho
        assert len(H) == 3
        assert tuple(loss(A, C)-loss(B, C) for C in H) == w["values"]
        X, Y = (sum(max(F(), w["c"]*q-p) for p, q in zip(*E)) for E in (A, A[::-1]))
        assert w["deficits"] == (X, Y)
        pool = candidates(B, rho)
        lo = maximize(A, B, pool)
        hi = maximize(A, B, extended(B))
        assert lo == w["restricted"] == max(w["values"])
        assert hi == w["unrestricted"] and (1-rho)*hi <= lo <= hi
        count += len(pool)
        strict += lo < hi
        levels.setdefault((w["c"], rho), []).append((A, lo))
        if rho == w["c"]/(1+w["c"]):
            assert max(w["values"][:2]) == lo and w["values"][1] == w["values"][2]
        if w["c"] == F(1, 2):
            groups.setdefault(rho, []).append((A, lo))
    split_count = 0
    for rho, group in groups.items():
        for ((A, l), (D, r)), cap in zip(combinations(group[:3], 2),
                                          (F(9, 20), F(1, 4), F(7, 20))):
            both = tuple(tuple(w/2 for w in m+n) for m, n in zip(A, D))
            check(both)
            assert 2*maximize(both, base(), extended(base())) == cap
            if rho < F(1, 3):
                assert cap < l+r
                split_count += 1
    generic = edges = 0
    for (c, rho), group in levels.items():
        assert len(group) == 16
        B = base(c)
        edges += rho == c/(1+c)
        for index, ((A, l), (D, r)) in enumerate(combinations(group[-3:], 2)):
            both = tuple(tuple(w/2 for w in m+n) for m, n in zip(A, D))
            check(both)
            if index == 0 or rho < c/(1+c):
                assert 2*maximize(both, B, extended(B)) < l+r
                generic += 1
    print("probes: generic incompatible pairs", generic, "two-probe edges", edges)
    print("probes: real slices", len(rows), "candidate evaluations", count,
          "strict floor losses", strict, "incompatible pairs", split_count)


def physical(p, q, C):
    # All binary monotone tests. The old side can buy on empty bills,
    # the new side has to skip, as shown by strictly positive spent mass.
    check((p, q))
    check(C)
    U, V = C
    assert len(U) == len(V) == 2 and sum(min(u, v) for u, v in zip(U, V)) > 0
    n = len(q)
    return max(sum(u*sum(p[j:])-v*sum(q[j:]) for u, v, j in zip(U, V, (x, y)))
               for x, y in product(range(n+1), repeat=2) if (U[0]-V[0])*(y-x) >= 0)


def report(q, Fares, slack, hit):
    # Earliest affordable output, given only the maximum sender of each name.
    # Legal and weakly better in the monotone tasks than any table with those maxima.
    p = [F()]*len(q)
    for i, mass in enumerate(q):
        a = min(h for h in hit if h >= i)
        b = min(j for j, y in enumerate(Fares) if y+slack >= Fares[a])
        p[b] += mass
    return tuple(p)


def trials(data):
    cases = ties = rejects = paths = 0
    B = base()
    eighth = F(1, 8)
    for row in data:
        t, q, code = row["t"], row["q"], row["code"]
        assert q == (F(1, 2), F(3, 8)+t, eighth-t)
        p, W, G = code["output"], code["writer"], code["decoder"]
        assert len(G) == code["names"] == 2 and len(W) == 3
        for i, m in enumerate(W):
            assert 0 <= m < 2 and min(G[m]) >= 0 and sum(G[m]) == 1
            for j, g in enumerate(G[m]):
                if g:
                    assert i+1 + (3-j-1) <= 3
                    paths += 1
        assert p == tuple(sum(q[i]*G[m][j] for i, m in enumerate(W)) for j in range(3))
        assert p == (F(1, 4), F(1, 4), F(1, 2))
        assert row["critical"] == t/(eighth+t)
        assert maximize((p, q), B, extended(B)) == t+eighth
        # High and low sector constraints on all physical cutoffs, no hull.
        costs = (1, 2, 3)
        pure = [report(q, costs, 0, hit) for hit in ((2,), (0, 2), (1, 2), (0, 1, 2))]
        restricted = []
        for v in pure:
            def upper(atoms):
                C = tuple(zip(*atoms))
                return sum(max(u*sum(v[j:])-w*sum(q[j:]) for j in range(4)) for u, w in atoms) - loss(B, C)
            restricted.append(max(upper(atoms) for atoms in extended(B)))
        assert min(restricted[:3]) == t+eighth
        assert min(n for n, d in zip((1, 2, 2, 3), restricted) if d <= eighth) == row["width"]
        # A decoder with one output per name has to omit the first or second rank.
        # Check both attaining maps using a ray-based statistical oracle.
        pure_fees = tuple(maximize((v, q), B, extended(B)) for v in pure[1:3])
        assert pure_fees == row["two_pure"] == (F(5, 24)+t, F(1, 4))
        assert min(pure_fees) > t+eighth == restricted[1]
        for test in row["tests"]:
            cases += 1
            H, rho = test["probes"], test["floor"]
            assert 0 < rho <= F(1, 3) and all(min(C[1]) >= rho for C in H)
            def scores(r):
                return tuple(physical(r, q, C)-loss(B, C) for C in H)
            assert test["scores"] == scores(p)
            by_size = tuple(max(scores(r)) for r in pure[:3])
            assert by_size == test["optima"]
            assert min(by_size) == test["minimum"] == (1-rho)*(eighth+t)
            assert test["rejects"] == (min(by_size) > eighth) == (rho < row["critical"])
            ties += rho == row["critical"]
            rejects += test["rejects"]
    print("probes: three-rank budgets", cases, "ties", ties, "rejections", rejects,
          "installed positive paths", paths)


def install(w):
    q, yes, no = w["q"], w["fit"], w["poor"]
    assert q == (F(1, 2), F(13, 32), F(3, 32)) and yes["ok"] and not no["ok"]
    edges = tuple((m, j) for m in range(2) for j in range(3) if j >= 2*m)
    assert yes["edges"] == no["edges"] == edges
    G = yes["decoder"]
    assert all(min(row) >= 0 and sum(row) == 1 for row in G)
    assert all((m, j) in edges for m in range(2) for j in range(3) if G[m][j])
    out = tuple(q[0]*G[0][j]+(q[1]+q[2])*G[1][j] for j in range(3))
    assert yes["actual"] == ((out, q),)
    assert yes["allowance"] == (0, maximize((out, q), base(), extended(base())))
    assert yes["allowance"][1] == F(5, 32)
    # Coordinates are G[0,2], G[1,2], beta and the three epigraph
    # variables at price 2. All other coefficients are zero.
    rows = {
        ("row", 1, -1): (0, -1, 0, 0, 0, 0, -1),
        ("split_limit",): (0, 0, 1, 0, 0, 0, F(1, 8)),
        ("moving_hinge", 0, 2, 0, 2): (q[0], 1-q[0], 0, 0, 0, -1, 2*q[2]),
        ("moving_bound", 0, 2): (0, 0, -1, 1, 1, 1, F(1, 8)),
    }
    assert all(k in rows and b >= 0 for k, b in no["dual"])
    z = [sum(rows[k][i]*b for k, b in no["dual"]) for i in range(7)]
    assert min(z[:-1]) >= 0 and z[-1] == no["contradiction"] == F(-1, 56)
    print("probes: local reader prices 1/8 rejected by", z[-1], "5/32 feasible, pure fees for 7 sources")


def blind(w):
    A, B, t = w["A"], base(), w["t"]
    check(A)
    assert 0 < t < w["radius"] and t < F(1, 10**100)
    assert A[1] == (F(1, 2), F(3, 8)+t, F(1, 8)-t)
    H = w["probes"]
    assert len(H) == len(w["reserves"]) == len(w["gaps"])
    for C, r, a in zip(H, w["reserves"], w["gaps"]):
        check(C)
        assert a == loss(A, C)-loss(B, C) and t < r
        assert r == max(v for u, v in zip(*C) if 0 < v <= u)/12
        assert a+r <= F(1, 8)+t
    assert max(w["gaps"]) < F(1, 8) < max(loss(A, C)-loss(B, C) for C in w["source_tests"])
    print("probes: blind menu", len(H), "source-specific menu", len(w["source_tests"]),
          "perturbation below 10^-100")


def pairs(rows):
    B = base()
    H = ((F(1), F(0)), (F(1, 2), F(1, 2))), B
    for w in rows:
        q, c, s = w["q"], w["fees"], w["slack"]
        p = report(q, c, s, (1,))
        v = tuple(physical(p, q, C)-loss(B, C) for C in H)
        assert max(v) == w["d"]
        assert w["values"] == tuple(physical(w["output"], q, C)-loss(B, C) for C in H)
        assert max(w["values"]) == maximize((w["output"], q), B, extended(B)) == w["d"]
        assert w["output"] == (q if s >= c[1]-c[0] else (0, 1))
    print("probes: two-rank thresholds", len(rows))


if __name__ == "__main__":
    data = parse(json.loads((Path(__file__).parent/"records"/"probes.json").read_text()))
    cases(data["cases"])
    trials(data["trials"])
    install(data["install"])
    blind(data["blind"])
    pairs(data["two"])
