"""Construct causal signatures and solve the fixed-encoder replacement LP exactly.
All probabilities and the entire simplex tableau are rational. No optimizer is required.
"""
from fractions import Fraction as Q
from itertools import product


def validate(k, costs, F):
    n, nx, r, m = len(k), len(k[0]), len(k[0][0]), len(F[0])
    dim = len(costs[0][0][0])
    assert all((n, nx, r, m)) and len(F) == r and len(costs) == n
    for rows, bills in zip(k, costs, strict=True):
        assert len(rows) == nx and sum(map(sum, rows)) == 1
        for row, c in zip(rows, bills, strict=True):
            assert len(c) == len(row) == r
            for w, bill in zip(row, c, strict=True):
                assert type(w) in (int, Q) and w >= 0
                assert len(bill) == dim and all(type(x) is int and x >= 0 for x in bill)
                assert w > 0 or not any(bill)
    assert all(len(row) == m and sum(row) == 1 and all(type(p) in (int,Q) and p >= 0 for p in row)
               for row in F)
    return n, nx, r, m


def deterministic(labels, width=None):
    m = max(labels) + 1 if width is None else width
    return tuple(tuple(Q(j == z) for j in range(m)) for z in labels)


def signatures(k, c):
    n, nx, r, _ = validate(k, c, deterministic([0]*len(k[0][0])))
    sig, w = [], []
    for j in range(r):
        col = tuple(Q(k[i][x][j]) for i in range(n) for x in range(nx))
        bill = tuple(tuple(c[i][x][j]) for i in range(n) for x in range(nx))
        w.append(sum(col))
        if not w[-1]:
            raise ValueError("restrict the width formula to live letters")
        sig.append((tuple(a/w[-1] for a in col), bill))
    return sig, w


def codebook(k, c):
    sig, _ = signatures(k, c)
    names = {}
    return tuple(names.setdefault(s, len(names)) for s in sig)


def reconstruct(k, c, F):
    """Return the Bayes reverse on cells with a single signature, or a collision."""
    _, _, r, m = validate(k, c, F)
    sig, w = signatures(k, c)
    G = []
    for a in range(m):
        used = [j for j in range(r) if F[j][a]]
        if not used:
            G.append(tuple(Q(j == 0) for j in range(r)))
            continue
        for j in used[1:]:
            if sig[used[0]] != sig[j]:
                return None, (used[0], j, a)
        W = sum(w[j]*F[j][a] for j in used)
        G.append(tuple(w[j]*F[j][a]/W for j in range(r)))
    return tuple(G), None


def assign(sig, allowed):
    """Exact permission solver over signal sets still needing service.
    A physical label assigned one signature can take every compatible remaining writer.
    """
    n, m = len(sig), len(allowed[0])
    assert len(allowed) == n and all(len(row) == m for row in allowed)
    covered = {0: ()}
    for a in range(m):
        choices = {}
        for r in range(n):
            if allowed[r][a]:
                choices[sig[r]] = choices.get(sig[r], 0) | (1 << r)
        updates = {}
        for old, path in covered.items():
            for mask in tuple(choices.values()) or (0,):
                updates.setdefault(old | mask, path + (mask,))
        # Masks with fewer covered letters cannot open additional edges.
        covered = {b: p for b, p in updates.items() if not any((b | t) == t and b != t for t in updates)}
    path = covered.get((1 << n) - 1)
    if path is None:
        return None
    return tuple(next(j for j, mask in enumerate(path) if (mask >> r) & 1) for r in range(n))


def simplex(A, b, objective):
    """max c.x with Ax<=b, b>=0 and x>=0. Bland's pivot rule from the slack basis."""
    nr, nc = len(b), len(objective)
    assert all(v >= 0 for v in b)
    tab = [[Q(a) for a in row] + [Q(i == j) for j in range(nr)] + [Q(b[i])]
           for i, row in enumerate(A)]
    tab += [[-Q(x) for x in objective] + [Q(0)]*(nr+1)]
    basis = [nc+i for i in range(nr)]
    pivots = 0
    while True:
        ent = next((j for j, x in enumerate(tab[-1][:-1]) if x < 0), None)
        if ent is None:
            break
        options = [(tab[i][-1]/tab[i][ent], basis[i], i) for i in range(nr) if tab[i][ent] > 0]
        if not options:
            raise RuntimeError("unexpected unbounded matching LP")
        _, _, leave = min(options)
        q = tab[leave][ent]
        tab[leave] = [x/q for x in tab[leave]]
        for i in range(nr+1):
            if i != leave and tab[i][ent]:
                u = tab[i][ent]
                tab[i] = [x-u*y if y else x for x, y in zip(tab[i],tab[leave],strict=True)]
        basis[leave] = ent
        pivots += 1
    ans = [Q(0)]*(nc+nr)
    for pos, name in enumerate(basis):
        ans[name] = tab[pos][-1]
    return tab[-1][-1], ans[:nc], tab[-1][nc:-1], pivots


def solve(k, costs, F):
    """Minimize worst entrance TV with hard guards by maximizing guaranteed matched mass.
    The input is k[entrance][hidden external exit][readable row].
    """
    n, nx, r, m = validate(k, costs, F)
    outputs = tuple(product(range(n), range(nx), range(r)))
    L = len(outputs)
    allow = []
    for a in range(m):
        pool = set(range(r))
        for i, x, old in outputs:
            if k[i][x][old] and F[old][a]:
                pool.intersection_update(s for s in range(r) if k[i][x][s] > 0 and
                    all(v >= u for u,v in zip(costs[i][x][old], costs[i][x][s], strict=True)))
        if not pool:
            return {"value": None, "empty": a}
        allow.append(tuple(sorted(pool)))

    alpha = [[[sum(Q(k[i][x][old])*F[old][a] for old in range(r)) for a in range(m)]
              for x in range(nx)] for i in range(n)]
    edges = [(a, s) for a in range(m) for s in allow[a]]
    h = len(edges)
    # Variables are allowed decoder entries, matched probabilities, guaranteed hit z.
    N = h + L + 1
    matrix, rhs = [], []

    def add(entries, bound):
        row = [Q(0)]*N
        for j, value in entries:
            row[j] = Q(value)
        matrix.append(row)
        rhs.append(Q(bound))

    for a in range(m):
        add(((j, 1) for j,(u,_) in enumerate(edges) if u == a), 1)
    for pos,(i,x,s) in enumerate(outputs):
        add([(h+pos,1)], k[i][x][s])
    for pos,(i,x,s) in enumerate(outputs):
        add([(h+pos,1)]+[(j,-alpha[i][x][a]) for j,(a,z) in enumerate(edges) if z == s], 0)
    for i in range(n):
        add([(-1,1)]+[(h+pos,-1) for pos,(v,_,_) in enumerate(outputs) if v == i], 0)

    hit, xs, dual, pivots = simplex(matrix, rhs, [0]*(N-1)+[1])
    decoder = [[Q(0)]*r for _ in range(m)]
    for j,(a,s) in enumerate(edges):
        decoder[a][s] = xs[j]
    for a,row in enumerate(decoder):
        # Top up a substochastic optimizer on an allowed output.
        row[allow[a][0]] += 1-sum(row)
    tv = []
    for i in range(n):
        diff = (sum(alpha[i][x][a]*decoder[a][s] for a in range(m))-k[i][x][s]
                for x in range(nx) for s in range(r))
        tv.append(sum(max(Q(0),u) for u in diff))
    assert max(tv) == 1-hit
    return {"value": 1-hit, "decoder":decoder, "tv":tv, "allowed":allow,
            "dual": [dual[:m],dual[m:m+L],dual[m+L:m+2*L],dual[m+2*L:]],
            "pivots":pivots, "variables":N, "constraints":len(rhs)}
