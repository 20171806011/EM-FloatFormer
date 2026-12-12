"""Compile a finite marked seam to exact linear inequalities for one common reader."""
from profiles import ZERO, ONE, exact, law, pair, knots, phi
from lp import feasible


def nested(x, dims, cast):
    if not dims:
        return cast(x)
    if len(x) != dims[0]:
        raise ValueError(f"bad table, expected dimensions {dims}")
    return tuple(nested(v, dims[1:], cast) for v in x)


def flatten(rows):
    return tuple(t for row in rows for t in row)


def compile_reader(Q, view, write, old, upper, *, box=None, bounds=None, margin=None,
                   writes=None, reads=None, extra=None):
    """E hidden starts, X immutable marks, R old records, O visible input
    classes, M names, D resources. Index sets use 0,...,size-1.

    Q[e][x][r] sums to one for each e. view[r] is an O index.
    write[o] is a fixed probability row. old[e][x][r][d] is a charge.
    upper[e][x][s][d] is the allowed charge after simulating s.
    Optionally limit writes[o] or reads[m] to allowed index sets and
    add nonnegative extra[o][m][s][d]. bounds[z] caps the profile at z.
    With box and margin=d, choose a single b in [0,d] for all modes.
    Test phi_e(z) <= phi_box(z) + d-b + b*z as well as static caps.
    """
    E, X, R = len(Q), len(Q[0]), len(Q[0][0])
    O, M, D = len(write), len(write[0]), len(old[0][0][0])
    dims = (E, X, R)
    Q = nested(Q, dims, exact)
    old = nested(old, (*dims, D), exact)
    upper = nested(upper, (*dims, D), exact)
    write = nested(write, (O, M), exact)
    if len(view) != R or any(type(o) is not int or not 0 <= o < O for o in view):
        raise ValueError("bad visibility map")
    for h in Q:
        law(flatten(h))
    for o, row in enumerate(write):
        law(row)
        if writes is not None and any(x and m not in writes[o] for m, x in enumerate(row)):
            raise ValueError("writer uses a forbidden edge")
    if any(v < 0 for h in old for x in h for r in x for v in r):
        raise ValueError("negative charge")
    if extra is not None:
        extra = nested(extra, (O, M, R, D), exact)
        if any(v < 0 for o in extra for m in o for s in m for v in s):
            raise ValueError("negative extra cost")
    limits, adjustable = {}, {}
    if margin is not None:
        margin = exact(margin)
        if box is None or margin < 0:
            raise ValueError("specify a reference pair and a nonnegative margin")
    if box is not None:
        ref = pair(*box)
        target = limits if margin is None else adjustable
        target.update({z: phi(ref, z) for z in knots(ref)})
    for z, cap in (bounds or {}).items():
        z, cap = exact(z), exact(cap)
        if z < 0:
            raise ValueError("negative profile argument")
        limits[z] = min(limits.get(z, cap), cap)

    def edge(m, s):
        if reads is not None and s not in reads[m]:
            return False
        for e in range(E):
            for x in range(X):
                for r, o in enumerate(view):
                    if not (Q[e][x][r] and write[o][m]):
                        continue
                    if not Q[e][x][s]:
                        return False
                    for d in range(D):
                        cost = old[e][x][r][d] + (extra[o][m][s][d] if extra else ZERO)
                        if cost > upper[e][x][s][d]:
                            return False
        return True

    good = [(m, s) for m in range(M) for s in range(R) if edge(m, s)]
    var = {p: i for i, p in enumerate(good)}
    n = len(var)
    rows, tags = [], []

    def add(tag, a, b):
        rows.append((a, b))
        tags.append(tag)

    for m in range(M):
        for sign in (-1, 1):
            add(("row", m, sign), {j: sign for (i, _), j in var.items() if i == m}, sign)
    W = [[[sum(Q[e][x][r]*write[o][m] for r, o in enumerate(view))
           for m in range(M)] for x in range(X)] for e in range(E)]
    tests = [(z, v, False) for z, v in sorted(limits.items())]
    if margin is not None:
        split = n
        n += 1
        add(("split_limit",), {split: ONE}, margin)
        tests += [(z, v, True) for z, v in sorted(adjustable.items())]
    for e in range(E):
        for z, cap, flex in tests:
            epi = {}
            for x in range(X):
                for s in range(R):
                    eq = {var[m, s]: W[e][x][m] for m in range(M) if (m, s) in var}
                    eq[n] = -1
                    epi[n] = 1
                    n += 1
                    add(("moving_hinge" if flex else "hinge", e, z, x, s), eq, z*Q[e][x][s])
            if flex:
                epi[split] = 1-z
                add(("moving_bound", e, z), epi, cap+margin)
            else:
                add(("bound", e, z), epi, cap)

    res = feasible(rows, n)
    out = {k: v for k, v in res.items() if k not in ("x", "y")}
    out["edges"] = good
    if not res["ok"]:
        out["dual"] = [(t, y) for t, y in zip(tags, res["y"]) if y]
        return out
    G = [[ZERO]*R for _ in range(M)]
    for k, (m, s) in enumerate(good):
        G[m][s] = res["x"][k]
    for g in G:
        law(g)
    if margin is not None:
        right = res['x'][split]
        assert ZERO <= right <= margin
        out['allowance'] = (margin-right, right)
    actual = []
    for e in range(E):
        # Independent reconstruction from paths rather than W or the LP's
        # epigraph variables. All positive paths are checked, even rare ones.
        P = [[ZERO]*R for _ in range(X)]
        for x in range(X):
            for r, o in enumerate(view):
                for m in range(M):
                    for s in range(R):
                        a = Q[e][x][r]*write[o][m]*G[m][s]
                        if a:
                            assert Q[e][x][s] and (reads is None or s in reads[m])
                            for d in range(D):
                                fee = extra[o][m][s][d] if extra else ZERO
                                assert old[e][x][r][d]+fee <= upper[e][x][s][d]
                        P[x][s] += a
        B = pair(flatten(P), flatten(Q[e]))
        assert all(phi(B, z) <= cap for z, cap in limits.items())
        if margin is not None:
            assert all(phi(B, z) <= cap+margin-right+right*z for z, cap in adjustable.items())
        actual.append(B)
    return dict(out, decoder=G, actual=actual, tv=[phi(A) for A in actual])
