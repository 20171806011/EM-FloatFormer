"""Small exact phase-I LP. No tolerance, external solver, or policy list.

Rows are a.x <= b with x >= 0. Return a feasible x or a Farkas separator
lambda >= 0, lambda.A >= 0, lambda.b < 0. Bland's rule resolves degeneracy.
The final certificate is checked against the input, independently of pivots.
"""
from profiles import ZERO, ONE, exact


def test_certificate(rows, n, cert):
    if cert["ok"]:
        x = cert["x"]
        return (len(x) == n and all(t >= 0 for t in x) and
                all(sum(v*x[j] for j, v in a.items()) <= b for a, b in rows))
    y = cert["y"]
    if len(y) != len(rows) or any(v < 0 for v in y):
        return False
    w = [ZERO]*n
    rhs = ZERO
    for z, (a, b) in zip(y, rows):
        rhs += z*b
        for j, v in a.items():
            w[j] += z*v
    return rhs < 0 and all(t >= 0 for t in w)


def feasible(rows, n):
    if type(n) is not int or n < 0:
        raise ValueError("bad dimension")
    rows = [({j: exact(x) for j, x in a.items() if x}, exact(b)) for a, b in rows]
    if any(type(j) is not int or not 0 <= j < n for a, _ in rows for j in a):
        raise ValueError("unknown variable")
    m = len(rows)
    t = n+m
    # Dictionary basic = rhs + sum(D[j] * nonbasic[j]).
    basis = list(range(n, n+m))
    rhs = [b for _, b in rows] + [ZERO]
    D = [{**{j: -x for j, x in a.items()}, t: ONE} for a, _ in rows] + [{t: -ONE}]
    steps = 0

    def pivot(r, j):
        nonlocal steps
        steps += 1
        lead = D[r].pop(j)
        old, basis[r] = basis[r], j
        rhs[r] = -rhs[r]/lead
        row = {k: -x/lead for k, x in D[r].items()}
        row[old] = ONE/lead
        D[r] = row
        for i in range(m+1):
            if i == r or j not in D[i]:
                continue
            v = D[i].pop(j)
            rhs[i] += v*rhs[r]
            for k, x in row.items():
                w = D[i].get(k, ZERO) + v*x
                if w:
                    D[i][k] = w
                else:
                    D[i].pop(k, None)
        assert min(rhs[:m], default=ZERO) >= 0

    if min(rhs) < 0:
        pivot(min(range(m), key=rhs.__getitem__), t)
        while rhs[-1] < 0:
            cols = [j for j, v in D[-1].items() if v > 0]
            if not cols:
                break
            j = min(cols)
            choices = [(rhs[i]/(-D[i][j]), basis[i], i) for i in range(m)
                       if D[i].get(j, ZERO) < 0]
            if not choices:
                raise ArithmeticError("unexpected unbounded phase I")
            pivot(min(choices)[-1], j)

    if rhs[-1] < 0:
        y = [-D[-1].get(n+i, ZERO) for i in range(m)]
        out = dict(ok=False, y=y, contradiction=sum(z*b for z, (_, b) in zip(y, rows)))
    else:
        x = [ZERO]*n
        for i, j in enumerate(basis):
            if j < n:
                x[j] = rhs[i]
        out = dict(ok=True, x=x)
    if not test_certificate(rows, n, out):
        raise ArithmeticError("invalid primal or dual certificate")
    return dict(out, pivots=steps, constraints=m, variables=n)
