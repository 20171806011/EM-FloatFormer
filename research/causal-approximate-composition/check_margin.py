"""All-context comparison, LP and ordered-memory regressions, in rational arithmetic."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import floor
import json

from profiles import ZERO, ONE, law, pair, coin, phi, two
from seam import compile_reader
from margin import margins, obstruction, sweep, optimum, symmetric_width
from frontier import optimize_path
from integers import symmetric, solve
from suffix import prices

if not __debug__:
    raise RuntimeError("enable assertions")


def rotated(n):
    u = F(1, n)
    Q = [[[(u/2 + (i == j)*F(1, 2)) if not e else u*(1+u)-(i == j)*u
           for i in range(n)]] for e in (0, 1) for j in range(n)]
    old = [[[[0]]*n]]*(2*n)
    x = 2*u
    B = coin(1/(1+x), x/(1+x))
    a, b = u*u, 2*u*u/(1+x)
    modes = [pair([u]*n, q[0]) for q in Q]
    assert all(margins([A], B)["fee"] == a for A in modes)
    cert = margins(modes, B)
    assert cert["fee"] == b and cert["split"] == (b/2, b/2)
    assert cert["reason"] == "cross"
    witness = obstruction(modes, B, a)
    assert witness["gap"] == b and b/a == F(2*n, n+2)
    args = (Q, [0]*n, [[1]], old, old)
    trial = {}
    if n <= 8:
        for key, d in [("ok", b), ("short", b-F(1, 10**18))]:
            r = compile_reader(*args, box=B, margin=d)
            assert r["ok"] == (d == b)
            if r["ok"]:
                assert r["decoder"] == [[u]*n] and r["allowance"] == (b/2, b/2)
                r.pop("actual")
            trial[key] = dict(margin=d, report=r)
    return dict(n=n, separate=a, joint=b, witness=witness, program=trial)


def boundary():
    data = []
    for c in [F(1, 2), F(1, 4), F(1, 9), F(1, 10**10)]:
        P = [c/4, F(1, 2), F(1, 2)-c/4]
        modes = [pair(P, ("1/2", "1/4", "1/4")), pair(P, (c/4, c/4, 1-c/2))]
        B = coin(1/(1+c), c/(1+c))
        split = [margins([A], B) for A in modes]
        joint = margins(modes, B)
        assert split[0]["split"] == (c/4, 0) and split[1]["split"] == (0, c/4)
        assert joint["fee"] == c/(2*(1+c))
        # The prefix determines which mode. The two error accounts
        # use the actual left and right visitation probabilities.
        extra = sum(p*row["split"][0]+q*row["split"][1] for p, q, row in zip(*B, split))
        witness = obstruction(modes, B, 0)
        assert witness["prefix"] == B and witness["choice"] == (0, 1)
        assert witness["gap"] == extra == joint["fee"]
        near = []
        for k in (2, 4, 16, 64):
            d = c/4*(1-F(1, 10**k))
            w = obstruction([modes[1]], B, d)
            assert d < w["gap"] <= c/4
            if c == F(1, 4):
                assert w["gap"] < c/4
            near.append([k, w])
        data.append(dict(c=c, prefix=B, modes=modes, common=joint, split=split,
                         expected=extra, near=near))
    return data


def distribution(i, size):
    raw = [1+((i+19)*(j+5)**2+5*i*j+7*j*j+i*i) % 17 for j in range(size)]
    return law(F(x, sum(raw)) for x in raw)


def comparisons():
    data, counts = [], Counter()
    for k in range(72):
        modes = [pair(distribution(4*k+j, 3), distribution(7*k+5-j, 3)) for j in range(k % 3+1)]
        B = pair(distribution(23*k+4, 4), distribution(3*k+1, 4))
        proof = margins(modes, B)
        counts[proof["reason"]] += 1
        worst = proof["fee"]
        trial = worst*F(9999, 10000)
        probe = obstruction(modes, B, trial)
        assert obstruction(modes, B, worst) is None
        if worst:
            assert trial < probe["gap"] <= worst
        else:
            assert probe is None
        data.append(dict(modes=modes, ref=B, result=proof, probe=probe))
    return dict(rows=data, counts=counts)

def geometric(k):
    n = 2*k
    q = law(F(2**i, 2**n-1) for i in range(n))
    b = symmetric(2, False)
    e = F(1, 3*(2**n-1))
    # Retain the pair number. Use a single, explicitly specified reader.
    row = [ZERO]*n
    for j in range(k):
        weight = q[2*j]+q[2*j+1]
        row[2*j+1] += weight/3 if j+1 < k else weight
        if j+1 < k:
            row[2*j+2] += 2*weight/3
    A = pair(row, q)
    assert two(A, b)-phi(b) == F(1, 1)*e
    fee = margins([A], b)["fee"]
    assert fee == 3*e/2
    if n <= 32:
        cover = sweep(q, range(n), 0, b, e)
        assert cover["names"] == n
        best = optimize_path(q, range(n), 0, k, prices(b))["frontier"]
        assert best[-1] == phi(b)+e
        if k > 1:
            assert best[-2] > phi(b)+e
    return dict(k=k, target=e, fixed=k, universal=n, actual=fee)


def general():
    refs = [symmetric(2, False), coin("3/4", "1/2"), symmetric(3, True),
            pair([0, "1/2", "1/3", "1/6"], ["1/4", "1/3", "1/6", "1/4"])]
    rows = []
    for j, n in enumerate((3, 5, 7, 9, 10, 11)):
        q = distribution(j, n)
        c = sorted((x*x+2)//4 for x in range(n))
        slack = j % 4
        ref = refs[j % len(refs)]
        d = []
        for m in sorted({1, 2, n//2, (n+1)//2, n}):
            proof = optimum(q, c, slack, ref, m)
            d.append(dict(width=m, optimum=proof))
        rows.append(dict(q=q, c=c, slack=slack, ref=ref, results=d))
    return rows


def integers():
    grid, total, larger = [], 0, 0
    for n, b in product(range(1, 13), (2, 3, 4, 7, 12)):
        q = (F(1, n),)*n
        tests = sorted({F(i, n*(b+1)) for i in range(b+3)} |
                       {F(i, n*b) for i in range(b+1)} | {F(1, 8), ONE})
        values = []
        for d in tests:
            f = solve(n, b, False, d)["names"]
            u = symmetric_width(n, b, d)["names"]
            exact = sweep(q, range(n), 0, symmetric(b, False), d)
            assert u == exact["names"] and f <= u <= f+1
            F0, W = (n*(b+1)*d)//1, (n*b*d)//1
            if f < u:
                assert 0 < F0 < b and W == F0-1
                larger += 1
            total += 1
            values.append((d, f, u))
        grid.append(dict(n=n, b=b, values=values))
    sharp = []
    for k in (1, 2, 3, 4, 6, 10, 20, 32, 64, 128):
        n = 4*(2**k-1)
        d = F(1, 3*n)
        f = solve(n, 2, False, d)["names"]
        u = symmetric_width(n, 2, d)["names"]
        assert (f, u) == (2*k, 2*k+1)
        sharp.append(dict(n=n, k=k, target=d, fixed=f, universal=u))
    big = []
    for n, b, d in [(10**16, 2, F(1, 10**6)), (10**40, 7, F(1, 10**12))]:
        r = symmetric_width(n, b, d)
        assert r["names"] == solve(n, b, False, d)["names"]
        big.append(r)
    return dict(small=grid, cases=total, larger=larger, sharp=sharp, big=big)


def fmt(x):
    if isinstance(x, F):
        return str(x)
    raise TypeError(str(type(x)))


if __name__ == "__main__":
    data = dict(optimized=[rotated(n) for n in (4, 5, 6, 7, 8, 16, 32, 64)],
                boundary=boundary(), comparisons=comparisons(), general=general(),
                geometric=[geometric(k) for k in (1, 2, 3, 4, 6, 8, 10, 16, 40, 100)],
                integers=integers())
    print(json.dumps(data, default=fmt, sort_keys=True, indent=2))
