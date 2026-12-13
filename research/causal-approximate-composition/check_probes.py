"""Three-probe certificate, a source-blind failure and resolution checks."""
from fractions import Fraction as F
from itertools import product
import json

from frontier import least
from margin import sweep, margins
from seam import compile_reader
from market import challenges, evaluate, verify_code
from profiles import ZERO, ONE, coin, pair, two
from probes import BASE, HALF, menu, mirror, prices, trial, miss

if not __debug__:
    raise RuntimeError("enable assertions")

B = mirror(HALF)
FARES = (1, 2, 3)


def diagnostics():
    samples = [coin(1, HALF), mirror(F(1, 4)), trial(0)]
    more = [coin(0, HALF), coin(1, ONE), coin(HALF, HALF), coin("1/3", "3/4"),
            coin("1/17", "16/17"), coin(ONE, "1/40"), trial(F(1, 11)), B,
            pair([0, 1, 0], [0, "1/5", "4/5"]),
            pair(["1/2", "1/10", "2/5", 0], ["1/20", "3/4", "1/20", "3/20"])]
    cases = []
    for c in (F(1, 8), F(1, 3), HALF, F(3, 5), F(2, 3), F(3, 4), F(7, 8)):
        hi = min(1-c, c/(1+c))
        for rho in sorted(set([hi, min(hi, F(1, 7)), F(1, 10), F(1, 12)])):
            b = c/(2+c)
            z = (1-c)*b
            diagnostic = [coin(1, 1-(1-c)/(2+c)), coin(1-b, b), coin(1-2*b, b)]
            part = [prices(A, c, rho) for A in samples+more+diagnostic]
            assert [v["deficits"] for v in part[-3:]] == [(z, ZERO), (b, b), (ZERO, z)]
            assert [v["restricted"] for v in part[-3:]] == [z, 2*b/(1+c), (1-rho)*z]
            if rho == c/(1+c):
                assert all(v["values"][1] == v["values"][2] for v in part)
            if c == HALF:
                T = [w["restricted"] for w in part[:3]]
                assert T == [F(1, 4), F(4, 15), (1-rho)/8]
                for (i, j), cap in zip([(0, 1), (0, 2), (1, 2)], [F(9, 20), F(1, 4), F(7, 20)]):
                    both = pair(*[tuple(x/2 for x in u+v) for u, v in zip(samples[i], samples[j])])
                    assert 2*margins([both], B)["fee"] == cap
                    if rho < F(1, 3):
                        assert T[i]+T[j] > cap
            cases.extend(part)
    return cases


def trials():
    rows = []
    for t in (ZERO, F(1, 10**50), F(1, 1000), F(1, 32), F(1, 16), F(1, 9), BASE-F(1, 10**8)):
        p, q = trial(t)
        D, cutoff = BASE+t, t/(BASE+t)
        code = dict(output=p, writer=(0, 1, 1), decoder=((HALF, HALF, ZERO), (ZERO, ZERO, ONE)),
                    hit=(0, 2), names=2)
        assert verify_code(q, FARES, 0, code) == 4
        exact = sweep(q, FARES, 0, B, BASE)["names"]
        assert exact == 2+(t > 0)
        assert sweep(q, FARES, 0, B, D)["names"] == 2
        tests = []
        for rho in sorted({F(1, 3), F(1, 5), F(1, 10**55), F(1, 40),
                           *[x for x in (cutoff/2, cutoff, 2*cutoff) if 0 < x <= F(1, 3)]}):
            data = prices((p, q), HALF, rho)
            H = data["probes"]
            assert data["restricted"] == D*(1-rho)
            assert (data["restricted"] > BASE) == (rho < cutoff)
            assert data["unrestricted"] == D
            values = []
            for hit in ((2,), (0, 2), (1, 2)):
                table = least(q, FARES, 0, hit)
                v = table["output"]
                verify_code(q, FARES, 0, table)
                bill = [evaluate(v, q, C)["regret"]-two(B, C) for C in H]
                assert max(bill) == prices((v, q), HALF, rho)["restricted"]
                values.append(max(bill))
            assert min(values) == data["restricted"]
            actual = [evaluate(p, q, C)["regret"]-two(B, C) for C in H]
            assert max(actual) <= data["restricted"]
            tests.append(dict(floor=rho, probes=H, scores=actual, optima=values,
                              minimum=data["restricted"], rejects=(rho < cutoff)))
        top = (HALF, ZERO, HALF)
        bottom = (ZERO, 1-q[2], q[2])
        two_pure = [margins([(u, q)], B)["fee"] for u in (top, bottom)]
        assert two_pure == [F(5, 24)+t, F(1, 4)] and min(two_pure) > D
        rows.append(dict(t=t, code=code, q=q, critical=cutoff, width=exact, tests=tests,
                         two_pure=two_pure))
    return rows


def install():
    _, q = trial(F(1, 32))
    bill = [[[[1], [2], [3]]]]
    def solve(d):
        return compile_reader([[q]], [0, 1, 1], [[1, 0], [0, 1]], bill, bill, box=B, margin=d)
    poor, fit = solve(BASE), solve(F(5, 32))
    assert not poor["ok"] and poor["dual"]
    assert fit["ok"] and margins(fit["actual"], B)["fee"] == F(5, 32)
    assert fit["allowance"] == (ZERO, F(5, 32))
    return dict(q=q, fit=fit, poor=poor)


def blind():
    base_tests = challenges(trial(0)[1], B, BASE)
    H = sorted(set(base_tests+[menu(HALF, F(1, 10**k))[-1] for k in (1, 3, 10, 25, 50, 100)]
                   +[coin(0, HALF), coin("1/3", "3/4"), trial(0)]))
    record = miss(H, 1)
    q = record["A"][1]
    assert sweep(q, FARES, 0, B, BASE)["names"] == 3
    trained = challenges(q, B, BASE)
    assert max(two(record["A"], C)-two(B, C) for C in trained) > BASE
    return dict(**record, source_tests=trained)


def two_levels():
    rows = []
    c = (F(1, 5), F(17, 6))
    h = c[1]-c[0]
    for x, s in product([F(a, 13) for a in range(1, 13)]+[HALF, F(1, 10**30)],
                        (ZERO, h-F(1, 10**30), h, 2*h)):
        q = (x, 1-x)
        table = least(q, c, s, (1,))
        p = table["output"]
        verify_code(q, c, s, table)
        values = [evaluate(p, q, C)["regret"]-two(B, C) for C in (coin(1, HALF), B)]
        d = margins([(p, q)], B)["fee"]
        assert d == max(values)
        assert sweep(q, c, s, B, d)["names"] == 1
        if d:
            assert sweep(q, c, s, B, d/2)["names"] == 2
        rows.append(dict(q=q, fees=c, slack=s, output=p, values=values, d=d))
    return rows


def fmt(x):
    if isinstance(x, F):
        return str(x)
    raise TypeError(str(type(x)))


if __name__ == "__main__":
    print(json.dumps(dict(cases=diagnostics(), trials=trials(), blind=blind(), two=two_levels(), install=install()),
                     default=fmt, sort_keys=True, separators=(",", ":")))
