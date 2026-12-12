"""Exact checks for the common writer, disclosure timing and polynomial DP."""
import json
from fractions import Fraction as F
from random import Random

from profiles import ZERO, law, pair, coin, two
from ordered import encode, optimize, suffix_prices
from frontier import optimize_path
from menus import late, spike_rows

if not __debug__:
    raise RuntimeError("enable assertions")


def concise(p):
    return {k: v for k, v in p.items() if k != "decoder"}


def visibility():
    out = []
    for cost, eps in [([0, 1], F(1, 10)), ([0, 0, 2, 2, 4, 4, 8], F(1, 4)),
                      ([i//4 for i in range(32)]+[99], F(49, 100)),
                      (list(range(15)), F(1, 10**12))]:
        tasks = spike_rows(cost, eps)
        n = len(cost)
        stages = late(tasks)
        for t, (q, c, b, _) in enumerate(tasks):
            single = encode(q, c, b, tv=eps)
            assert single["names"] == 2
            assert stages["witnesses"][t]["output"] == q
            # For every hidden task a different name is forced by mass > 1/2.
            assert q[t]-eps > F(1, 2)
            # The sentinel incurs a strictly higher bill. Any name reachable
            # from that old record must have decoder mass 1 on itself.
            assert c[-1] > c[t]
        assert stages["names"] == len(set(cost))
        out.append(dict(cost=cost, tolerance=eps, single=2, late=stages["names"], hidden=n,
                        hit=stages["hit"], packing=stages["packing"],
                        sample_old=tasks[0][0], sample_new=stages["witnesses"][0]["output"]))
    return out


def random_late():
    rng = Random(17072)
    answers = []
    for n in range(2, 10):
        for _ in range(4):
            table = []
            for t in range(4):
                p = [rng.randint(1, 16) for _ in range(n)]
                q = law(F(x, sum(p)) for x in p)
                c = sorted(rng.randrange(9) for _ in range(n))
                b = F(rng.randrange(4), 2)
                goal = [dict(tv=F(1, 3)), dict(tv=F(1, 9)),
                        dict(box=coin(F(1, 3), F(2, 3))),
                        dict(caps={F(2, 3): F(1, 2), F(3, 2): F(1, 12)})][t]
                table.append((q, c, b, goal))
            r = late(table)
            individual = [encode(q, c, b, **target)["names"] for q, c, b, target in table]
            assert max(individual) <= r["names"] <= min(n, 1+sum(x-1 for x in individual))
            old = table[0][:3]
            only_goals = late([(*old, row[3]) for row in table])
            witness = only_goals["witnesses"]
            assert all(p == witness[0] for p in witness)
            answers.append(dict(n=n, inputs=table, individual=individual,
                                common=r["names"], hit=r["hit"], packing=r["packing"],
                                same_row_goals=only_goals["names"]))
    return answers


def random_paths():
    rng = Random(772019)
    output = []
    for n in range(2, 10):
        for j in range(9):
            d = [rng.randrange(1, 28) for _ in range(n)]
            q = law(F(x, sum(d)) for x in d)
            c = sorted(rng.randrange(2*n) for _ in range(n))
            b = F(rng.randrange(6), 2)
            k = 1+j%4
            if j < 2:
                weights = {F(1, 2): F(2, 3), F(2): F(1, 3)}
            else:
                weights = {F(2*i+1, 3*k): F((i+1)**2, 11) for i in range(5*k)}
            caps = {1: F(j, 10)} if j%3 else {}
            if j >= 6:
                caps.update({F(7, 4): F(1, 5), F(2, 3): F(7, 15)})
            sol = optimize_path(q, c, b, n, weights, caps=caps)
            assert sol["frontier"][-1] == sum(w*max(ZERO, 1-z) for z, w in weights.items())
            if j < 2:
                for m, value in enumerate(sol["frontier"], 1):
                    alt = optimize(q, c, b, m, weights, caps=caps)
                    assert (None if alt is None else alt["value"]) == value
            # Rerun with a width selected by the seed instead of always
            # projecting to the all-record zero-loss solution.
            m = rng.randrange(1, n+1)
            ref = optimize_path(q, c, b, m, weights, caps=caps)
            assert (None if ref is None else ref["value"]) == sol["frontier"][m-1]
            row = dict(q=q, cost=c, b=b, weights=weights, caps=caps,
                       frontier=sol["frontier"], selected=m,
                       witness=None if ref is None else concise(ref["witness"]))
            output.append(row)
    return output


def large_path(n, k, m):
    q, c = law([F(1, n)]*n), list(range(n))
    suffix = pair([F(1, k)]*k, [F(2*i+1, k*k) for i in range(k)])
    weights = suffix_prices(suffix)
    assert len(weights) == k
    r = optimize_path(q, c, 0, m, weights, caps={1: F(1, 3)})
    r["witness"] = concise(r["witness"])
    assert two((r["witness"]["output"], q), suffix) == r["value"]
    return dict(n=n, prices=k, width=m, **r)


def standard():
    out = []
    box = coin(F(1, 3), F(2, 3))
    for k in [2, 3, 4]:
        n = 3*(2**k-1)
        r = optimize_path([F(1, n)]*n, list(range(n)), 0, 2*k,
                          suffix_prices(box), caps={1: F(1, 3)})
        assert r["frontier"][2] == F(5, 9)-F(4, 3*n)
        assert r["frontier"][-2] > F(1, 3) == r["frontier"][-1]
        r["witness"] = concise(r["witness"])
        out.append(dict(n=n, **r))
    return out


def normalize_json(x):
    if isinstance(x, F):
        return str(x)
    if isinstance(x, (tuple, list)):
        return [normalize_json(t) for t in x]
    if isinstance(x, dict):
        return {str(k): normalize_json(v) for k, v in x.items()}
    return x


def main():
    data = dict(three_prices=visibility(), late=random_late(), paths=random_paths(),
                standard=standard(), large=large_path(45, 128, 7))
    print(json.dumps(normalize_json(data), sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
