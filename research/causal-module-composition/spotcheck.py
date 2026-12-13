"""Check the published certificates without importing the solver or the test suite.

The hard budgets, laws, and weights below are reconstructed from the written problems.
This small second checker loads only the certificate data from records/exact.json.
"""
from fractions import Fraction as Q
from itertools import accumulate, combinations, product
import json
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O. Assertions are required.")


def tiers(cert):
    n = 100003
    prefix = list(accumulate((1 + (43*i*i + 71*i + 23) % 251 for i in range(n)), initial=0))
    assert cert["levels"] == n and cert["mass"] == prefix[-1] == 12099757
    e = Q(cert["error"]) * prefix[-1]
    assert e == 198288
    a, b = cert["obstruction"], cert["endpoints"]
    assert 0 <= a[0] and a[-1] < n and b[-1] == n-1 and len(a) == 62 and len(b) == 61
    # A smaller tolerance needs different signs at every one of these window starts.
    assert all(x < y and prefix[y]-prefix[x] >= e for x, y in zip(a, a[1:]))
    # Partition at the supplied endpoints and charge all but the endpoint mass.
    assert all(x < y and prefix[y]-prefix[x+1] <= e for x, y in zip([-1]+b, b))
    print("Ordered levels: 61 codes achieve 198288/12099757, 62 needed one unit lower.")


def fork(cert):
    bill = [(0,0),(1,0),(2,0),(3,0),(0,1),(0,2),(0,3)]
    mass = [2,3,1,1,3,1,1]
    p = [Q(x, 12) for x in mass]
    assert list(map(tuple, cert["cost"])) == bill and list(map(Q, cert["start"])) == p
    o = cert["optimum_four"]
    u = [list(map(Q, row)) for row in o["writer"]]
    v = [list(map(Q, row)) for row in o["decoder"]]
    assert len(u) == 7 and len(v) == 4
    assert all(len(t) == 4 for t in u) and all(len(t) == 7 for t in v)
    assert all(sum(t) == 1 and min(t) >= 0 for t in u+v)
    rows = range(7)

    def dominates(z, x):
        return all(a <= b for a, b in zip(bill[x], bill[z]))

    d = [Q(0)]*7
    for x, y, z in product(rows, range(4), rows):
        w = p[x]*u[x][y]*v[y][z]
        if w:
            assert dominates(z, x)
            d[z] += w
    assert d == list(map(Q, o["delivered"]))
    assert sum(abs(x-y) for x, y in zip(p, d))/2 == Q(1,6)

    # Bit x denotes row x. Every usable coordinatewise join on this fork is observed.
    # A join with both coordinates positive has no eligible output.
    edges = [sum(1 << z for z in rows if dominates(z, x)) for x in rows]
    sub = range(128)
    weight = [sum(mass[x] for x in rows if mask >> x & 1) for mask in sub]
    feasible, lower = 0, 13
    for choice in combinations(rows, 4):
        outs = [0]*7
        for x, t in product(rows, choice):
            if dominates(t, x):
                outs[x] |= edges[t]
        if not all(outs):
            continue
        feasible += 1
        gap = 0
        for s in sub:
            reach = 0
            for x in rows:
                if s >> x & 1:
                    reach |= outs[x]
            gap = max(gap, weight[s]-weight[reach])
        lower = min(lower, gap)
    assert feasible == 10 and lower == 2

    # Independently optimize deterministic writers with all code names retained.
    # Each public failure menu is checked from eligible fee differences.
    upward = [b for b in sub if all(not (b >> x & 1) or b & edges[x] == edges[x] for x in rows)]
    best, valid = 13, 0
    for a in product(range(4), repeat=7):
        options, dist = [127]*4, [0]*4
        for x, k in enumerate(a):
            options[k] &= edges[x]
            dist[k] += mass[x]
        if min(options) == 0:
            continue
        valid += 1
        gap = max(sum(w for s, w in zip(options, dist) if s & b == s)-weight[b] for b in upward)
        best = min(gap, best)
    assert best == 3 and valid == 1680 and len(upward) == 17
    print("Two bills: stochastic optimum 1/6, deterministic optimum 1/4.")
    print("All 16384 named writers checked against 17 menus, 1680 feasible.")


def hidden(cert):
    # The same rule is required on both hidden entrances. Left code may choose
    # prices 1, 2, 3 and right code only 3. A single weighted task gives the lower bound.
    p = [[Q(x,20) for x in (4,1,5,10)], [Q(x,20) for x in (4,10,5,1)]]
    prior = [Q(14,19), Q(5,19)]
    penalized = [{1,3}, {2,3}]
    def expected(groups):
        return sum(min(sum(prior[i]*sum(p[i][r] for r in group)
                           for i in range(2) if s in penalized[i])
                       for s in range(max(group), 4)) for group in groups)

    full = expected([[0],[1],[2],[3]])
    small = expected([[0,1],[2,3]])
    assert full == Q(46,95) and small == Q(31,38) and small-full == Q(63,190)
    assert Q(cert["scalar_witness"]["excess"]) == small-full
    left = [Q(0),Q(10,19),Q(9,19),Q(0)]
    for row in p:
        got = [(row[0]+row[1])*x for x in left]
        got[-1] += row[2]+row[3]
        assert sum(abs(x-y) for x, y in zip(got, row))/2 == small-full
    print("Hidden entrances: weighted task and common decoder both give 63/190.")


def binary(cert):
    """Enumerate small sensor programs using a joint table for (T, noise).
    In both examples each old row has full support and the same bill at either
    value of R, so a sensor choice cannot exceed the cap or fail its guard.
    """
    def check(name, k, writer, decoder, scenes, prices, value):
        example = cert["skewed"] if name == "skewed" else cert["random"]["mixed_example"]
        assert k == [[[Q(a) for a in row] for row in law] for law in example["old"]]
        assert writer == [list(map(Q, row)) for row in example["F"]]
        assert all(min(pair) > 0 for law in k for pair in law)
        assert all(a == b for bills in example["bills"] for a,b in bills)
        assert all(sum(map(sum, law)) == 1 for law in k)
        assert all(sum(row) == 1 and min(row) >= 0 for row in writer)
        assert sum(w for w, _, _ in scenes) == 1
        assert decoder == [Q(row[1]) for row in example["sweep"]["decoder"]]
        assert min(decoder) >= 0 and max(decoder) <= 1 and len(decoder) == len(writer[0])
        assert all([1-x, x] == list(map(Q, row))
                   for x, row in zip(decoder, example["sweep"]["decoder"]))
        # Push mass through both channels and evaluate every subset of the exit space.
        for law in k:
            old = [a for row in law for a in row]
            new = [sum(row[r]*writer[r][m]*(p if s else 1-p)
                       for m,p in enumerate(decoder) for r in (0,1))
                   for row in law for s in (0,1)]
            assert sum(new) == 1
            assert max(sum((b-a)*flag for a,b,flag in zip(old,new,mask))
                       for mask in product((0,1), repeat=len(old))) == value
        # Each local program chooses a sensor, a reply to reading 0 and a reply to 1.
        actions = tuple(product((0,1),repeat=3))
        def actual(enc, rules, program):
            loss = Q(0)
            for w, i, bad_sensor in rules:
                for x, row in enumerate(k[i]):
                    for r, m in product((0,1), range(len(enc[0]))):
                        mass = w*row[r]*enc[r][m]
                        if not mass:
                            continue
                        probe, a, b = program[m]
                        flips = 3 if probe == bad_sensor[x] else 1
                        # There are sixteen equally weighted (target, noise-index) pairs.
                        errors = sum((a,b)[target ^ int(z < flips)] != target
                                     for target,z in product((0,1),range(8)))
                        loss += mass*Q(errors,16)
            return loss
        measured, symmetric = [], []
        for enc in ([[1,0],[0,1]], writer):
            scores, baseline = [], []
            for program in product(actions,repeat=len(enc[0])):
                scores.append(actual(enc, scenes, program))
                if name == "skewed":
                    baseline.append(actual(enc, [(Q(1),0,(1,0))], program))
            measured.append(min(scores))
            if baseline:
                symmetric.append(min(baseline))
        if symmetric:
            assert symmetric == [Q(3,16), Q(7,32)] == list(map(Q, example["symmetric_risks"]))
        assert measured == prices and (prices[1]-prices[0])*4 == value
        winner = example["probe"]["witness"]
        assert measured == [Q(winner[key][0]) for key in ("full", "compressed")]
        assert scenes[1][0] == Q(winner["second_weight"])
        assert value == Q(example["probe"]["value"]) == Q(example["sweep"]["value"])
        print(f"Binary {name}: risks {prices[0]} and {prices[1]}, normalized excess and TV {value}.")

    check("skewed", [[[Q(3,8),Q(1,8)], [Q(1,8),Q(3,8)]]],
          [[1,0],[Q(1,2),Q(1,2)]], [Q(1,7),1],
          [(Q(1,7),0,(0,0)), (Q(6,7),0,(1,0))],
          [Q(11,56), Q(13,56)], Q(1,7))
    check("two-entry",
          [[[Q(a,25),Q(b,25)] for a,b in [(2,3),(8,9),(1,2)]],
           [[Q(a,38),Q(b,38)] for a,b in [(8,7),(5,2),(9,7)]]],
          [[Q(1,3),Q(2,3),0],[0,Q(5,9),Q(4,9)]], [0,Q(1165,2617),1],
          [(Q(1325,2617),0,(0,0,0)), (Q(1292,2617),1,(1,1,1))],
          [Q(4871,20936), Q(5091,20936)], Q(110,2617))


if __name__ == "__main__":
    data = json.loads((Path(__file__).resolve().parent/"records"/"exact.json").read_bytes())
    tiers(data["tiers"]["scale"])
    fork(data["routing"]["fork"])
    hidden(data["tiers"]["two_starts"])
    binary(data["binary_price"])
