"""Exact independent arithmetic checks. Standard Python 3 only."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import gcd, prod
import json


def equalizer(cells, weights):
    """Prior weights clear log/entropy comparison without floating point."""
    q = [F(1)] * len(weights)
    for row in cells:
        mass = Counter()
        for c, w in zip(row, weights, strict=True):
            mass[c] += w
        probs = [F(w, mass[c]) for c, w in zip(row, weights, strict=True)]
        for c in mass:
            assert sum(p for p, a in zip(probs, row) if c == a) == 1
        q = [a*b for a, b in zip(q, probs)]
    return q


def volume(cells):
    return prod(prod(n**n for n in Counter(row).values()) for row in cells)


def address_bits():
    ids = range(3)
    first = (0,)*3
    rows = list(product(range(2), repeat=3))
    rotating = [first]+[tuple(int(i == t) for i in ids) for t in (2, 1, 0)]
    cap = F(1, 12)
    assert equalizer(rotating, [1]*3) == [cap]*3
    # Exhaust every labelled deterministic route diagram, not just canonical partitions.
    full = 0
    equality = 0
    volume_ties = 0
    for rest in product(rows, repeat=3):
        cells = [first, *rest]
        v = volume(cells)
        assert cap**3 * v >= 1
        full += 1
        volume_ties += (v == 12**3)
        if equalizer(cells, [1]*3) == [cap]*3:
            equality += 1
    latch_bills = Counter()
    for row in rows:
        cells = [first, row, row, row]
        row_sizes = Counter(row)
        weights = [row_sizes[row[i]]**3 for i in ids]
        d = sum(weights)
        assert equalizer(cells, weights) == [F(1, d)]*3
        latch_bills[d] += 1
    assert min(latch_bills) == 17 and full == 512 and equality == 48
    # Explicit stochastic controller evaluation on correct branches; off-hit
    # probability is an absorbing rejection, not an invitation to try again.
    def run(cells, w):
        def hit(i, t, m):
            if t == 4:
                return F(1)
            allowed = [j for j in ids if cells[t][j] == m]
            z = sum(w[j] for j in allowed)
            r = F(0)
            for j in allowed:
                if j == i:
                    nxt = cells[t+1][j] if t < 3 else m
                    r += F(w[j], z) * hit(i, t+1, nxt)
            return r
        return [hit(i, 0, 0) for i in ids]
    assert run(rotating, [1, 1, 1]) == [cap]*3
    assert run([first]+[(1, 0, 0)]*3, [1, 8, 8]) == [F(1, 17)]*3
    err = lambda q: (1-q)/2
    return {"unrestricted_diagrams": full, "volume_ties": volume_ties,
            "uniform_equalizers_at_cap": equality, "latch_bill_counts": dict(latch_bills),
            "rewrite_hit": str(cap), "latch_hit": "1/17",
            "rewrite_error": str(err(cap)), "latch_error": str(err(F(1, 17))),
            "error_saved": str(err(F(1, 17))-err(cap))}


def rotate(k, m):
    a, r = divmod(k, m)
    b = (a+1)*r
    period = k//gcd(b, k)
    cells = [(0,)*k]
    for t in range(period):
        # Consecutive blocks of b cyclically scheduled large-cell memberships.
        row = [-1]*k
        for pos in range(k):
            loc = (t*b+pos) % k
            row[loc] = pos//(a+1) if pos < b else r+(pos-b)//a
        assert len(set(row)) == m
        cells.append(tuple(row))
    d = k * a**(period*(k-b)//k) * (a+1)**(period*b//k)
    assert equalizer(cells, [1]*k) == [F(1, d)]*k
    assert volume(cells) == d**k
    return period, d


def min_bill(eligibility, m):
    state = {(0,)*m: 0}
    for options in eligibility:
        new = {}
        for load, fee in state.items():
            for j in options:
                u = list(load)
                cost = fee + 2*u[j]+1
                u[j] += 1
                key = tuple(u)
                new[key] = min(cost, new.get(key, cost))
        state = new
    return min(state.values())


def two_round():
    # Independent exhaustive comparison of odd-cost load increments and
    # every admitted row diagram on 1..4 addresses and 1..3 labels.
    examples = diagrams = 0
    for k in range(1, 5):
        for m in range(1, 4):
            nonempty = [tuple(j for j in range(m) if (q >> j) & 1) for q in range(1, 1 << m)]
            for options in product(nonempty, repeat=k):
                best = None
                for row in product(*options):
                    w = Counter(row)
                    z = [w[i] for i in row]
                    d = sum(z)
                    assert sum(t*t for t in w.values()) == d
                    assert equalizer([(0,)*k, row], z) == [F(1, d)]*k
                    best = d if best is None else min(d, best)
                    diagrams += 1
                assert min_bill(options, m) == best
                examples += 1
    # Eight addresses: no side label; a physical 4+4 label; a 1+7 label.
    def sensor_cost(blocks, m):
        return sum(min_bill([range(m)]*k, m) for k in blocks)
    costs = [sensor_cost(s, 2) for s in ([8], [4, 4], [1, 7])]
    assert costs == [32, 16, 26]
    return {"restricted_menus": examples, "diagrams": diagrams,
            "eight_addresses_two_cells_bills": dict(zip(["blank","4+4","1+7"], costs))}


def main():
    n = 0
    for k in range(1, 33):
        for m in range(1, k+1):
            rotate(k, m)
            n += 1
    print(json.dumps({"three_address": address_bits(), "two_round": two_round(),
                      "exact_rotations_k_through_32": n,
                      "sample_period_and_bill": {f"{k}/{m}": rotate(k, m)
                        for k, m in [(3, 2), (5, 2), (6, 4), (8, 3), (10, 6)]}},
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
