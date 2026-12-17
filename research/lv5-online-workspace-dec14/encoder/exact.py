"""Exact integer and rational cross-checks. No random simulation or external input."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
import json
from math import prod


def vertices(m):
    return list(product(range(2), repeat=m))


def xor_each(x, i):
    y = list(x)
    y[i] ^= 1
    return tuple(y)


def floor_risk(q, m):
    return F(1, 4*q) + (3 + F(q-2, q)**m) / (8*m)


def eta(q, m):
    # This form does not use floating point.
    a = (3*q**m + (q-2)**m) * (q-1)
    b = 3*q**m + 7*(q-2)**m
    c = 4*(q-2)**(m+1)
    return F(a - m*b, m*c)


def scalar(q, g=1):
    # Return raw weighted histories grouped by what the policy actually sees,
    # plus the hidden conditional costs and true nominal bits for auditing.
    paired, ordinary, coarse = Counter(), Counter(), Counter()
    full8 = 0
    for x in range(q):
        for t in range(1, q):
            b = int(x >= t)
            risk8 = tuple(sum(weight for shift, weight in [(-1, 1), (0, 6), (1, 1)]
                              if int(x + shift >= t) != a) for a in range(2))
            assert risk8[b] == int(t in (x, x + 1))
            v = int(risk8[b] == 1)
            ordinary[b, v, risk8] += 1
            lo = x - x % 2
            # Paired: S (sign hidden), D (margin hidden), or H (known hard).
            mark = 'S' if t == lo+1 else ('D' if t in (lo, lo+2) else 'H')
            visible = (mark, None if mark == 'S' else int(lo >= t))
            paired[visible, b, v, risk8] += 1
            left = g*(x//g)
            active = left <= t <= left+g
            coarse[None if active else int(left >= t), b, v, risk8] += 1
            # With a full three-bit terminal alphabet, two bins at each cut.
            estimate = q//4 + (q//2)*(x >= q//2)
            full8 += risk8[int(estimate >= t)]
    req = q*(q-1)
    assert sum(ordinary.values()) == sum(paired.values()) == sum(coarse.values()) == req
    for b in range(2):
        assert sum(n for (a, v, _), n in ordinary.items() if a == b) * 2 == req
        assert sum(n for (a, v, _), n in ordinary.items() if a == b and v) == q-1
    for status, n in [('S', q), ('D', 2*(q-2)), ('H', (q-2)**2)]:
        assert sum(h for ((s, _), _, _, _), h in paired.items() if s == status) == n
    if q % 4 == 0:
        assert full8 == q*q+2
    return paired, ordinary, coarse, F(full8, 8*req)


def paired_table(q, m, mix=None):
    paired, ordinary, _, high = scalar(q)
    v = eta(q, m) if mix is None else F(mix)
    assert 0 <= v <= 1
    cost = [F(0)] * m
    observed = {}
    raw = buckets = 0
    for first, n in paired.items():
        (kind, show), hidden_bit, hidden_soft, hidden_price = first
        for tail in product(ordinary, repeat=m-1):
            visible = ((kind, show), tuple((x[0], x[1]) for x in tail))
            b = (hidden_bit,) + tuple(x[0] for x in tail)
            weak = (hidden_soft,) + tuple(x[1] for x in tail)
            fees = (hidden_price,) + tuple(x[2] for x in tail)
            weight = n * prod(ordinary[z] for z in tail)
            raw += weight
            buckets += 1
            others = [i for i in range(1, m) if weak[i]]
            if kind == 'S':
                lottery = {0: F(1)}
            elif others:
                lottery = {i: F(1, len(others)) for i in others}
            elif kind == 'D':
                lottery = {0: F(1)}
            else:
                lottery = {0: v, **{i: (1-v)/(m-1) for i in range(1, m)}}
            dist = defaultdict(F)
            for i, pr in lottery.items():
                out = [show] + list(b[1:])
                out[i] = sum(t for j, t in enumerate(out) if j != i) % 2
                assert sum(out) % 2 == 0
                dist[tuple(out)] += pr
                for j in range(m):
                    cost[j] += pr*weight*fees[j][out[j]]
                spend = sum(fees[j][out[j]] - fees[j][b[j]] for j in range(m))
                assert spend == (sum(b) % 2)*(6 if any(weak) else 8)
            assert sum(dist.values()) == 1
            assert observed.setdefault(visible, dict(dist)) == dist  # no hidden-variable access
    assert raw == (q*(q-1))**m
    rates = [e/(8*raw) for e in cost]
    assert sum(rates)/m == floor_risk(q, m)
    if mix is None:
        assert all(x == floor_risk(q, m) for x in rates)
    return dict(q=q, m=m, raw_worlds=raw, grouped_worlds=buckets,
                observable_cases=len(observed), first_axis_mix=v,
                per_coordinate_risk=rates, full_three_bit_risk=high if m == 3 else None)


def coarse_table(q, m, g):
    _, _, coarse, _ = scalar(q, g)
    assert 1 < g <= q
    cost = [F(0)]*m
    raw = multi = 0
    code = [x for x in vertices(m) if sum(x) % 2 == 0]
    for hist in product(coarse, repeat=m):
        v, b, weak, row = zip(*hist)
        prob = prod(coarse[z] for z in hist)
        raw += prob
        if any(x is None for x in v):
            valid = [x for x in code if all(t is None or x[i] == t
                                           for i, t in enumerate(v))]
        elif sum(v) % 2:
            valid = [xor_each(v, i) for i in range(m)]
        else:
            valid = [v]
        split = v.count(None)
        if split >= 2:
            multi += prob
        for x in valid:
            for i in range(m):
                cost[i] += F(prob*row[i][x[i]], len(valid))
            if split < 2:
                extra = sum(row[i][x[i]] - row[i][b[i]] for i in range(m))
                assert extra == (sum(b) % 2)*(6 if any(weak) else 8)
    rates = [z/(8*raw) for z in cost]
    assert len(set(rates)) == 1
    upper = F(m*(m-1), 2) * F(g+1, q-1)**2
    delta = rates[0] - floor_risk(q, m)
    assert 0 <= delta <= F(multi, raw) <= upper
    return dict(q=q, m=m, g=g, peak_states_at_most=max(3, (q+g-1)//g)**m,
                risk=rates[0], extra=delta, multi_active=F(multi, raw), union_bound=upper)


def half_books(m):
    universe = vertices(m)
    for words in combinations(universe, len(universe)//2):
        kept = set(words)
        edges = []
        for i in range(m):
            here = any(xor_each(x, i) in kept for x in words)
            if here:
                edges.append(i)
                assert any(x not in kept and xor_each(x, i) not in kept for x in universe)
            else:
                assert all((x in kept) != (xor_each(x, i) in kept) for x in universe)
        yield kept, tuple(edges)


def structure(m):
    hist = Counter()
    for C, rigid in half_books(m):
        hist[len(rigid)] += 1
        flex = [i for i in range(m) if i not in rigid]
        if flex:
            table = {}
            for x in vertices(m):
                key = tuple(x[i] for i in rigid)
                value = (sum(x[j] for j in flex) + (x in C)) % 2
                assert table.setdefault(key, value) == value
    assert hist[0] == 2
    return dict(m=m, total=sum(hist.values()), edge_directions=dict(sorted(hist.items())))


def best_held(q):
    # Compute the unrestricted Bayes optimum of every small book directly.
    v = vertices(3)
    laws = []
    for b in v:
        for f in v:
            p = prod(F(2 if mark else q-2, q) for mark in f)/8
            row = [sum((4-f[i]) for i in range(3) if b[i] != y[i]) for y in v]
            laws.append((p, row))
    assert sum(p for p, _ in laws) == 1
    results = []
    for k in range(1, 5):
        vals = []
        for book in combinations(range(8), k):
            risk = F(1, 4*q) + sum(p*min(row[i] for i in book)
                                    for p, row in laws)/12
            vals.append(risk)
        rate = min(vals)
        results.append(dict(size=k, tables=len(vals), min_mean=rate,
                            optimal_tables=vals.count(rate),
                            second=min((x for x in vals if x > rate), default=None)))
        if k == 4:
            assert rate == floor_risk(q, 3) and vals.count(rate) == 2
        else:
            assert rate - floor_risk(q, 3) >= F(1, 32)
    return results


def merge_audit(q=6, d=1):
    # Smaller alphabet exercises the combinatorial lemmas, not the dyadic bound.
    v = vertices(3)
    xs = list(product(range(d, q-d), repeat=3))
    ts = list(product(range(1, q), repeat=3))
    table = {}
    for b in v:
        for f in v:
            # Any represented nominal sign must be reproduced exactly.
            m0 = 1 << v.index(b)
            m1 = sum(1 << v.index(xor_each(b, i)) for i in range(3)
                     if f[i] == max(f))
            table[b, f] = m0, m1
    raw = {}
    for x in xs:
        rows = []
        for t in ts:
            b = tuple(int(z >= j) for z, j in zip(x, t))
            f = tuple(int(z == j or z+1 == j) for z, j in zip(x, t))
            rows.append(table[b, f])
        raw[x] = rows
    checks = pairs = 0
    for C, rigid in half_books(3):
        cmask = sum(1 << v.index(x) for x in C)
        good = {x: [(m0 if m0 & cmask else m1 & cmask) for m0, m1 in raw[x]] for x in xs}
        for x, z in combinations(xs, 2):
            pairs += 1
            dist = [abs(a-b) for a, b in zip(x, z)]
            hits = sum(int(not (m0 & m1)) for m0, m1 in zip(good[x], good[z]))
            for i in rigid:
                assert hits >= d*d*dist[i]
                checks += 1
            if not rigid:
                assert hits >= d*(max(dist)-1)
                assert hits >= d*max(a*b for a,b in combinations(dist,2))
                assert (sum(x)-sum(z))%2 or hits >= d
                checks += 3
            if len(rigid) == 1:
                i, j = [h for h in range(3) if h not in rigid]
                orient = tuple(int(u > w) for u, w in zip(x, z))
                if orient in C:
                    assert hits >= d*dist[i]*dist[j]
                    checks += 1
    return dict(q=q, interior=len(xs), threshold_tuples=len(ts),
                pair_book_tests=pairs, individual_bounds=checks)


def main():
    if not __debug__:
        raise RuntimeError('run without optimization')
    out = dict(half_cubes=[structure(m) for m in [3, 4]],
               merge_audit=merge_audit(), four_or_fewer_labels_q32=best_held(32),
               fair=[paired_table(q, m) for q, m in [(32, 3), (64, 3), (256, 3),
                                                      (32, 4), (64, 5), (64, 6)]],
               unbalanced=[paired_table(32, 3, u) for u in [0, 1]],
               coarse=[coarse_table(q, m, g) for q,m,g in [(32, 3, 2), (32, 3, 5),
                                                            (64, 3, 3), (64, 4, 7)]])
    for v in out['unbalanced']:
        assert max(v['per_coordinate_risk']) > floor_risk(32, 3)
    count = 0
    for m in range(3, 41):
        for b in range((8*m-1).bit_length(), 21):
            q = 2**b
            assert 8*m <= q and 0 < eta(q, m) < 1
            assert (q-2)**m * 4 >= 3*q**m
            d = q//(8*m)
            assert (q-2*d)**m * 4 >= 3*q**m
            assert (q//2)*q**(m-1) == 2**(m*b-1)
            count += 1
    out['further_integer_checks'] = count
    print(json.dumps(out, indent=2, sort_keys=True, default=str))


if __name__ == '__main__':
    main()
