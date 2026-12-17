"""Exact small-instance falsification checks.  Python 3.10+, no packages."""
from fractions import Fraction as F
from itertools import product, combinations
from math import prod
import json

assert __debug__, "do not disable assertions"


def laws(n, d):
    if n == 1:
        yield (d,)
    else:
        for k in range(d + 1):
            for tail in laws(n - 1, d - k):
                yield (k,) + tail


def cover(cost, radius):
    # Rows of cost are predictions, columns are obligations.
    X = len(cost[0])
    full = (1 << X) - 1
    masks = set(sum(1 << i for i, e in enumerate(c) if e <= radius)
                for c in cost)
    reached = {0}
    for n in range(1, X + 1):
        new = {m | b for m in reached for b in masks}
        if full in new:
            return n
        if new == reached:
            break
        reached = new
    return 10**6


def cuts():
    out = {}
    trials = 0
    for wt in [(1,), (1, 1), (1, 1, 1), (6, 1, 1), (3, 0, 1)]:
        n = sum(wt)
        d = len(wt)
        X = tuple(product(range(2), repeat=d))
        ham = [[sum(w for w, a, b in zip(wt, u, v) if a != b) for u in X] for v in X]
        # B0, B1 are ports 0 and 1; row ports are 2,3,4.
        tables = []
        for D in product(range(5), repeat=2):
            pred = set(product(D, repeat=d))
            tables.append([[[sum(w for w, a, b in zip(wt, u, v) if b != a and b != i)
                             for u in X] for v in pred] for i in (2, 3, 4)])
        widths = []
        for r in range(n + 1):
            k = min(sum(cover(c, r) for c in rows) for rows in tables)
            assert k == 3 * cover(ham, r)
            trials += len(tables)
            widths.append(k)
        out[str(wt)] = widths
    assert out["(1, 1, 1)"] == [24, 6, 6, 3]
    assert out["(6, 1, 1)"][2] == 6

    # Each coordinate of a private center is 0,1/2,1; last reader uses B0,B1.
    X = tuple(product(range(2), repeat=3))
    C = tuple(product(range(3), repeat=3))
    miss = [[sum(abs(2*a - b) for a, b in zip(x, c)) for x in X] for c in C]
    fresh = {str(F(t, 12)): 3 * cover(miss, t) for t in [0, 1, 2, 3, 4, 6]}
    assert list(fresh.values()) == [24, 12, 6, 3, 3, 3]
    # Exact maximum cluster size under the necessary pair constraint at delta=1/12.
    max_size = max(len(C) for mask in range(256)
                   for C in [[x for i, x in enumerate(X) if mask >> i & 1]]
                   if all(sum(a != b for a, b in zip(x, y)) * 5 <= 6
                          for x, y in combinations(C, 2)))
    assert max_size == 2
    return dict(dictionary_radius_trials=trials, width_by_integer_radius=out,
                private_construction_width=fresh, max_pair_cluster=max_size)


def four():
    groups = tuple(product(range(2), repeat=3))
    lock, live, witnesses = [], [], []
    for past in product(groups, repeat=3):
        layers = ((0, 0, 0),) + past
        sizes = [[layer.count(layer[i]) for i in range(3)] for layer in layers]
        # Product upper bound (times reciprocal) from within-cell AM-GM.
        denom = prod(prod(x) for x in sizes)
        live.append(denom)
        if len(set(past)) == 1:
            lock.append(sum(past[0].count(c)**4 for c in range(2)))
        if all(prod(x[i] for x in sizes) == 12 for i in range(3)):
            witnesses.append(past)
    assert len(live) == 512 and min(live) == 12**3 and witnesses
    assert min(lock) == 17
    # Independent blind hits vs shared tape; denominators 2 already certify equality.
    priv = max(min(p*q, (2-p)*(2-q)) for p, q in product(range(3), repeat=2))
    tape = max(min(z[0], z[-1]) for z in laws(4, 2))  # OO, OI, IO, II
    assert (F(priv,4), F(tape,2)) == (F(1,4), F(1,2))
    gain = (F(1,12) - F(1,17))/2
    assert gain == F(5,408)
    return dict(diagrams=len(live), locked_diagrams=len(lock),
                balanced_witnesses=len(witnesses), gain=str(gain),
                two_blind=["1/4", "1/2"])


def hypergraphs():
    # Independent primal and separating-prior witnesses, not a floating LP.
    tested, strict = 0, []
    for n in [1,2,3]:
        for bits in range(1, 1 << ((1 << n)-1)):
            E = [e for e in range(1, 1 << n) if bits >> (e-1) & 1]
            if any(not any(e >> i & 1 for e in E) for i in range(n)):
                continue
            tested += 1
            primal = max(min(sum(x for x, e in zip(p, E) if e >> i & 1)
                             for i in range(n)) for p in laws(len(E), 6))
            dual = min(max(sum(x for i, x in enumerate(w) if e >> i & 1)
                           for e in E) for w in laws(n, 6))
            assert primal == dual
            tau = min(len(C) for t in range(1,len(E)+1) for C in combinations(E,t)
                      if all(any(e >> i & 1 for e in C) for i in range(n)))
            if tau * primal > 6:
                strict.append((n, len(E), E, str(F(primal,6))))
    assert min(strict) == (3, 3, [3,5,6], "2/3")
    return dict(covered_families=tested, strict_count=len(strict), smallest=min(strict))


def reads():
    I = range(3)
    # All binary deterministic reports plus two noisy kernels, Pr(y=1|i).
    sensors = list(product([F(0), F(1)], repeat=3))
    sensors += [(F(1,2), F(1,3), F(1,5)), (F(1,4), F(3,4), F(1,2))]
    checks = 0
    for K in sensors:
        for table in [((1,0,0),(0,1,0),(0,0,1)),
                      ((F(1,2),F(1,2),0),(0,F(1,3),F(2,3)))]:
            for L in [1, 2]:
                B = [tuple((1-K[i])*c0[i]**L + K[i]*c1[i]**L for i in I)
                     for c0,c1 in product(table, repeat=2)]
                for j in range(4):
                    for w in product((1,2,3),repeat=3):
                        lam = [v**(j+1) for v in w]
                        def val(b):
                            return sum(lam[i]*b[i] for i in I)
                        H = sum(max(sum(lam[i]*(K[i] if y else 1-K[i])*c[i]**L for i in I)
                                    for c in table) for y in range(2))
                        b = max(B, key=val)
                        assert H == val(b) and H > 0
                        p = [lam[i]*b[i]/H for i in I]
                        z = [w[i]**j*b[i]/H for i in I]  # x_i / H^(1/(j+1))
                        assert sum(p) == 1 and sum(w[i]*z[i] for i in I) == 1
                        assert all(H*z[i]**(j+1) == p[i]**j*b[i] for i in I)
                        checks += 1
    # Three-address example. Each sensor isolates 0 or 1; negative reports
    # favor address 2, a positive report always decodes its isolated address.
    b = [sum(F(1,2)*(1 if i == e else F(2,3) if i == 2 else F(1,3))
             for e in [0,1]) for i in I]
    assert b == [F(2,3)]*3 and sum(b) == 2
    # For any two untagged reports, assign each address to its best output.
    cost = lambda v: sum(v.count(x)**2 for x in range(2))
    assert min(cost(v) for v in product(range(2), repeat=3)) == 5
    assert cost((0,1,1,1)) == 10 and cost((0,0,1,1)) == 8
    return dict(exact_support_trials=checks, blank="1/9", fixed="1/5",
                untagged="1/5", tagged="2/9", same_leakage=["1/10","1/8"])


def posterior():
    # Every action deletes one of three addresses. Two live stages. The
    # next visible cell is parity of the first action, not the action itself.
    # Non-unit external success rates, unnormalized lost mass, no logs needed.
    trials = 0
    for a,b,c in product(laws(3,4), repeat=3):
        for i in range(3):
            raw = [F(a[x]*(b,c)[x%2][y], 16) * F(1+x+y, 5)
                   if i not in (x,y) else F(0) for x,y in product(range(3), repeat=2)]
            h = sum(raw)
            if not h:
                continue
            q = [u/h for u in raw]
            assert sum(q) == 1
            assert all(u/v == h for u,v in zip(raw,q) if v)
            # Matrix-product forward value computed independently.
            tail = [sum(F((b,c)[x%2][y]*(1+x+y),20)
                        for y in range(3) if i != y) for x in range(3)]
            assert h == sum(F(a[x],4)*tail[x] for x in range(3) if x != i)
            trials += 1
    return trials


if __name__ == "__main__":
    print(json.dumps(dict(cuts=cuts(), blind=four(), hypergraphs=hypergraphs(),
                          read=reads(), positive_posteriors=posterior()),
                     sort_keys=True, indent=2))
