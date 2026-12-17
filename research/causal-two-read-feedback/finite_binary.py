"""Four reachable histories, continuous actions, exact minimax by two bounds.

The raw model has c=1/2 and beta=1/64.  The four one-letter histories
carry x in {0,1/2} and method in {-1,+1}. Weighted averages give
universal lower bounds for each arrangement of shared names.  Feasible
centroid tables separately give upper bounds. Equality is checked after
minimization. There is no discretization of the real action spaces.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product, combinations

from raw import SIGNS, binary


C, BETA = Q(1, 2), Q(1, 64)
WORLD = tuple(product((Q(0), C), SIGNS))
ALL = tuple(range(4))
WEIGHTS = [tuple((mask >> i) & 1 for i in ALL) for mask in range(1, 16)]
WEIGHTS += [tuple(33 if i in pair else 31 for i in ALL) for pair in combinations(ALL, 2)]


def partitions(n):
    if n <= 1:
        yield (0,)*n
        return
    for p in partitions(n-1):
        for j in range(2+max(p)):
            yield p+(j,)


def refines(p, q):
    return all(p[i] != p[j] or q[i] == q[j] for i, j in product(ALL, repeat=2))


@lru_cache(None)
def centre(p, i, wt):
    pool = [j for j in ALL if p[j] == p[i]]
    if not any(wt[j] for j in pool):
        wt = (1, 1, 1, 1)
    mass = sum(wt[j] for j in pool)
    xbar = sum(WORLD[j][0]*wt[j] for j in pool)/mass
    ebar = Q(sum(WORLD[j][1]*wt[j] for j in pool), mass)
    return xbar, 4*xbar-1, ebar


@lru_cache(None)
def component(p, is_first, mask):
    diffs = []
    for i, (x, e) in enumerate(WORLD):
        a, t, w = centre(p, i, mask)
        diffs.append((x-a)**2 if is_first else (BETA*(4*x-1-t)**2+(e-w)**2)/2)
    return tuple(diffs)


def candidates(both):
    parts = list(partitions(4))
    for p in parts:
        allowed = [q for q in parts if refines(p, q)]
        for q in allowed:
            for r in (allowed if both else [None]):
                m, k = len(set(p)), len(set(q))+(len(set(r)) if both else 1)
                low, high = Q(0), Q(100)
                for mask in WEIGHTS:
                    a, b = component(p, True, mask), component(q, False, mask)
                    d = component(r, False, mask) if both else (Q(0),)*4
                    scores = [a[i]+b[i]+d[i] for i in ALL]
                    low = max(low, sum(scores[i]*mask[i] for i in ALL)/sum(mask))
                    if max(scores) < high:
                        high, witness = max(scores), (p, q, r, mask)
                yield m, k, low, high, witness


def replay(witness):
    p, q, r, wt = witness
    first, hand, second, save, reply = {}, {}, {}, {}, {}

    def assign(table, key, value):
        assert table.setdefault(key, value) == value

    for i in ALL:
        m = p[i]
        assign(first, m, centre(p, i, wt)[0])
        for z, part in zip(SIGNS, (q, r)):
            key = (z, part[i] if part else 0)
            assign(hand, (m, z), key)
            if part:
                _, t, ebar = centre(part, i, wt)
                assign(second, key, (t, z*ebar))
            else:
                assign(second, key, (Q(0), Q(0)))
            for y in SIGNS:
                l = (z, y if part else 1)
                assign(save, (key, y), l)
                assign(reply, l, l)
    fees = []
    for i, (x, e) in enumerate(WORLD):
        m = p[i]
        b = {z: second[hand[m, z]] for z in SIGNS}
        codes = {(z, y): reply[save[hand[m, z], y]] for z, y in product(SIGNS, repeat=2)}
        fees.append(binary(C, BETA, x, e, first[m], b, codes)[1])
    return (len(first), len(second), len(reply)), tuple(fees)


def continuous_cells(both):
    pairs = list(candidates(both))
    offset = 0 if both else 16
    price, special = {}, {}
    for m in range(1, 5):
        row = []
        for k in range(2, 9 if both else 6):
            fits = [c for c in pairs if c[0] <= m and c[1] <= k]
            lower, best = min(c[2] for c in fits), min(fits, key=lambda c: c[3])
            assert lower == best[3]
            widths, fees = replay(best[4])
            assert widths == (best[0], best[1], 4 if both else 3)
            assert max(fees) == lower+offset
            row.append(max(fees))
            if m == k == 3 and both:
                assert lower == Q(1121, 2048)
                special = {"partitions_and_weights": best[4], "fees": fees}
        price[str(m)] = row
    return {"arrangements": len(pairs), "m_by_k_starting_at_two": price,
            "special": special}


def check_binary():
    answer = {(z, y): (z, y) for z, y in product(SIGNS, repeat=2)}
    receipts = []
    for x, e in WORLD:
        t = 4*x-1
        b = {z: (t, e*z) for z in SIGNS}
        oracle = binary(C, BETA, x, e, x, b, answer)
        assert oracle[0] == Q(5, 16) and oracle[1] == 0
        assert binary(C, BETA, x, -e, x, b, answer)[1] == 4
        for w in (Q(-1), Q(0), Q(1, 3), Q(1)):
            fixed = {z: (t, w) for z in SIGNS}
            assert binary(C, BETA, x, e, x, fixed, answer)[1] == 1+w*w
        receipts.append((x, e, oracle[0]))
    return {"four_histories": receipts, "three_last": continuous_cells(False),
            "four_last": continuous_cells(True)}
