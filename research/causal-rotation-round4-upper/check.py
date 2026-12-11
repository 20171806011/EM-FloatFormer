"""Exact regression checks; no floating-point comparisons, no packages."""
from fractions import Fraction as F
from itertools import product
from math import isqrt
from collections import defaultdict
import json


def powers(n):
    a, b, d = 1, 0, 1
    for _ in range(n):
        yield a, b, d
        a, b, d = 3*a-4*b, 4*a+3*b, 5*d
        assert a*a+b*b == d*d


def records(n):
    h, w = 2, 1
    ret = []
    for k, (_, b, d) in enumerate(powers(n+1)):
        if k and abs(b)*w < h*d:
            h, w = abs(b), d
            ret.append(k)
    return ret


def coeff(t):
    pw = list(powers(t))
    denominator = pw[-1][2]
    v = [(a*(denominator//d), b*(denominator//d))
         for a, b, d in reversed(pw)]
    return v, denominator


def phase_pairs(t, p, v):
    # contribution before division by T and by the common denominator
    out = []
    for j in range(2):
        pairs = []
        for s in range(p):
            ids = sorted(range(s, t, p), key=lambda i: v[i][j])
            for a, b in zip(ids[:len(ids)//2], reversed(ids)):
                pairs.append((v[b][j]-v[a][j], b, a))
        out.append(sorted(pairs, reverse=True))
    return out


def exceeds(raw, den, t):
    return t*raw*raw > 4*den*den


def witness(t, p, v, den):
    # Minimum Hamming support over all pairs with the same phase multisets.
    candidates = []
    for j, pairs in enumerate(phase_pairs(t, p, v)):
        raw = 0
        for k, (gap, _, _) in enumerate(pairs, 1):
            raw += gap
            if exceeds(raw, den, t):
                candidates.append((k, j, pairs[:k]))
                break
    if not candidates:
        return None
    k, j, pairs = min(candidates)
    words = [[0]*t for _ in range(2)]
    for _, b, a in pairs:
        words[0][b] = words[1][a] = 1
    for s in range(p):
        assert sorted(words[0][s::p]) == sorted(words[1][s::p])
    assert sum(x != y for x, y in zip(*words)) == 2*k
    gaps = [sum((x-y)*row[c] for x, y, row in zip(*words, v))
            for c in range(2)]
    assert exceeds(gaps[j], den, t)
    scale = 1
    # If useful shrink both words by a common dyadic factor.
    while max(abs(g) for g in gaps)**2 > 4*t*(den*scale)**2:
        scale *= 2
    assert exceeds(max(map(abs, gaps)), den*scale, t)
    assert all(g*g <= 4*t*(den*scale)**2 for g in gaps)
    # Actual common receipt for each probe is the midpoint.
    result = {"T": t, "period": p, "min_hamming": 2*k,
              "nonzero_dates_1based": [[i+1 for i, x in enumerate(w) if x]
                                       for w in words],
              "amplitude_denominator": scale}
    if t <= 122:
        targets = [[F(sum(x*r[c] for x, r in zip(w, v)), den*t*scale)
                    for c in range(2)] for w in words]
        common = [(x+y)/2 for x, y in zip(*targets)]
        assert all((z[c]-common[c])**2*t <= 1
                   for z in targets for c in range(2))
        assert any((x-y)**2*t**3 > 4 for x, y in zip(*targets))
        result["common_receipts"] = list(map(str, common))
    return result


def brute():
    # Independent binary orbit exhaustion: exact optimal support up to T=9.
    checked = 0
    for t in range(2, 10):
        v, den = coeff(t)
        for p in range(1, t+1):
            groups = defaultdict(list)
            for x in product([0, 1], repeat=t):
                key = tuple(sum(x[s::p]) for s in range(p))
                z = tuple(sum(bit*r[j] for bit, r in zip(x, v))
                          for j in range(2))
                groups[key].append((x, z))
            gap, supp = 0, t+1
            for cells in groups.values():
                for i, (w, x) in enumerate(cells):
                    for v0, y in cells[:i]:
                        d = max(abs(a-b) for a, b in zip(x, y))
                        gap = max(gap, d)
                        if exceeds(d, den, t):
                            supp = min(supp, sum(a != b for a, b in zip(w, v0)))
                        checked += 1
            assert gap == max(sum(g for g, _, _ in pairs)
                              for pairs in phase_pairs(t, p, v))
            ans = witness(t, p, v, den)
            assert (t+1 if ans is None else ans["min_hamming"]) == supp
    return checked


def rank_near(t, p, pw):
    a, _, d = pw[p]
    k = (t-1)//p
    # k^2 (2-2cos(pθ)) <= ε²/4 = 1/(4T³)
    return 8*t**3*k*k*(d-a) <= d


def floor_rad(a, b, t):
    """floor(a + b sqrt(t)) with exact negative and tie treatment."""
    a, b = F(a), F(b)
    d = a.denominator*b.denominator
    x, y = int(a*d), int(b*d)
    n = y*y*t
    k = isqrt(n)
    return (x + (k if y >= 0 else -k-int(k*k < n)))//d


def exact_phase(t):
    v, den = coeff(t)
    p = t*t+t+1
    paths = [
        [F(0)]*t, [F(1)]*t, [F(1, 2)]*t,
        [F(i % 2) for i in range(t)],
        [F((i*i+17*i+3) % 23, 22) for i in range(t)]
    ]
    checks = 0
    for word in paths:
        m = (0, 0, 0)
        for u in word:
            ph, x, y = m
            da = [floor_rad(F(1, 2), a*u*t/(2*den), t) for a in v[ph]]
            m = ((ph+1) % t, (x+da[0]) % p, (y+da[1]) % p)
        assert m[0] == 0
        for j in range(2):
            # Raw exact target in mesh units is b sqrt(t).
            b = sum(a[j]*u*t/(2*den) for a, u in zip(v, word))
            z = m[1+j]
            for sign in (-1, 1):
                r0 = F(sign*t*t, 2)
                d = z+p*floor_rad((r0-z)/p+F(1, 2), b/p, t)
                # -t/2 <= b sqrt(t)-d <= t/2, endpoints included.
                assert floor_rad(F(t, 2)-d, b, t) >= 0
                assert floor_rad(F(t, 2)+d, -b, t) >= 0
                checks += 1
    return checks


# The two real coordinates are in Q(sqrt(3)). Integer-pair arithmetic here
# keeps all finite comparisons exact, including nearest-neighbour ties.
def add(x, y): return (x[0]+y[0], x[1]+y[1])
def scale(x, k): return (x[0]*k, x[1]*k)
def neg(x): return scale(x, -1)
def sub(x, y): return add(x, neg(y))
def sq(x): return (x[0]**2+3*x[1]**2, 2*x[0]*x[1])
def sign(x):
    a, b = x
    if b == 0:
        return (a > 0)-(a < 0)
    if b < 0:
        return -sign(neg(x))
    return 1 if a >= 0 or 3*b*b > a*a else -1
def near(v): return floor_rad(v[0]+F(1, 2), v[1], 3)
def rot(x, y):
    return (scale(sub(scale(x, 3), scale(y, 4)), F(1, 5)),
            scale(add(scale(x, 4), scale(y, 3)), F(1, 5)))
def lattice(i, j):
    # In units of a: v=(2,-1), w=(1+sqrt(3)/2,-1/2+sqrt(3)).
    return ((2*i+j, F(j, 2)), (-i-F(j, 2), j))
def closest(x, y):
    # j*= 2(x+2y)/(5 sqrt(3)), i*=(2x-y)/5 - j*/2.
    d, e = add(x, scale(y, 2))
    j0 = (F(2*e, 5), F(2*d, 15))
    i0 = sub(scale(sub(scale(x, 2), y), F(1, 5)), scale(j0, F(1, 2)))
    best = None
    for i in range(near(i0)-1, near(i0)+2):
        for j in range(near(j0)-1, near(j0)+2):
            u, v = lattice(i, j)
            error = add(sq(sub(x, u)), sq(sub(y, v)))
            if best is None or sign(sub(error, best[0])) < 0:
                best = error, (i, j)
    assert sign(sub(best[0], (F(5, 3), 0))) <= 0
    return best[1]


def hex_run(t):
    # Conservative h<=ε/T, not the sharper support-calibrated cap.
    d = 10**12
    a = F(isqrt((3*d*d)//(5*t**5)), d)
    assert a > 0 and 5*t**5*a*a <= 3 and 4*t*a <= 1
    paths = [
        [F(0)]*t, [F(1)]*t, [F(1, 2)]*t,
        [F(i % 2) for i in range(t)],
        [F((i*i+17*i+3) % 23, 22) for i in range(t)],
        [F(1, 2) + (-1)**i*2*t*a for i in range(t)]
    ]
    checks = 0
    for idx, word in enumerate(paths):
        state = (0, 0)
        target = ((0, 0), (0, 0))
        for l, u in enumerate(word, 1):
            assert 0 <= u <= 1
            w = ((u-F(1, 2))/(t*a), 0)
            x, y = rot(*lattice(*state))
            state = closest(add(x, w), y)
            tx, ty = rot(*target)
            target = (add(tx, w), ty)
            if idx == 5:
                assert state == (l % 2, 0)
            d0 = [sq(sub(v, z)) for v, z in zip(lattice(*state), target)]
            assert sign(sub(scale(add(*d0), a*a*t**5), (l*l, 0))) <= 0
            checks += 1
    return checks


def main():
    qs = records(400)
    assert qs == [1, 3, 7, 10, 17, 44, 61, 166, 393]
    stats, records_short = [], []
    for q in qs:
        t = 2*q
        pw, (v, den) = list(powers(t+1)), coeff(t)
        if q > 1:
            assert all(abs(pw[k][1])*q > pw[k][2] for k in range(1, q))
        if t >= 64:
            ok = [p for p in range(1, t) if rank_near(t, p, pw)]
            raw = [p for p in range(1, t+1)
                   if not any(exceeds(sum(g for g, _, _ in row), den, t)
                              for row in phase_pairs(t, p, v))]
            assert all(p >= q for p in ok+raw)
            row = {"T": t, "first_admissible_multiset_period": min(raw),
                   "near_periods_below_T": ok, "reject_below_q": q-1}
            stats.append(row)
        if t in (88, 122):
            records_short.append(witness(t, 1 if t == 88 else q, v, den))
    # Old T=122 example succeeds only at the alternate precision.
    a, _, d = list(powers(62))[61]
    assert 3600*(2*d-2*a) <= d
    # Last two symbols only, T=88, p=1: exact legal common midpoint.
    assert F(4, 440)**2*88**3 > 4 and F(2, 440)**2*88 <= 1
    print(json.dumps({
        "strict_records_through_400": qs, "period_checks": stats,
        "binary_orbit_pairs_exhausted": brute(),
        "exact_minimum_support_examples": records_short,
        "charged_phase_endpoint_answers": sum(exact_phase(t) for t in (14, 88, 122)),
        "hexagon_single_writes": sum(hex_run(t) for t in (14, 88, 122)),
        "prior_T122_eps_one_thirtieth_period61_passes": True
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
