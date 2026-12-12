"""Exact word certificates for the quantifier distinction, no PRNG."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb
import json
from quantizer import Machine, Physical, PublicLabel, play, floor_surd


def power(k):
    # Binary complex powering, independent of the controller's ROM recurrence.
    a, b = 1, 0
    c, d = 3, 4
    n = k
    while n:
        if n & 1:
            a, b = a*c - b*d, a*d + b*c
        c, d = c*c - d*d, 2*c*d
        n >>= 1
    return Q(a, 5**k), Q(b, 5**k)


def record(T):
    q = T // 2
    assert T == 2*q
    sq = power(q)[1] ** 2
    for d in range(1, q):
        prior = power(d)[1] ** 2
        assert prior > sq
        if T >= 4:
            assert prior * T * T > 8
    return True


def check_period(M):
    n = 400 * M.T * (M.T+1)**2
    assert (M.P - 1)**2 <= n < M.P**2
    return M.P


def plant(word):
    a = b = Q(0)
    for u in word:
        a, b = (3*a - 4*b)/5 + u, (4*a + 3*b)/5
    return a/len(word), b/len(word)


def inside(T, error):
    return error * error * T**3 <= 1


def receipts(m, s, q, z):
    # The inputs to stop are the two exact endpoint readings and the center.
    return [m.stop(s, q, (z, Q(i, m.T))) for i in (-1, 0, 1)]


def fixed_word(T, cutoffs):
    # Choose actual u in [0,1] producing each requested mesh fraction.
    word = []
    for i, k in enumerate(cutoffs):
        c = power(T-1-i)[0]
        assert abs(c) * 10*T >= 1 and 0 <= k < T
        frac = Q(k, T)
        v = frac if c > 0 or k == 0 else frac - 1
        u = v / (10*T*c)
        assert 0 <= u <= 1
        word.append(u)
    return tuple(word)


def dynamic_test(T):
    # Exhaust all T^(2T) seeds by exact integer multiplicities of equal
    # physical states, comparing against separate scalar generating functions.
    assert record(T)
    m = Machine(T)
    check_period(m)
    word = tuple([Q(1, 7), Q(2, 3), Q(1, 2), Q(1), Q(0), Q(3, 5)][i % 6]
                 for i in range(T))
    hist = Counter({Physical(): 1})
    sizes = [1]
    for date,u in enumerate(word):
        out = Counter()
        for s, n in hist.items():
            for coins in product(range(T), repeat=2):
                nxt = m.fresh(s, u, coins)
                pub = m.public_fresh(date, PublicLabel(s.x,s.y), u, coins)
                assert nxt.phase == (date+1)%T and pub == PublicLabel(nxt.x,nxt.y)
                out[nxt] += n
        hist = out
        sizes.append(len(hist))
    assert sum(hist.values()) == T**(2*T)
    expected = [Counter({0: 1}), Counter({0: 1})]
    for i, u in enumerate(word):
        col = power(T-1-i)
        for a in (0, 1):
            v = u * col[a] / (T*m.h)
            lo = v // 1
            k = v*T // 1 - T * lo
            new = Counter()
            for key, n in expected[a].items():
                new[key+lo] += n * (T-k)
                new[key+lo+1] += n * k
            expected[a] = +new
    exact = Counter()
    for a, i in expected[0].items():
        for b, j in expected[1].items():
            exact[Physical(0, a % m.P, b % m.P)] += i*j
    assert exact == hist
    target = plant(word)
    bad = 0
    for s, n in hist.items():
        assert s.phase == 0
        if any(not inside(T, a-z) for j, z in enumerate(target, 1)
               for a in receipts(m, s, j, z)):
            bad += n
    assert 100*bad <= T**(2*T)
    return {"T": T, "total_seeds": T**(2*T), "states_by_date": sizes,
            "bad_seeds_any_test": bad, "target": list(map(str, target))}


def one_failure():
    T, k = 122, 111
    m = Machine(T)
    assert record(T)
    word = fixed_word(T, [k]*T)
    z = plant(word)[0]
    neg = sum(power(i)[0] < 0 for i in range(T))
    assert z == (k - neg)*m.h
    weights = {}
    for ups in range(T+1):
        # Each count is replayed through the actual stationary API.
        seed = tuple((0 if i < ups else k, (17*i+4) % T) for i in range(T))
        s = play(m, word, seed)
        pub = PublicLabel()
        for date,u in enumerate(word):
            pub = m.public_seeded(date, pub, u, seed)
        assert s == play(m, word, seed) and s.phase == 0
        assert pub == PublicLabel(s.x,s.y)
        assert receipts(m,pub,1,z) == receipts(m,s,1,z)
        assert s.x == (ups - neg) % m.P
        answers = receipts(m, s, 1, z)
        flags = [inside(T, a-z) for a in answers]
        # Exact for every legal noise by the strict period lemma.
        assert (ups-k)**2 > 100*T if ups == 0 else (ups-k)**2 <= 100*T
        assert flags == [ups != 0] * 3
        weights[ups] = comb(T, ups) * k**ups * (T-k)**(T-ups)
    assert sum(weights.values()) == T**T
    failure = Q(weights[0], T**T)
    assert failure == Q(11, 122)**122 and 0 < failure < Q(1, 100)
    return {"T": T, "cutoff": k, "strict_period": check_period(m), "ups_counts": len(weights),
            "bad_ups": [0], "failure_probability": "(11/122)^122",
            "target_1_in_mesh_units": k-neg, "all_down_error_squared_over_eps_squared": str(Q(k*k,100*T))}


def exposed():
    T = 786
    assert record(T)
    m = Machine(T)
    # Uniformly prove eligibility of all dates for all possible cutoffs.
    assert all(abs(power(i)[0]) * (10*T) >= 1 for i in range(T))
    assert (T-1)**2 > 400*T
    rows = 0
    for r in range(T):
        k0, k1 = r, (r+1)%T
        down, up = int(r < k0)*T-k0, int(r < k1)*T-k1
        assert down == -r and up == T-1-r
        rows += 1
    examples = []
    test_seeds = [
        [0]*T, [T-1]*T, [T//2]*T, [i % 2 * (T-1) for i in range(T)],
        [(73*i*i+511*i+4) % T for i in range(T)]
    ]
    for u in test_seeds:
        plus = 2 * sum(u) < T*(T-1)
        ks = [(r+int(plus)) % T for r in u]
        word = fixed_word(T, ks)
        seed = tuple((u[i], (257*i+73) % T) for i in range(T))
        s = play(m, word, seed)
        assert s.phase == 0
        # Independently evaluate the exact first target with binary powers.
        z = sum(power(T-1-i)[0] * w for i, w in enumerate(word))/T
        err = Q(T*(T-1)-sum(u) if plus else -sum(u), T)
        assert 2*abs(err) >= T-1 and err**2 > 100*T
        answers = receipts(m, s, 1, z)
        assert (answers[1]-z)/m.h == err
        assert all(not inside(T, a-z) for a in answers)
        examples.append({"mode": "up" if plus else "down",
                         "signed_error_in_mesh_units": str(err), "first_residue": s.x})
    return {"T": T, "strict_period": check_period(m), "eligible_dates": T, "coin_rows": rows,
            "failure_for_every_exposed_seed_of_this_machine": True, "examples": examples,
            "min_squared_error_over_eps_squared": str(Q((T-1)**2, 400*T))}


def first_records():
    # Compare absolute imaginary parts as fractions with no angle calls.
    records = []
    best = Q(2)
    for q in range(1,394):
        cur = abs(power(q)[1])
        if cur < best:
            records.append(2*q)
            best = cur
    assert records == [2,6,14,20,34,88,122,332,786]
    assert all(T <= 100 for T in records if T < 122)
    assert all(T <= 400 for T in records if T < 786)
    nearest_cases = 0
    for T in records[:-1]:
        assert T % 2 == 0
        # For threshold r=T/2-1, count k=0..T-1 covers all fractions
        # [k/T,(k+1)/T). Both one-sided endpoint bounds are checked.
        r = T//2 - 1
        for k in range(T):
            up = int(r < k)
            assert max(abs(up*T-k),abs(up*T-k-1))*2 <= T
            nearest_cases += 1
        assert T**2 <= 400*T
    return {"record_horizons_through_786":records,
            "first_nonzero_failure_for_this_machine":122,
            "first_universally_defeated_exposed_seed_for_this_machine":786,
            "nearest_rounding_fraction_bins":nearest_cases}


def floor_test():
    checks = 0
    for t, ix, iy, d in product((1, 2, 6, 9, 16, 34, 122, 786), range(-7,8), range(-4,5), range(1,6)):
        x, y = Q(ix, d), Q(iy, d)
        k = floor_surd(x, y, t)
        def at_least(a):
            c = a-x
            if y >= 0:
                return c <= 0 or c*c <= t*y*y
            return c < 0 and c*c >= t*y*y
        assert at_least(k) and not at_least(k+1)
        checks += 1
    return checks


if __name__ == "__main__":
    assert __debug__
    report = {"minimality":first_records(),
              "complete_distributions": [dynamic_test(2), dynamic_test(6)],
              "fixed_history": one_failure(), "exposed_seed": exposed(),
              "exact_surd_floors": floor_test()}
    print(json.dumps(report, indent=2, sort_keys=True))
