#!/usr/bin/env python3
"""Integer/rational diagnostics independent of the asymptotic proof."""
from fractions import Fraction as Q
from itertools import product
from math import gcd, isqrt
import json


def atan_interval(m, terms=300):
    # Alternating series for atan(1/m), ending in a negative term.
    assert terms % 2 == 0
    low = sum((Q((-1)**i, (2*i+1)*m**(2*i+1)) for i in range(terms)), Q(0))
    return low, low + Q(1, (2*terms+1)*m**(2*terms+1))


def beta_interval():
    # theta = 2 atan(1/2); pi/4 = atan(1/2) + atan(1/3).
    a, b = atan_interval(2)
    c, d = atan_interval(3)
    D = 2**512
    lo, hi = (a*D)//(2*(b+d)), (b*D)//(2*(a+c))
    assert lo == hi
    return lo, D


def strict_records():
    B, D = beta_interval()
    bestlo = besthi = D
    records = []
    stop = 10**6
    for q in range(1, stop+1):
        rem = (B*q) % D
        d = min(rem, D-rem)
        if d+q < bestlo:
            records.append(q)
            bestlo, besthi = d-q, d+q
        else:
            assert d-q > besthi
    # Completely independent comparison via |Im(3+4i)^q| / 5^q.
    a, b, den, smallest = 1, 0, 1, None
    exact = []
    for q in range(1, 50001):
        a, b = 3*a - 4*b, 4*a + 3*b
        den *= 5
        if smallest is not None:
            smallest *= 5
        if smallest is None or abs(b) < smallest:
            if q >= 2:
                assert ((2*q)*smallest)**2 > 8*den**2
            smallest = abs(b)
            exact.append(q)
    assert exact == [q for q in records if q <= 50000]
    assert 3 in exact and 7 in exact

    # Continued fractions propose candidates only.  A coprime nearest
    # numerator with error < 1/(2q) is a direct strict-record certificate.
    a, b, h0, h1, k0, k1 = B, D, 0, 1, 1, 0
    targets = [18, 42, 82, 122, 162, 202]
    certified = []
    while b and targets:
        term, rem = divmod(a, b)
        a, b = b, rem
        h0, h1, k0, k1 = h1, term*h1+h0, k1, term*k1+k0
        if k1 < 2**targets[0]:
            continue
        E = max(abs(B*k1-D*h1), abs((B+1)*k1-D*h1))
        if gcd(h1, k1) == 1 and 2*k1*E < D:
            certified.append({"p": h1, "q": k1, "twice_q_error_numerator": 2*k1*E,
                              "active_stages": budgets(2*k1)})
            targets.pop(0)
    assert not targets
    return {"dyadic_numerator": B, "denominator": D, "counted_through": stop,
            "records": records, "gaussian_exact_through": 50000, "large": certified}


def budgets(T):
    assert T >= 2**18
    S = isqrt(T-1)+1
    r = 1
    used = j = 0
    while r < S:
        n = T // (128*2**j)
        assert r == (2**(5*j))**4 and r*r < T
        assert 2 <= n and T <= 256*2**j*n
        assert n*n*T >= 128**2 and n**4*T >= 1024**2
        assert 2**34 * T**5 <= 2**(5*j+74) * n**5
        used += 12*n
        assert used*16 <= 3*T
        r *= 2**20
        j += 1
    assert 2*(used+28*(T//128)) < T
    assert (5*S)**2 <= 100*T and 256**4 > 150000
    return j


def converters():
    fixtures = transitions = wraps = 0
    for T in range(1, 49):
        for p in range(1, T+4):
            L = (T+p-1)//p
            for d in range(0, T+4):
                K = min(L, d//gcd(p, d)) if d else L
                mem, used, requests = 0, {0}, {}
                for t in range(1, T+1):
                    r = t % p
                    assert mem == ((t-1)//p) % K
                    k = p*mem+(r+p-1)%p+1
                    emit = k % d if d else k
                    expect = t % d if d else t
                    assert emit == expect
                    requests.setdefault(r, set()).add(expect)
                    mem = (mem+(r == 0)) % K
                    used.add(mem)
                    transitions += 1
                assert len(used) == max(map(len, requests.values())) == K
                if not d and T % p == 0:
                    assert mem == 0
                    wraps += 1
                fixtures += 1
    return {"T_p_d_fixtures": fixtures, "writes": transitions,
            "public_final_wraps": wraps}


def implementations():
    # Test real deterministic row sharing on all words. The synthetic
    # seven-name public rows are deliberately time varying.
    count = ticks = 0
    for T in range(1, 10):
        for p in range(1, T+3):
            L = (T+p-1)//p
            get = lambda t, s, x: (t*t + (t+3)*s + (1+t*t)*x) % 7
            rows = {}
            visited = {(0, 0)}
            for word in product((0, 1), repeat=T):
                q, s, ref = 0, 0, 0
                autonomous = (0, 0, 0)
                for t, x in enumerate(word, 1):
                    r = t % p
                    key = (r, q, s, x)
                    date = p*q+(r-1)%p+1
                    q, s = (q+(r == 0)) % L, get(date, s, x)
                    assert rows.setdefault(key, (q, s)) == (q, s)
                    ref = get(t, ref, x)
                    assert s == ref
                    z, b, y = autonomous
                    z = (z+1) % p
                    autonomous = (z, *rows[z, b, y, x])
                    assert autonomous == (r, q, s)
                    ticks += 1
                    visited.add((q, s))
                count += 1
            assert len(visited) <= L*7
    return {"words": count, "writes": ticks}


def nearest_multiple_index(x, period):
    return (x+period/2)//period


def modular():
    # Values in units of h. epsilon/h = T/2 and sigma/h = T^2/2.
    # Work with rational errors including the closed endpoints, even when
    # sqrt(T) is irrational. Negative residue lifts occur in the rotation.
    total = fails_at_equality = 0
    for T in (2, 6, 14, 20, 34, 88, 122, 332, 786, 2690):
        P = T*T+T+1
        for k in (-100*P-1, -P+2, -7, 0, 1, P-1, 3*P+8):
            for e, xi in product((Q(-1), Q(-1, 3), Q(0), Q(1, 2), Q(1)), repeat=2):
                r = k + e*Q(T, 2) + xi*Q(T*T, 2)
                z = k % P
                assert z + P*nearest_multiple_index(r-z, Q(P)) == k
                short = P-1
                if k % short + short*nearest_multiple_index(r-k%short, Q(short)) != k:
                    assert e == xi == 1
                    fails_at_equality += 1
                total += 1
    assert fails_at_equality
    return {"closed_endpoint_trials": total, "failures_if_period_one_less": fails_at_equality}


def two_ticks():
    # T=2 continuum verification at rectangle corners. All differences
    # are affine, so these corner extrema also bound the entire rectangles.
    def z(u, v):
        return ((3*u/5+v)/2, 2*u/5)
    def sq(K, d):
        return 2**K * d**2
    for a in (Q(0), Q(1, 2)):
        values = [z(u, v) for u, v in product((Q(0), Q(1)), (a, a+Q(1, 2)))]
        assert all(sq(3, max(v)-min(v)) <= 4 for v in zip(*values))
    x, y = z(Q(1), Q(1))
    assert sq(3, x) > 4 and max(sq(1, x), sq(1, y)) <= 4
    return {"all_periods_continuous_width": 2, "terminal_only_width": 2}


if __name__ == "__main__":
    print(json.dumps({"records": strict_records(), "converters": converters(),
                      "state_machine": implementations(), "modular": modular(),
                      "two": two_ticks()}, indent=2))
