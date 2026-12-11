#!/usr/bin/env python3
"""Exact-rational tests of the public and stationary controllers; no network."""
from fractions import Fraction as F
from itertools import combinations, product
from math import floor, ceil
import json
import random

MODES = ("none", "comp", "pre", "post")


def rot(z):
    x, y = z
    return ((3*x - 4*y)/5, (4*x + 3*y)/5)


def run_world(word):
    x, y = F(0), F(0)
    for u in word:
        x, y = rot((x, y))
        x += u
    return x / len(word), y / len(word)


def rnd(x):
    return floor(x + F(1, 2))


def lift(h, r, z, p):
    return z + p*rnd((r-h*z)/(h*p))


class Encoder:
    """For a public clock call update with phase t-1. For an autonomous loader,
    call tick on the *charged* (phase, residue pair), starting at (0, (0,0)).
    Using q<T changes the coefficients; the drift check below is mandatory.
    """
    def __init__(self, t, eps, sig, mode, phase_count=None):
        assert t >= 2 and eps > 0 and sig >= 0
        self.t, self.e, self.s, self.mode = t, eps, sig, mode
        self.h = h = eps/t
        self.q = q = phase_count if phase_count is not None else t
        assert 1 <= q <= t
        vs = [(F(1), F(0))]
        for _ in range(t):
            vs.append(rot(vs[-1]))
        self.coeff = tuple((x/t, y/t) for x, y in reversed(vs[t-q:t]))
        x, y = vs[q]
        self.drift2 = ((t-1)//q)**2 * ((x-1)**2+y*y)
        assert self.drift2 <= (eps/2)**2
        # The same periods work for q<T: the surrogate sum has norm at most 1.
        # For its noise comparison we need eps, not eps/2, in the short modulus.
        self.err = eps/2 if q == t else eps
        short = floor(2*(sig+self.err)/h)+1
        long = floor(2*(1+eps/2)/h)+1
        both = floor(4*(1+eps/2)/h)+1
        self.mods = {"none": (long, long), "comp": (both, short),
                     "pre": (short, long), "post": (short, short)}[mode]

    def update(self, old, u, phase):
        x, y = self.coeff[phase]
        a, b = rnd(x*u/self.h), rnd(y*u/self.h)
        if self.mode == "comp":
            a, b = a+b, a
        return ((old[0]+a) % self.mods[0], (old[1]+b) % self.mods[1])

    def tick(self, m, u):
        phase, old = m
        return ((phase+1) % self.q, self.update(old, u, phase))

    def probe(self, query):
        if self.mode == "none":
            return None
        if self.mode == "pre":
            return 0
        if self.mode == "comp":
            return 1-query
        return query

    def answer(self, m, query, receipt):
        a, b = m
        p, s = self.mods
        h = self.h
        if self.mode == "comp":
            total = lift(h, F(0), a, p)
            if query == 0:
                return h*lift(h, h*total-receipt, b, s)
            return h*(total-lift(h, receipt, b, s))
        use = self.probe(query) == query
        return h*lift(h, receipt if use else F(0), m[query], self.mods[query])

    def check(self, word, target):
        phase, m = 0, (0, 0)
        path = []
        for u in word:
            phase, m = self.tick((phase, m), u)
            assert 0 <= phase < self.q
            assert all(0 <= v < mod for v, mod in zip(m, self.mods))
            path.append((phase, m))
        for i in (0, 1):
            a = self.probe(i)
            for noise in (-self.s, F(0), self.s):
                r = target[a] + noise if a is not None else None
                assert abs(self.answer(m, i, r)-target[i]) <= self.e
        return path


def stationary_grid(word, eps):
    # No phase here, including through the last update.
    h = eps/len(word)
    p = floor(2*(1+eps)/h)+1
    state = (0, 0)
    for u in word:
        old = tuple(h*lift(h, F(0), z, p) for z in state)
        x, y = rot(old)
        state = (rnd((x+u/len(word))/h) % p, rnd(y/h) % p)
    ans = tuple(h*lift(h, F(0), z, p) for z in state)
    assert all(abs(a-b) <= eps for a, b in zip(ans, run_world(word)))
    return p


def strip_counts():
    # A finite exercise of the two-frame strip inequality, not a proof by sampling.
    n = 0
    for d in (7, 17, 27, 44, 61, 78, 105):
        c, s = F(1), F(0)
        for _ in range(d):
            c, s = rot((c, s))
        sig, eps = F(1, 8), F(1, 2048)
        if not (2*eps < abs(s)*sig and abs(s) <= sig/2):
            continue
        for x, y in product([F(i, 2048) for i in range(-4, 5)],
                            [F(i, 64) for i in range(-128, 129)]):
            if abs(x) > 2*eps or abs(y) <= 2*sig:
                continue
            assert 2*eps < abs(c*x-s*y) <= 2*sig
            n += 1
    assert n > 0
    return n


def bands():
    # Binary atoms, listed in lexicographic input order. Each receipt menu is
    # minimized over a single probe at every (color, query) pair.
    world = [run_world(w) for w in product((F(0), F(1)), repeat=3)]
    s, e = F(1, 8), F(1, 16)
    all_ids = tuple(range(8))
    def best(ids, q):
        return min((max((abs(world[i][q]-world[j][q])
                        for i in ids for j in ids
                        if abs(world[i][a]-world[j][a]) <= 2*s), default=F(0)), a)
                   for a in (0, 1))
    def good(ids):
        return all(best(ids, q)[0] <= 2*e for q in (0, 1))
    def classes(z):
        return [tuple(i for i in all_ids if z[i] == m) for m in sorted(set(z))]
    def valid(z):
        return all(good(ids) for ids in classes(z))
    assert all(good(v) for v in combinations(all_ids, 2))
    triples = [v for v in combinations(all_ids, 3) if not good(v)]
    assert len(triples) == 24
    ok = [(0,)+b for b in product((0, 1), repeat=7) if valid((0,)+b)]
    assert ok == [tuple(b ^ c for a, b, c in product((0, 1), repeat=3))]

    def outcomes(f):
        ans = []
        for w in product((0, 1), repeat=3):
            m = 0
            for u in w:
                m = f(m, u)
            ans.append(m)
        return tuple(ans)
    assert not any(valid(outcomes(lambda m, u: table[2*m+u]))
                   for table in product((0, 1), repeat=4))
    g = lambda m, u: (2*m+u) % 3
    z = outcomes(g)
    assert valid(z)
    bits = (0, 1, 3)
    assert all((bits[m] ^ bits[g(m, u)]).bit_count() <= 1
               for m in range(3) for u in (0, 1))
    # An autonomous predecessor certificate using the coded two-bit path graph.
    reach = [(0,)]
    for _ in range(3):
        reach.append(tuple(sorted({g(m,u) for m in reach[-1] for u in (0,1)})))
    assert set().union(*reach) == {0, 1, 2}
    # Every compatible band pair remains compatible only where the two atoms
    # were compatible. For an actual answer choose the midpoint in the
    # receipt-compatible union, *not* a mean of all label members.
    delta = F(1, 1200)
    assert 2*delta + 2*s < F(19, 75)
    assert 2*delta + F(9, 75) < 2*e
    for zc in [ok[0], z]:
        for ids in classes(zc):
            for q in (0, 1):
                _, a = best(ids, q)
                for i, j in product(ids, repeat=2):
                    if abs(world[i][a]-world[j][a]) <= 2*s + 2*delta:
                        assert abs(world[i][q]-world[j][q]) + 2*delta <= 2*e
    return {"good_pairs": 28, "bad_triples": len(triples),
            "two_colorings_up_to_complement": 128, "valid_colorings": ok,
            "two_state_tables_tested": 16, "valid_two_state_tables": 0,
            "public_probes_zero_based": [[best(v,q)[1] for q in (0,1)]
                                            for v in classes(ok[0])],
            "stationary_three": z, "reachable_by_cut": reach,
            "public_width": 2, "stationary_width": 3}


def checks():
    tests = []
    for t, eps, sig, alphabet in [
            (2, F(1,16), F(1,8), (F(0),F(1,32),F(1,2),F(1))),
            (5, F(1,256), F(1,16), (F(0),F(1,2),F(1))),
            (6, F(1,40), F(1,39), (F(0),F(1,2),F(1))),
            (8, F(1,64), F(1,8), (F(0),F(1))),
            (9, F(1,8), F(1,8), (F(0),F(1)))]:
        es = [Encoder(t, eps, sig, mode) for mode in MODES]
        projected = {mode: [set() for _ in range(t)] for mode in MODES}
        n = 0
        for word in product(alphabet, repeat=t):
            target = run_world(word)
            stationary_grid(word, eps)
            for enc in es:
                for j, state in enumerate(enc.check(word, target)):
                    projected[enc.mode][j].add(state[1])
            n += 1
        tests.append({"T": t, "epsilon": str(eps), "sigma": str(sig), "words": n,
                      "finite_grid_widths_of_constructed_machines":
                    {mode: list(map(len, projected[mode])) for mode in MODES}})
    # One concrete strict phase saving over both naive upper bounds.
    # eps=1/30, sigma=1/15 requires a slightly larger short modulus at q<T;
    # this example still beats the direct exact T-phase implementation.
    t, eps, sig, q = 122, F(1,30), F(1,15), 61
    qencs = [Encoder(t, eps, sig, mode, q) for mode in MODES]
    rng = random.Random(1729)
    for w in [(F(0),)*t, (F(1),)*t] + [
            tuple(F(rng.randrange(99), 98) for _ in range(t)) for _ in range(24)]:
        target = run_world(w)
        p = stationary_grid(w, eps)
        for enc in qencs:
            enc.check(w, target)
    qbits = q*qencs[-1].mods[0]**2
    tbits = t*Encoder(t, eps, sig, "post").mods[0]**2
    assert qbits < min(tbits, p*p)
    ties = 0
    for z in range(-100, 101):
        assert rnd(F(z)-F(1,2)) == z
        for p0 in range(1, 19):
            for sign in (-1,1):
                r = F(z)+sign*(F(p0,2)-F(1,3))
                assert lift(F(1),r,z%p0,p0) == z
                ties += 1
    # At equality these two candidates are indistinguishable at one receipt.
    assert 0%10 == 10%10 and abs(5-0) == abs(5-10)
    return {"grid":tests, "phase_example":{"T":t,"q":q,"epsilon":str(eps),
            "sigma":str(sig), "words":26,"phase_cap":qbits,
            "exact_T_cap":tbits,"full_cap":p*p},
            "strict_lifts": ties, "two_frame_cases":strip_counts(),
            "three_ticks":bands()}


if __name__ == "__main__":
    print(json.dumps(checks(), indent=2, sort_keys=True))
