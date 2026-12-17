"""Single-register interface witnesses, cut profiles, and a direct noisy replay.

These routines simulate finite combinational transition maps. The Python
interpreter's working memory is not itself the resource being measured.
"""
from collections import defaultdict
from fractions import Fraction as F
from math import comb
import json

from census import shells, bounds, retention


def alphabet(n, w, a):
    assert 0 <= a < w <= n
    for i in range(w):
        yield "X", i
    for j in range(n):
        yield "Y", (a+j) % n
        if j < n-w:
            yield "X", w+j


def sign(bit):
    return 1 - 2*bit


def oracle(x, y, u, q):
    return u ^ ((x & y).bit_count() & 1) ^ (q & x.bit_count())


class Ball:
    """Bijection between Hamming ball words and integer registers."""
    def __init__(self, m, radius):
        assert 0 <= radius <= m
        self.m, self.r = m, radius
        counts = [0]
        for t in range(radius+1):
            counts.append(counts[-1] + comb(m, t))
        self.prefix, self.size = tuple(counts), counts[-1]

    def rank(self, word):
        t = word.bit_count()
        assert 0 <= word < 1 << self.m and t <= self.r
        rank = self.prefix[t]
        while word:
            i = word.bit_length()-1
            rank += comb(i, t)
            t -= 1
            word ^= 1 << i
        assert rank < self.size
        return rank

    def unrank(self, k):
        assert 0 <= k < self.size
        t = 0
        while k >= self.prefix[t+1]:
            t += 1
        out, k, hi = 0, k-self.prefix[t], self.m
        while t:
            lo = t-1
            while hi-lo > 1:
                mid = (hi+lo)//2
                if comb(mid, t) <= k:
                    lo = mid
                else:
                    hi = mid
            out |= 1 << lo
            k -= comb(lo, t)
            t -= 1
            hi = lo
        assert not k
        return out


class Controller:
    """Only the label is carried between ticks. The clock supplies (kind, i)."""
    def __init__(self, w, a, ra, rb):
        self.fixed, self.moving = Ball(a, ra), Ball(w-a, rb)
        self.M = 4*self.fixed.size*self.moving.size+1

    def tick(self, label, kind, i, bit):
        assert 0 <= label < self.M and bit in (0, 1)
        if not label:
            return 0
        pair, dp = divmod(label-1, 4)
        ra, rb = divmod(pair, self.moving.size)
        a = self.fixed.m
        if kind == "X":
            if i < a:
                v = self.fixed.unrank(ra) | (bit << i)
                if v.bit_count() > self.fixed.r:
                    return 0
                ra = self.fixed.rank(v)
            else:
                pos = min(i-a, self.moving.m-1)
                v = self.moving.unrank(rb) | (bit << pos)
                if v.bit_count() > self.moving.r:
                    return 0
                rb = self.moving.rank(v)
        elif kind == "Y":
            if i < a:
                x = (self.fixed.unrank(ra) >> i) & 1
            else:
                v = self.moving.unrank(rb)
                x = v & 1
                rb = self.moving.rank(v >> 1)
            dp ^= ((x & bit) << 1) | x
        else:
            assert kind == "anchor"
            dp ^= bit << 1
        return 1 + 4*(ra*self.moving.size + rb) + dp

    @staticmethod
    def emit(label, q):
        if not label:
            return 0
        d, p = divmod((label-1) % 4, 2)
        return d ^ (p & q)


def scan(ctl, clock, get):
    label = 1
    for kind, i in clock:
        label = ctl.tick(label, kind, i, get(kind, i))
    return label


def powerset_test():
    counts = dict(words_checked=0, cases=0, records=0, answers=0, overflow_records=0)
    for n in range(1, 10):
        for r in range(n+1):
            B = Ball(n, r)
            for i in range(B.size):
                assert B.rank(B.unrank(i)) == i
                counts["words_checked"] += 1
    for n in range(1, 6):
        for w in range(1, n+1):
            for a in range(w):
                b = w-a
                clock = list(alphabet(n, w, a))
                for ra in range(a+1):
                    for rb in range(b+1):
                        counts["cases"] += 1
                        ctl = Controller(w, a, ra, rb)
                        kept = 0
                        for x in range(2**n):
                            accept = ((x % (2**a)).bit_count() <= ra and
                                      all(((x >> j) % (2**b)).bit_count() <= rb
                                          for j in range(a, n-b+1)))
                            kept += int(accept) * 15**(n-x.bit_count())
                            for y in range(2**n):
                                label = scan(ctl, clock, lambda k, i: ((x if k == "X" else y) >> i) & 1)
                                assert bool(label) == accept
                                counts["records"] += 1
                                counts["overflow_records"] += int(not accept)
                                gain = [0, 0]
                                for u in (0, 1):
                                    last = ctl.tick(label, "anchor", 0, u)
                                    for q in (0, 1):
                                        counts["answers"] += 1
                                        answer = ctl.emit(last, q)
                                        assert answer == (oracle(x, y, u, q) if accept else 0)
                                        gain[q] += sign(answer ^ oracle(x, y, u, q))
                                assert gain == [2*accept, 2*accept]
                        fa, fb = shells(a)[ra][2], shells(b)[rb][2]
                        assert F(kept, 16**n) >= retention(fa, fb, n, w)
                        if rb == b:
                            assert F(kept, 16**n) == fa
    return counts


def full_scale():
    n, w = 65536, 64
    out = []
    for a in (0, 32, 63):
        cert = bounds(a)["code"]
        ctl = Controller(w, a, cert["pin_radius"], cert["moving_radius"])
        assert ctl.M == cert["labels"]
        for forced in (False, True):
            if forced:
                xs = {i for i in range(w)}
            else:
                xs = set(range(1, n-97, 97))  # first and moving blocks contain <=1 one
            ys = {i for i in range(n) if (i*i+3*i+11) % 37 < 15}
            label = scan(ctl, alphabet(n, w, a), lambda k, i: int(i in (xs if k == "X" else ys)))
            assert bool(label) == (not forced)
            answers = []
            for u in (0, 1):
                end = ctl.tick(label, "anchor", 0, u)
                for q in (0, 1):
                    v = ctl.emit(end, q)
                    assert v == (0 if forced else u ^ (len(xs & ys) & 1) ^ (q & len(xs)))
                    answers.append(v)
            out.append(dict(a=a, forced_overflow=forced, state_alphabet=ctl.M,
                            ticks_before_query=2*n+1, answers=answers))
    return out


def profile(n, w, a):
    # Coefficients in the exact raw-past law. Old-bit weights are (15n,n+2),
    # fresh observations have weights (1,1), so the common denominator for
    # each cut is independent of a. Retain closed weight for the noisy edge.
    dp = {(0, 0, 0, 0): 1}
    active = []
    closed = 0
    old = 0
    for kind, i in alphabet(n, w, a):
        new = defaultdict(int)
        if kind == "X":
            for (D, P, t, v), c in dp.items():
                new[D, P, t, v] += c*(15*n)
                new[D, P, t, v | 1 << len(active)] += c*(n+2)
            active.append(i)
            old += 1
        else:
            j = active.index(i)
            del active[j]
            closed += 1
            for (D, P, t, v), c in dp.items():
                x = (v >> j) & 1
                trimmed = (v % (1 << j)) | ((v >> (j+1)) << j)
                for y in (0, 1):
                    new[D ^ (x & y), P ^ x, t+x, trimmed] += c
        dp = dict(new)
        classes = len({(D, P, v) for D, P, t, v in dp})
        assert classes == [1, 3, 4][min(closed, 2)] * (1 << len(active))
        assert sum(dp.values()) == (16*n+2)**old * (2**closed)
        yield classes, dp


def check_profiles():
    calendars = cuts = peaks = 0
    for n in range(1, 10):
        for w in range(1, n+1):
            ref = list(profile(n, w, 0))
            for a in range(w):
                got = list(profile(n, w, a))
                assert got == ref
                calendars += 1
                cuts += len(got)
                if n >= w+2:
                    assert max(c for c, _ in got) == 2**(w+2)
                    peaks += 1
    return dict(calendars=calendars, raw_profile_cuts=cuts, exact_eligible_peaks=peaks)


def noisy():
    # Direct sum over latent histories, with both levels of noise.
    comparisons = summands = 0
    for n in range(1, 5):
        raw, d = F(n+2, 16*n+2), F(1, n+2)
        zeta = 1 - 2*raw*d
        d0 = (1-F(4, 5)/zeta**n)/2
        assert 0 < d < F(1, 2) and 0 < d0 < F(1, 2)
        assert raw*(1-2*d)/zeta == F(1, 16)
        for x in range(1 << n):
            rawmass = raw**x.bit_count() * (1-raw)**(n-x.bit_count())
            tilt = F(15**(n-x.bit_count()), 16**n)
            for y in range(1 << n):
                for u in (0, 1):
                    for q in (0, 1):
                        joint = 0
                        for z in range(1 << n):
                            t = (z ^ y).bit_count()
                            for v in (0, 1):
                                joint += (sign(oracle(x, z, v, q)) * (d0 if v != u else 1-d0)
                                          * d**t * (1-d)**(n-t) * rawmass / 2**(n+1))
                                summands += 1
                        assert joint == F(4, 5)*tilt*sign(oracle(x, y, u, q))/2**(n+1)
                        comparisons += 1
    return dict(latent_signed_summands=summands, signed_joint_masses=comparisons)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    print(json.dumps(dict(exhaustive=powerset_test(), profiles=check_profiles(),
                          noisy=noisy(), long_traces=full_scale()), indent=2, sort_keys=True))
