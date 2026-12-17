"""Finite-seed controller for the exact rotation, with explicit charged phase.

The caller may supply the next independent pair of coins, or one read-only
seed.  The autonomous APIs charge three fields. A public-clock write takes
an explicit layer number and carries only two residues.  All arithmetic in this
implementation uses integers and fractions.  The theorem allows real inputs.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from math import isqrt, lcm


def floor_surd(x: Q, y: Q, T: int) -> int:
    """Floor(x + y sqrt(T)), including rational equality and negative y."""
    d = lcm(x.denominator, y.denominator)
    a, b = int(x * d), int(y * d)
    k = isqrt(b * b * T)
    if b < 0:
        k = -k - int(k * k != b * b * T)
    return (a + k) // d


@dataclass(frozen=True)
class PublicLabel:
    x: int = 0
    y: int = 0


@dataclass(frozen=True)
class Physical:
    phase: int = 0
    x: int = 0
    y: int = 0


@dataclass(frozen=True)
class Machine:
    T: int

    def __post_init__(self):
        assert self.T > 0
        t = self.T
        object.__setattr__(self, "h", Q(1, 10 * t * t))
        object.__setattr__(self, "P", isqrt(400 * t * (t + 1)**2) + 1)
        a, b, d = 1, 0, 1
        cols = []
        for _ in range(t):
            cols.append((Q(a, d), Q(b, d)))
            a, b, d = 3*a - 4*b, 4*a + 3*b, 5*d
        object.__setattr__(self, "cols", tuple(reversed(cols)))

    def public_fresh(self, date: int, s: PublicLabel, u: Q, coins: tuple[int, int]) -> PublicLabel:
        """date=0,...,T-1 comes from the public layer and is discarded."""
        assert 0 <= date < self.T
        nxt = self.fresh(Physical(date, s.x, s.y), u, coins)
        return PublicLabel(nxt.x, nxt.y)

    def public_seeded(self, date: int, s: PublicLabel, u: Q,
                      seed: tuple[tuple[int, int], ...]) -> PublicLabel:
        assert len(seed) == self.T and 0 <= date < self.T
        return self.public_fresh(date, s, u, seed[date])

    def fresh(self, s: Physical, u: Q, coins: tuple[int, int]) -> Physical:
        """One stationary write. No caller-supplied time or stop flag."""
        assert 0 <= u <= 1
        assert 0 <= s.phase < self.T and 0 <= s.x < self.P and 0 <= s.y < self.P
        assert all(0 <= coin < self.T for coin in coins)
        a, b = self.cols[s.phase]
        def step(c, r, coin):
            v = 10 * self.T * c * u
            base = v.numerator // v.denominator
            return (r + base + int(coin < ((v - base) * self.T // 1))) % self.P
        return Physical((s.phase + 1) % self.T, step(a, s.x, coins[0]),
                        step(b, s.y, coins[1]))

    def seeded(self, s: Physical, u: Q, seed: tuple[tuple[int, int], ...]) -> Physical:
        assert len(seed) == self.T
        return self.fresh(s, u, seed[s.phase])

    def stop(self, s: Physical | PublicLabel, j: int, receipt: tuple[Q, Q]) -> Q:
        """One direct receipt r = receipt[0] + receipt[1] sqrt(T)."""
        assert j in (1, 2)
        z = s.x if j == 1 else s.y
        x, y = receipt
        k = floor_surd((x / self.h - z) / self.P + Q(1, 2),
                       y / (self.P * self.h), self.T)
        return self.h * (z + k * self.P)


def play(machine, word, seed):
    s = Physical()
    for token in word:
        s = machine.seeded(s, token, seed)
    return s
