"""Integer/rational bounds. Display decimals use integer truncation only."""
from fractions import Fraction as F
from functools import lru_cache
from math import comb
import json

P, RHO, ETA = F(1, 16), F(4, 5), F(9, 10)
N, W = 65536, 64


def show(r, digits=12):
    t = (10**digits * r.numerator) // r.denominator
    return f"{t // 10**digits}.{t % 10**digits:0{digits}d}"


def bits(M):
    assert M > 0
    return (M - 1).bit_length()


@lru_cache(None)
def shells(m):
    # (Hamming radius, number of words, cumulative probability)
    out = []
    count = mass = 0
    for i in range(m + 1):
        count += comb(m, i)
        mass += comb(m, i) * 15 ** (m - i)
        out.append((i, count, F(mass, 16 ** m)))
    assert out[-1] == (m, 2 ** m, 1)
    return tuple(out)


def cap(m, K):
    used = mass = 0
    for i in range(m + 1):
        take = min(comb(m, i), K - used)
        used += take
        mass += take * 15 ** (m - i)
        if K == used:
            break
    return F(mass, 16 ** m)


def decay(x, k):
    """The exact rational upper 1/(1+k(1-x)) to x^k, no giant powers."""
    assert 0 <= x <= 1 and k >= 0
    return 1 / (1 + k * (1 - x))


def retention(A, B, n=N, w=W):
    return A * max(F(0), 1 - (n-w+1) * (1 - B))


def bounds(a, n=N, w=W):
    b = w-a
    L = ((n-a)//b + 1)//2
    k = (L+1)//2
    # Whole-shell certificates only; these ranges do not assert exact optima.
    upper = min((4*A*B+1, i, j, g)
                for i, A, t in shells(a)
                for j, B, u in shells(b)
                if (g := retention(t, u, n, w)) >= ETA)
    lower = [(0, "trivial", None, None, None, F(0))]
    for c in (F(1, 4), F(1, 2), F(2, 3), F(3, 4), F(4, 5)):
        for i, A, t in shells(w):
            z = c + (1-c) * t
            if z < ETA:
                lower.append((int(c*c*A), "peak", str(c), i, None, z))
        for i, A, t in shells(a):
            if c + (1-c) * t >= ETA:
                continue
            for j, B, u in shells(b):
                f = decay(u, k)
                z = c + (1-c) * (f + (1-f)*t)
                if z < ETA:
                    lower.append((int(c*c*A*(B+1)/2), "mixed", str(c), i, j, z))
    # Scalar test, retaining a possibly partial shell, irrespective of a.
    lo, hi = 0, 2**b
    while lo + 1 < hi:
        mid = (lo + hi)//2
        if decay((1 + cap(b, mid))/2, L) < ETA:
            lo = mid
        else:
            hi = mid
    if lo:
        lower.append((lo, "scalar", None, None, None, decay((1 + cap(b, lo))/2, L)))
    cut, method, c, i, j, bound = max(lower, key=lambda x: x[0])
    labels, ra, rb, kept = upper
    assert bound < ETA <= kept and cut < labels
    return dict(a=a, b=b, blocks=L, bits_min_at_least=bits(cut+1), bits_min_at_most=bits(labels),
                converse=dict(method=method, kappa=c, first_radius=i, moving_radius=j,
                              forbidden_through=cut, gain_at_most=str(bound)),
                code=dict(pin_radius=ra, moving_radius=rb, labels=labels, gain_at_least=str(kept)),
                lower_certificate_gain_decimal_floor=show(bound),
                upper_construction_gain_decimal_floor=show(kept))


def numerical():
    M = 2**40
    levels = [15**(64-i) for i in range(65)]
    cut = 15**52
    dual = F(sum(comb(64, i) * max(0, c - cut)
                 for i, c in enumerate(levels)) + M * cut, 16**64)
    assert dual == cap(64, M) <= F(1999, 2000)
    # Independent checks of actual integer power and analytic relaxation.
    assert ((1+dual)/2)**512 <= F(3999, 4000)**512 <= decay(F(3999, 4000), 512) <= F(8, 9)
    assert (1 - RHO * F(8, 9))/2 == F(13, 90) > F(7, 50)
    _, A, t = shells(63)[6]
    _, B, u = shells(64)[15]
    assert A == 75611761 and 8*A+1 == 604894089 and bits(8*A+1) == 30
    assert t > ETA and (1-RHO*t)/2 < F(7, 50)
    assert 4*B+1 == 898894054310117 and bits(4*B+1) == 50 and retention(1, u) >= ETA
    assert (1-RHO*ETA)/2 == F(7, 50)
    table = [bounds(a) for a in (0, 8, 16, 24, 32, 40, 48, 56, 63)]
    assert table[0]["bits_min_at_least"] >= 41 and table[-1]["bits_min_at_most"] <= 30
    return dict(n=N, w=W, p_tilt=str(P), rho=str(RHO), eta=str(ETA), oracle_error="1/10",
                target_error="7/50", bayes_floor_bits=W+2, static_sufficient_bits=30,
                pin=dict(labels=8*A+1, gain=str(t), error=str((1-RHO*t)/2),
                         error_decimal_floor=show((1-RHO*t)/2)),
                fifo=dict(top_2pow40_mass=str(dual), tail_decimal_floor=show(1-dual),
                          forbidden_bits_through=40, error_lower_40_bits="13/90",
                          code_radius=15, labels=4*B+1,
                          code_gain_lower=str(retention(1, u)),
                          code_gain_decimal_floor=show(retention(1, u))),
                cyclic_bounds=table)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    print(json.dumps(numerical(), indent=2, sort_keys=True))
