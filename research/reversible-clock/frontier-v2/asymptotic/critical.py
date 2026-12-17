"""Critical-scale attaining paths and directed interval checks (integers throughout)."""
from fractions import Fraction as F
from math import isqrt
from bridge import replay


def layout(n, tail):
    if not 1 <= tail <= n:
        raise ValueError("tail must lie in [1,n]")
    block = isqrt(n)
    q, rem = divmod(n-tail, block)
    return [block]*q + ([rem] if rem else [])


def direct(offset, size):
    yield from range(offset+1, offset+size+1)
    yield from range(offset+size-1, offset, -1)


def actual(n, tail):
    blocks = layout(n, tail)
    pos = 0
    for size in blocks:
        yield from direct(pos, size)
        pos += size
    yield from direct(pos, tail)
    for size in reversed(blocks):
        pos -= size
        yield from direct(pos, size)


def profile(n, tail):
    blocks = layout(n, tail)
    # The full line never exceeds n occupied nodes.
    hist = [0]*n

    def add_direct(offset, size):
        hist[offset] += 1
        for j in range(1, size):
            hist[offset+j] += 2

    for j, size in enumerate(blocks):
        add_direct(j, size)
        add_direct(j+1, size)
    add_direct(len(blocks), tail)
    while hist[-1] == 0:
        hist.pop()
    return tuple(hist)


def priced_intervals(n, hist, s, scale=10**9):
    # g=G(sN)/N^(3/2), t=T(sN)/sqrt(N).
    g_lo = g_hi = t_lo = t_hi = 0
    for j, count in enumerate(hist):
        x = s + F(2*j+1, 2*n)
        root = isqrt(scale**2 * x.numerator // x.denominator)
        if root == 0:
            raise ValueError("increase the root scale for these parameters")
        g_lo += 2*count*root
        g_hi += 2*count*(root+1)
        t_lo += count*(scale**2 // (root+1))
        t_hi += count*((scale**2+root-1)//root)
    return tuple(F(i, n*scale) for i in (g_lo,g_hi,t_lo,t_hi))


def decimal_six(value):
    return f"{value//10**6}.{value%10**6:06d}"


def verify():
    for n in range(1, 42):
        for tail in range(1,n+1):
            assert replay(n, actual(n,tail)) == profile(n,tail)
    # Compare actual A and B histograms, then enclose both switch-window
    # endpoints divided by sqrt(N), at their respective exact price bounds.
    for n in (11, 28, 128, 512, 4096):
        a = [1] + [2]*(n-1)
        b = a.copy()
        b[1] += 2
        b[2] += 2
        b[-1] -= 2
        word = [1,2,1] + list(range(3,n+1)) + list(range(n-1,2,-1)) + [1,2,1]
        assert replay(n, word) == tuple(b[:-1])
        xplus = (F(n) - F(5,2))/3
        xminus = (F(n) - F(21,2))/3
        _,_,dl,du = priced_intervals(n,a,xplus/n)
        _,_,tl,tu = priced_intervals(n,b,xminus/n)
        assert du < tl
        assert (tu-dl)*n < 16
        if n >= 28:
            assert n*dl**2 > 144
        if n >= 512:
            assert F(23,10) < dl < tu < F(7,3)
    # Both price choices have rational square roots at the limiting endpoints.
    # Certified energy intervals apply to actual feasible clocks after scaling.
    for s, p, c, limit in [(F(1,4), F(3,4), F(4), F(7,3)),
                            (F(9,16), F(1), F(2), F(71,24))]:
        n = 128**2
        hist = profile(n, int(p*n))
        gl,gh,tl,th = priced_intervals(n,hist,s)
        lower = gl/2*(tl/c + c/th) - s*c
        upper = gh/2*(th/c + c/tl) - s*c
        assert limit-F(1,20) < lower < upper < limit+F(1,20)
        assert (upper-lower) < F(1,10**6)
        print(f"  critical N={n}, c={c}, peak={len(hist)}, L={sum(hist)}; "
              f"feasible E/N^(3/2) in [{decimal_six((10**6*lower).__floor__())}, "
              f"{decimal_six((10**6*upper).__ceil__())}], limit {limit}")
