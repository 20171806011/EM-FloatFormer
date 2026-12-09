"""Exact rational tests of alias bands, delay design, and posterior decoding."""
from fractions import Fraction as Q
from itertools import product
from math import ceil, cos, floor, pi, sin
import struct


def finite_bands(d1, d2, I1, I2, prior, ratio=None):
    """(closed interval, integer lifts) for exact principal residues, positive Hz."""
    assert 0 <= d1 < 1 and 0 <= d2 < 1 and prior[0] > 0
    assert 0 < I1[0] <= I1[1] and 0 < I2[0] <= I2[1]
    assert ratio is None or 0 < ratio[0] <= ratio[1]
    for k1, k2 in product(range(1 + floor(prior[1] / I1[0])),
                          range(1 + floor(prior[1] / I2[0]))):
        a, b = d1 + k1, d2 + k2
        if a <= 0 or b <= 0 or (ratio and not ratio[0] <= a / b <= ratio[1]):
            continue
        left = max(prior[0], a * I1[0], b * I2[0])
        right = min(prior[1], a * I1[1], b * I2[1])
        if left <= right:
            yield left, right, k1, k2


def norm(x):
    return abs(x - round(x))


def margin(g, W, D):
    lo, hi = g*D, W*D
    if ceil(lo) <= floor(hi):
        return Q(0)
    return min(lo-floor(lo), ceil(hi)-hi)


def optimum(g, W, T):
    D = min(T, Q(1)/(g+W))
    return D, g*D


def sublevels(kmax, a, b, eta, open_lo):
    """Open/closed bounds on D for all differences in [a,b] or (a,b]."""
    for k in range(kmax+1):
        if a == 0:
            if k != 0 or eta != 0:
                continue
            lo, left_strict = Q(0), False
        else:
            lo, left_strict = (k+2*eta)/a, not open_lo
        hi = (k+1-2*eta)/b
        yield lo, left_strict, hi, True


def lag_windows(g, W, w, eps, eta, T):
    """(lower, strict_lower, upper, strict_upper) exact feasible D pieces."""
    assert 0 <= eps and 2*eps < g <= W and 0 <= eta and 0 <= T
    if eta >= Q(1,4):
        return []
    across = list(sublevels(floor(g*T), g, W, eta, False))
    within = [(Q(0), False, T, False)] if w <= 2*eps else list(
        sublevels(floor(2*eps*T), 2*eps, w, eta, True))
    result = []
    for (a, a_s, b, b_s), (c, c_s, d, d_s) in product(across, within):
        l, u = max(a,c), min(b,d,T)
        ls, us = (l == a and a_s) or (l == c and c_s), (u == b and b_s) or (u == d and d_s)
        if l < u or (l == u and not (ls or us)):
            result.append((l,ls,u,us))
    return result


def contains(D, intervals):
    return any((lo < D or (lo == D and not ls)) and
               (D < hi or (D == hi and not us)) for lo,ls,hi,us in intervals)


def oracle_has_bad_pair(D, g, W, w, eps, eta):
    # Independent: test intersection with each closed colliding-difference arc.
    if D == 0:
        return True
    differences = [(g,W,False)] + ([(2*eps,w,True)] if 2*eps < w else [])
    for a,b,opened in differences:
        for k in range(floor(a*D-2*eta)-1, ceil(b*D+2*eta)+2):
            lo, hi = max(a*D,k-2*eta), min(b*D,k+2*eta)
            if lo < hi or (lo == hi and not (opened and lo == a*D)):
                return True
    return False


def posterior(y, D, eta, bands):
    """Exact decoder's feasible Hz set; D must be strictly positive."""
    assert 0 < D and 0 <= eta < Q(1,2)
    y %= 1
    for a,b in bands:
        for k in range(ceil(D*a-y-eta), floor(D*b-y+eta)+1):
            lo,hi = max(a,(y+k-eta)/D), min(b,(y+k+eta)/D)
            if lo <= hi:
                yield lo,hi


def sample_phase(f, F, start, reset, n):
    return (f*(start+n/F)+reset)%1


def tape(f, rates, t, p, N=16):
    # Each receiver's independent reset is chosen to match its phase at n=0.
    return tuple(sample_phase(f, F, t0, p0-f*t0, Q(n))
                 for F,t0,p0 in zip(rates,t,p) for n in range(N))


def iqbytes(a):
    # Canonicalize in exact turns before generating complex I/Q bytes.
    return b"".join(struct.pack(">dd",cos(2*pi*float(x)),sin(2*pi*float(x))) for x in a)


def direct_breakpoints(g,W,T):
    """All affine-cell endpoints or ties (a second optimizer)."""
    s = {Q(0),T}
    for k in range(ceil(W*T)+2):
        s.update((Q(k)/g,Q(k)/W,Q(2*k+1)/(g+W)))
    return [d for d in s if 0 <= d <= T]


def main():
    I1, I2 = (Q(1000),Q(1040)), (Q(1490),Q(1570))
    prior, rho = (Q(100),Q(4000)), Q(3,2)
    d1,d2 = Q(1,4),Q(1,6)
    bands = [(a,b) for a,b,k,l in finite_bands(d1,d2,I1,I2,prior,(rho,rho))]
    assert bands == [(Q(250),Q(260)),(Q(3250),Q(3380))]
    assert [(a,b) for a,b,_,_ in finite_bands(d1,d2,I1,I2,prior)] == bands
    t,p = (Q(1,1800),Q(8,1999)),(Q(13,1000),Q(49,1500))
    f, F1 = Q(250), Q(1000)
    a = tape(f,(F1,rho*F1),t,p)
    assert len(a) == 32
    assert iqbytes(a) == iqbytes(tape(Q(3250),(F1,rho*F1),t,p))
    assert iqbytes(a) == iqbytes(tape(Q(260),(Q(1040),Q(1560)),t,p))
    T, eta, eps = Q(1,500),Q(1,50),Q(20)
    g, W, w = Q(2990),Q(3130),Q(130)
    D_star,opt = optimum(g,W,T)
    D_fine = Q(9,8000)
    assert D_star == Q(1,6120) and opt == Q(299,612) == margin(g,W,D_star)
    fine = lag_windows(g,W,w,eps,eta,T)
    assert not contains(D_star,fine) and contains(D_fine,fine)
    # Actual co-report witnesses: at boundary for band assignment and at D*
    # for the finer Hz task. The observed phase at the exact circular midpoint.
    eta_equal = opt/2
    y_equal = ((bands[0][1]+bands[1][0])/2*D_star)%1
    equal_set = list(posterior(y_equal,D_star,eta_equal,bands))
    assert any(a <= 260 <= b for a,b in equal_set)
    assert any(a <= 3250 <= b for a,b in equal_set)
    y_star = ((Q(3250)+Q(3380))/2*D_star)%1
    assert list(posterior(y_star,D_star,eta,bands)) == [(Q(3250),Q(3380))]
    for y in [Q(k,1000) for k in range(1000)]:
        P = list(posterior(y,D_fine,eta,bands))
        if P:
            assert max(b for _,b in P)-min(a for a,_ in P)<=2*eps

    # Verify finite lift inference on complete rational source menus.
    lift_cases = 0
    grid1,grid2 = (Q(4),Q(8)),(Q(6),Q(12))
    freq = (Q(1,2),Q(20))
    for f,F1,F2 in product((Q(k,2) for k in range(1,41)),
                           range(4,9),range(6,13)):
        F1,F2 = Q(F1),Q(F2)
        r1,r2 = (f/F1)%1,(f/F2)%1
        rel = F2/F1
        panels = list(finite_bands(r1,r2,grid1,grid2,freq,(rel,rel)))
        assert any(l <= f <= u for l,u,_,_ in panels)
        for l,u,k1,k2 in panels:
            for G in (l,(l+u)/2,u):
                rate1,rate2 = G/(r1+k1),G/(r2+k2)
                assert grid1[0]<=rate1<=grid1[1] and grid2[0]<=rate2<=grid2[1]
                assert rel == rate2/rate1 and (G/rate1)%1==r1 and (G/rate2)%1==r2
        lift_cases += 1

    opt_panels, lag_tests = 0,0
    for g_i,W_i,j in product(range(1,9),range(1,13),range(13)):
        if W_i < g_i: continue
        g_i,W_i,T_i = Q(g_i),Q(W_i),Q(j,13)
        a,b = optimum(g_i,W_i,T_i)
        assert margin(g_i,W_i,a)==b==max(margin(g_i,W_i,d)
                                       for d in direct_breakpoints(g_i,W_i,T_i))
        opt_panels += 1
    T_i = Q(3,4)
    for g_i,W_i,w_i,e_i,h_i in product(range(1,6),range(1,8),range(6),range(3),range(5)):
        g_i,W_i,w_i,eps_i,eta_i = Q(g_i),Q(W_i),Q(w_i),Q(e_i,3),Q(h_i,16)
        if W_i<g_i or 2*eps_i>=g_i: continue
        wins = lag_windows(g_i,W_i,w_i,eps_i,eta_i,T_i)
        points = {Q(j,32) for j in range(25)}
        for k in range(9):
            for a_i,b_i,opened in [(g_i,W_i,False),(2*eps_i,w_i,True)]:
                if a_i: points.add((k+2*eta_i)/a_i)
                if b_i: points.add((k+1-2*eta_i)/b_i)
        ordered = sorted(d for d in points if 0<=d<=T_i)
        for d in ordered+[(a+b)/2 for a,b in zip(ordered,ordered[1:])]:
            assert contains(d,wins)==(not oracle_has_bad_pair(d,g_i,W_i,w_i,eps_i,eta_i))
            lag_tests += 1

    point_checks = 0
    for m,j in product(range(2,12),range(101)):
        b = Q(j,100)
        assert min(norm(k*b) for k in range(1,m))<=Q(1,m)
        assert min(norm(Q(k,m)) for k in range(1,m))==Q(1,m)
        point_checks += 1

    print("Locked rational two-clock fixture: same analytic I/Q tapes (16+16 samples),")
    print("with both an independent scale counterpart and an absolute-clock alias counterpart.")
    print(f"Compatible Hz bands: {bands[0][0]}..{bands[0][1]}, {bands[1][0]}..{bands[1][1]}")
    print(f"Max-margin lag {D_star} s; margin {opt} turns; equality noise {eta_equal} turns fails.")
    print(f"At phase error {eta} turns, this lag leaves an entire 130-Hz band possible for one report.")
    print(f"Lag {D_fine} s enables uniformly +/-{eps} Hz; 1000 sample reports independently checked.")
    print(f"Exact lift panels: {lift_cases}; delay optimizer panels: {opt_panels};")
    print(f"exact latency-window/control comparisons (includes equality endpoints): {lag_tests};")
    print(f"finite equally spaced alias margin checks: {point_checks}.")
    print("All CPU/analytic or integer checks; no RF collection, calibration attestation, or host run.")


if __name__ == "__main__":
    main()
