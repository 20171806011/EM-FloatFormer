"""Independent rational checks; no external files, hidden data, training or GPU."""
from fractions import Fraction as F
from math import floor, gcd, lcm
from itertools import combinations, product
from tail import Law, profile, pair, shared_input, intervals, witness
import sys

if not __debug__:
    raise RuntimeError("Run without -O")


def canonical(values):
    d = lcm(*(x.denominator for x in values))
    v = [int(x*d) for x in values]
    c = gcd(*v) or 1
    return tuple(x//c for x in v)


def fm(p, x, y):
    """Oracle: eliminate delta=b1-b2, g1, g2 by Fourier-Motzkin.

    Input is a system of raw observation overlap inequalities, not caps.
    Use homogeneous integer operations; a row (a,b,c,r) means aδ+b g1+c g2 ≤ r.
    """
    cuts = {(0, -1, 0, -p.G), (0, 1, 0, p.G+p.V),
            (0, 0, -1, -p.G), (0, 0, 1, p.G+p.V)}
    def add(u, v, rad):
        cuts.add((1, u, -v, rad))
        cuts.add((-1, -u, v, rad))
    add(0, 0, p.W)
    add(0, 0, 2*p.zero)
    add(1, 1, 2*p.full)
    for u, v in zip(x, y, strict=True):
        add(u, v, 2*p.eps)
    cuts = set(map(canonical, cuts))
    for _ in range(3):
        pos, neg, out = [], [], set()
        for r in cuts:
            if r[0] > 0:
                pos.append(r)
            elif r[0] < 0:
                neg.append(r)
            else:
                out.add(r[1:])
        for hi, lo in product(pos, neg):
            a = tuple(hi[0]*l - lo[0]*h for h, l in zip(hi[1:], lo[1:]))
            if not any(a[:-1]):
                if a[-1] < 0:
                    return False
                continue
            d = gcd(*a) or 1
            out.add(tuple(t//d for t in a))
        cuts = out
    return all(r[0] >= 0 for r in cuts)


def verify_fit(p, t, obs, fit):
    g, b = fit
    z, a, h = obs
    assert p.G <= g <= p.G+p.V and p.beta <= b <= p.beta+p.W
    assert abs(a-b) <= p.zero and abs(h-b-g) <= p.full
    assert all(abs(y-b-g*x) <= p.eps for x, y in zip(t, z, strict=True))


def certify(p, s, obs):
    ranges = intervals(p, s, *obs)
    assert all(a <= b for a, b in ranges)
    assert all(x[1]+1 < y[0] for x, y in zip(ranges, ranges[1:]))
    found = {e for a, b in ranges for e in range(a, b+1)}
    projected = set()
    for e in range(floor(s)+1, p.R*len(obs[0])+1):
        fit = witness(p, s, e, *obs)
        if fit is not None:
            projected.add(e)
            verify_fit(p, profile(p, s, e, len(obs[0])), obs, fit)
    assert found == projected, (p, s, obs, found, projected)
    return found


def laws(R):
    t = F(1, 4*R)
    # (floor, gain width, pedestal width, data radius, zero radius, full radius)
    return [Law(R, g, v, F(-3, 17), w, e, a, h) for g, v, w, e, a, h in [
        (1, 0, 0, 2*t, 0, 0), (1, 0, 0, 2*t-t/20, 0, 0),
        (1, 0, 3*t, t, t, t), (1, 0, 3*t, t-t/20, t-t/20, t-t/20),
        (F(2, 3), F(1, 8), F(2, 5), t, t, t/3),
        (F(2, 3), F(1, 8), F(2, 5), t, t/3, t),
        (1, F(1, 2), F(1, 3), F(1, 4), F(1, 4), F(1, 4)),
        (1, F(1, 2), F(1, 3), F(1, 3), F(1, 4), F(1, 4)),
        (1, 1, 1, F(3, 10), F(3, 10), 0),
        (1, 1, 1, F(3, 10), 0, F(3, 10)),
        (F(6, 5), t, t/2, 3*t, t, 2*t),
        (F(7, 8), t, t/3, 2*t, 2*t, 0),
        (1, 0, 0, 0, 0, 0),
        (F(9, 7), F(1, 7), 0, F(1, 9), 0, F(1, 11))]]


def grids():
    checks = pairs = shared = broad = frac = obs_count = fits = tight_partial = 0
    for R in [2, 3, 5, 7]:
        starts = list(range(R)) + [F(1, 2), F(2*R-1, 2), F(R, 4), F(R, 3)]
        for s in sorted(set(starts)):
            profiles = {e: profile(Law(R, 1, 0, 0, 0, 0, 0, 0), s, e, 3)
                        for e in range(floor(s)+1, 3*R+1)}
            for p in laws(R):
                checks += 1
                frac += (F(s).denominator > 1)
                span = 0
                exemplar = None
                for e, f in combinations(profiles, 2):
                    x, y = profiles[e], profiles[f]
                    raw = fm(p, x, y)
                    assert raw == pair(p, x, y), (p, s, e, f)
                    pairs += 1
                    if raw:
                        shared += 1
                        if f-e > span:
                            span = f-e
                            exemplar = (e, f)
                assert p.diameter(s, 3) == span, (p, s, span)
                assert (span == 0) == (p.G > p.price())
                assert (span == 3*R-floor(s)-1) == (p.G <= 2*p.eps+min(p.caps()))
                broad += (p.G <= 2*p.eps+min(p.caps()))
                tight_partial += (span > p.diameter(0, 3))
                if exemplar:
                    e, f = exemplar
                    obs = shared_input(p, profiles[e], profiles[f])
                    actual = certify(p, s, obs)
                    assert e in actual and f in actual and max(actual)-min(actual) == span
                    obs_count += 1
                    fits += len(profiles)
                g, b = p.G + p.V/3, p.beta + p.W/2
                target = sorted(profiles)[len(profiles)//2]
                noisy = tuple(b+g*x+(-1)**j*p.eps for j, x in enumerate(profiles[target]))
                for o in [(noisy, b+p.zero, b+g-p.full),
                          (noisy, b+p.zero+p.W+1, b+g-p.full)]:
                    actual = certify(p, s, o)
                    assert (target in actual if o[1] == b+p.zero else not actual)
                    obs_count += 1
                    fits += len(profiles)
    assert broad and tight_partial and frac
    print("models x starts", checks, "including noninteger starts", frac)
    print("pair comparisons against 3-variable elimination", pairs, "overlapping", shared)
    print("diameters and price", checks, "broad", broad, "truncated row strictly larger", tight_partial)
    print("vertex-vs-strip inversions", obs_count, "endpoint tests", fits)


def large():
    R = 128
    # Unit gain; boundary z at row 1. Shared offset covers the two extreme fits.
    p = Law(R, 1, 0, F(-1,512), F(1,256), F(1,512), F(1,512), F(1,512))
    obs = ((F(255,256), F(1,256)) + (0,)*62, 0, 1)
    assert intervals(p, 0, *obs) == ((127,127), (129,129))
    for e, b in [(127, F(1,512)), (129, F(-1,512))]:
        assert witness(p, 0, e, *obs) == (1,b)
    assert witness(p, 0, 128, *obs) is None
    assert p.price() == 1 and p.diameter(0, 64) == 2
    print("64 x 128: at epsilon=1/512, same data feasible ends", intervals(p, 0, *obs))
    # A noiseless full reference and loose zero reference: partial row can dominate.
    a = Law(R, 1, 1, 0, 1, F(3,10), F(3,10), 0)
    print("asymmetric example: spans for start 0, 32, 63+1/2:", *(
        a.diameter(s, 64) for s in [0, 32, F(127,2)]))
    assert a.diameter(32, 64) > a.diameter(0, 64)
    cnt = 0
    for s in list(range(R)) + [F(1,2), F(73,5), F(255,2)]:
        for law in laws(R):
            span = law.diameter(s, 64)
            if law.G <= 2*law.eps+min(law.caps()):
                e, f = floor(s)+1, 8192
            else:
                # Derive crossing placements independently by scanning per-row raw inequalities.
                maxima = []
                for edge in [R, 2*R]:
                    left = max(d for d in range(R) if edge-d > s and
                               pair(law, profile(law,s,edge-d,3), profile(law,s,edge,3)))
                    right = max(d for d in range(R) if
                                pair(law, profile(law,s,edge,3), profile(law,s,edge+d,3)))
                    maxima.append((left+right, edge-left, edge+right))
                _, e, f = max(maxima)
            assert f-e == span
            x, y = profile(law,s,e,64), profile(law,s,f,64)
            assert fm(law,x,y)
            if s in (0, 32, F(1,2)):
                obs2 = shared_input(law,x,y)
                answer = intervals(law,s,*obs2)
                assert (answer[0][0], answer[-1][1]) == (e,f)
            cnt += 1
    print("64 x 128: attaining pairs including 128 start phases and three fractional starts", cnt)


if __name__ == "__main__":
    grids()
    large()
    print("PASS")
