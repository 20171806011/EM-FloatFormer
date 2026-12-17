"""Independent interval checks of packed bank tables, and finite lower witnesses."""
from fractions import Fraction as Q
from itertools import product, combinations
from hashlib import sha256
from bank_runtime import build, transcript
import wedge


def physical(g, m, x, hidden):
    q = (2+x[-1])/10
    rho = 8*q/(3*(1-q*q)) if hidden else Q(1)
    p = tuple(g[j]*x[j*m]/(len(g)+1) for j in range(len(g)))
    return wedge.chart(p), rho


def advance(x, a, m):
    bits = [(a // (2**i)) % 2 for i in range(len(x))]
    return tuple((x[j-j % m+(j+1) % m]+bits[j])/2
                 for j in range(len(x)-1))+((x[-1]+bits[-1])/2,)


def cells(g, m, k, hidden):
    counts = []
    for gain in g:
        den = 1
        while den < gain*2**k:
            den *= 2
        for i in range(m):
            counts.append(max(1, den//(2**i)))
    counts.append(2**(k*hidden))
    return tuple(counts)


def index(x, counts):
    return tuple(int(t*n) for t, n in zip(x, counts, strict=True))


def recover(center, m, steps):
    """Find a word reaching this point without using a controller transition."""
    digits = []
    for s in range(steps):
        a = 0
        for j, value in enumerate(center):
            bit = int(value*2**(s+1)) % 2
            slot = j-j % m+(j+s) % m if j < len(center)-1 else j
            a += bit*2**slot
        digits.append(a)
    return tuple(reversed(digits))


def certify(g, delay, k, hidden):
    m = delay+1
    tab = build(g, delay, k, hidden)
    counts = cells(g, m, k, hidden)
    alphabet = 1 << len(counts)
    start = (Q(),)*len(counts)
    assert len(tab.move) == tab.before
    states = {}
    centers = {}
    stop_names = {}
    tips = set()
    raw_count = 0
    endpoint_max = Q()
    for cell in product(*(range(n) for n in counts)):
        x = tuple(Q(2*c+1, 2*n) for c, n in zip(cell, counts, strict=True))
        word = recover(x, m, k+1)
        u, s = start, 0
        for a in word:
            u, s = advance(u, a, m), tab.move[s][a]
        assert u == x and index(u, counts) == cell and 0 <= s < tab.before
        assert s not in states.values()
        states[cell] = s
        centers[s] = x
        t, rho = physical(g, m, x, hidden)
        assert Q(1, 2) <= rho <= 1
        current = tuple(x[:-1:m])+(x[-1],)
        name = tab.hand[s]
        assert stop_names.setdefault(current, name) == name
        panels, reports = transcript(tab, s)
        for z, panel in panels.items():
            assert wedge.sq(panel) == 1
            for y in (-1, 1):
                u, w0 = reports[z, y]
                assert u == 8*z and w0*y > 0
                assert w0*w0 == 16+9*rho*rho
                assert wedge.scale(w0*y, panel) == (Q(4),)+wedge.scale(3*z*rho, t)
                tips.add(tab.save[name[z > 0]][y > 0])
        # Probe some long histories independently from latent signs, at a corner.
        if s in (0, 1, tab.before//2, tab.before-1):
            low = tuple(Q(i, n) for i, n in zip(cell, counts, strict=True))
            tw, rw = physical(g, m, low, hidden)
            nchan = 1+2*len(t)**2
            output = {i: (u, wedge.anchor(nchan, a)) for i, (u, a) in reports.items()}
            raw = wedge.run(wedge.poles(tw, rw), 1, panels, output)
            assert raw.extra == 9*wedge.dist(wedge.scale(rw, tw), wedge.scale(rho, t))
            assert raw.extra <= Q(12 if hidden else 9, 4**k)
            raw_count += 1
            endpoint_max = max(endpoint_max, raw.extra)
    assert len(states) == tab.before and len(stop_names) == tab.terminal
    assert len({j for pair in stop_names.values() for j in pair}) == len(tab.second)
    assert tips == set(range(len(tab.answer)))
    edges = 0
    for cell, s in states.items():
        lo = tuple(Q(i, n) for i, n in zip(cell, counts, strict=True))
        hi = tuple(Q(i+1, n) for i, n in zip(cell, counts, strict=True))
        for a in range(alphabet):
            u, v = advance(lo, a, m), advance(hi, a, m)
            target = index(u, counts)
            # All shifts are increasing affine maps on half-open intervals.
            assert all(y <= Q(i+1, n) for y, i, n in zip(v, target, counts, strict=True))
            assert tab.move[s][a] == states[target]
            edges += 1
    # Collision requires all continuations to remain close. Test the m shortest
    # all-zero continuations. No code indices are used in these distances.
    signatures = []
    for x in centers.values():
        tests = []
        for _ in range(m):
            t, rho = physical(g, m, x, hidden)
            tests.append(wedge.scale(rho, t))
            x = advance(x, 0, m)
        signatures.append(tests)
    eps = Q(1, 64*(len(g)+1)*2**k)
    sep = min((max(wedge.dist(x, y) for x, y in zip(a, b, strict=True))
               for a, b in combinations(signatures, 2)), default=None)
    if sep is not None:
        assert 9*sep > 4*eps*eps  # one shared before-state would violate the two-point lower bound
    now = set(a[0] for a in signatures)
    assert len(now) == len(stop_names)
    for x, y in combinations(now, 2):
        assert 9*wedge.dist(x, y) > 8*eps*eps  # shared inter-read command on one lane
    amps = set(16+9*wedge.sq(x) for x in now)
    assert 4*len(amps) == len(tab.answer)
    for a, b in combinations(amps, 2):
        # sqrt(a)+sqrt(b) <= 10
        assert abs(a-b) > 80*eps
    return {"bin_counts": counts, "terminal": tab.terminal, "before": tab.before,
            "between": len(tab.second), "after": len(tab.answer),
            "all_integer_edges": edges, "raw_corner_checks": raw_count,
            "tested_corner_max_extra": endpoint_max,
            "min_max_dist2": sep, "lower_extra": eps**2,
            "table_sha256": sha256(repr(tuple(tab)).encode("ascii")).hexdigest()}


def check_bank():
    g = (Q(1), Q(3, 8))
    out = {"visible": certify(g, 1, 2, False), "mixed": certify(g, 1, 2, True),
           "muted": certify((Q(0), Q(0)), 1, 2, False),
           "longer": certify((Q(5, 7),), 2, 3, True)}
    assert tuple(out["mixed"][k] for k in ("before", "terminal", "between", "after")) == (64, 32, 64, 16)
    return out


if __name__ == "__main__":
    print(check_bank())
