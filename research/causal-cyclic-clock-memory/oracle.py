"""Independent exact p=2 audit of a whole cyclic machine, not word sampling.

Integers only on graph edges. The physical interval verifier does not use the
analytic chart slack estimates. No Lean files or stored records are read.
"""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from math import isqrt
import json

if not __debug__:
    raise RuntimeError("Run without -O: assertions certify all edges.")

HIGH, YOUNG, LATE, OVER = range(4)
TAGS = ("grid", "young", "late", "overflow")


def ceil_cbrt(n):
    a, b = 0, 1 << ((n.bit_length()+2)//3)
    while a < b:
        m = (a+b)//2
        if m**3 >= n:
            b = m
        else:
            a = m+1
    assert (a-1)**3 < n <= a**3
    return a


def sign(a):
    return (a > 0) - (a < 0)


def quadratic(a, b, c):
    """Sign of a+b*sqrt(c) exactly, including cancellations."""
    assert c >= 0
    if not b or not c:
        return sign(a)
    if a*b >= 0:
        return sign(b)
    return sign(a)*sign(a*a-b*b*c)


def biquadratic(a, b, c, d, h, k):
    """Sign of a+b*sqrt(c)+(d+h*sqrt(c))*sqrt(k)."""
    x, y = quadratic(a, b, c), quadratic(d, h, c)
    if not y or not k:
        return x
    if x*y >= 0:
        return y
    return x*quadratic(a*a+b*b*c-k*(d*d+h*h*c), 2*(a*b-k*d*h), c)


def ground(u, v, f, g):
    """Exact lower endpoint max(0,sqrt(u/v)-f/g)^2 as (A+B sqrt C)/D."""
    assert 0 < u <= v and 0 <= f and 0 < g
    if u*g*g <= v*f*f:
        return 0, 0, 0, 1
    return u*g*g+v*f*f, -2*f*g, u*v, v*g*g


def lower_image(lo, op, target):
    """Truth in z=x^2; check op(lo) >= target by exact cross products."""
    a, b, c, d = lo
    e, f, g, h = target
    i, j, k, m = op
    p, q, r, s = i*a+j*d, i*b, k*a+m*d, k*b
    assert quadratic(r, s, c) > 0
    return biquadratic(p*h-e*r, q*h-e*s, c, -f*r, -f*s, g) >= 0


def image(u, v, op):
    i, j, k, m = op
    return i*u+j*v, k*u+m*v


ID = (1, 0, 0, 1)


class Wheel:
    """Ages and widths in ticks 1/D; e=1/r, delta=32/e."""
    def __init__(self, P, e, eta):
        assert P > 0 and e > 32 and 0 <= eta <= 1
        self.P, self.e = P, e
        h, d = eta.as_integer_ratio()
        self.eta = eta
        n = (P*d+h-1)//h if h else 1
        self.beta = Q(P, n) if h else Q(0)
        assert self.beta <= eta <= 2*self.beta
        gap = eta-self.beta
        assert gap*P <= eta**2
        self.D = D = n*(1 << 22)
        self.N = N = D*e*e
        self.K = N*h*h//(d*d)
        self.top = {YOUNG: P*D//n if h else 0, LATE: P*D}
        self.gap = (gap*gap*e*e).as_integer_ratio()
        self.threshold = {YOUNG: gap*gap*N, LATE: eta*eta*N}
        self.base = {}
        for lane, w in self.top.items():
            if not w:
                continue
            while w*64*e > D:
                assert w % 2 == 0
                w //= 2
            assert 0 < w and w*32*e < D
            self.base[lane] = w
        # Matrices, in order: unit, fast, lower load, upper load.
        self.ops = ((1, 0, 1, 1), (d, 0, d+h, d), (2, 1, 0, 4), (1, 1, 0, 2))
        assert all(i*m > j*k and k >= 0 and m > 0 for i, j, k, m in self.ops)

    def safe(self, s, w):
        return s > 0 and w*w*self.N <= s**3

    def cell(self, t, lane, s, w):
        D, limit = self.D, self.top[lane]
        assert (t*D-s) % w == 0 and s+w >= D and self.safe(s, w)
        while w < limit:
            parent = s-(t*D-s) % (2*w)
            if not self.safe(parent, 2*w):
                break
            assert 0 <= s-parent <= w
            s, w = parent, 2*w
        assert w <= limit
        if s >= self.N:
            return OVER, 0, 0
        if lane == YOUNG and s > self.K:
            # Re-anchor at the current upper center, not the hidden age.
            return self.birth_cell(t, LATE, max(D, s))
        return lane, s, w

    def birth_cell(self, t, lane, age_floor):
        w = self.base[lane]
        clock = t*self.D
        s = clock + ((age_floor-clock)//w)*w
        return self.cell(t, lane, s, w)

    def start(self, t, u, v):
        # Computed upper point has z=u/v. Exact integer floor of the inverse root.
        assert 0 < u <= v
        a, b = self.gap
        if u*a > v*b:
            k = isqrt((self.e*self.e*v)//u)-self.e
            assert (k+self.e)**2*u <= self.e*self.e*v < (k+self.e+1)**2*u
            return HIGH, k, 0
        return self.birth_cell(t, YOUNG if self.eta else LATE, self.D*v//u)

    def interval(self, state):
        # Output z=U and minimum possible z=L for the *entire* mathematical label.
        e, D = self.e, self.D
        lane, s, w = state
        if lane == OVER:
            return (1, e*e), (0, 0, 0, 1)
        if lane == HIGH:
            hi = e*e, (e+s)**2
            return hi, ground(*hi, 160, 6*e)
        return (D, max(D, s)), ground(D, s+w, 160+(6 if lane == LATE else 0), 6*e)

    def code(self, state):
        lane, s, w = state
        if lane == HIGH:
            assert s*self.P <= self.e**2
            return lane, 0, s
        if lane == OVER:
            return lane, 0, 0
        if w == self.top[lane]:
            q = s//w
            assert q <= (2*self.eta*self.e**2 if lane == YOUNG else Q(self.e**2, self.P))
            return lane, 0, q
        q = isqrt((32*self.e)**2*self.D//s)
        assert q <= 64*self.e
        return lane, 1, q

    def all_labels(self, t):
        D, N, e = self.D, self.N, self.e
        yield OVER, 0, 0
        for k in range(e*e//self.P+1):
            yield HIGH, k, 0
        for lane in (YOUNG, LATE):
            width = self.top[lane]
            if not width:
                continue
            max_age = self.K if lane == YOUNG else N
            while width >= self.base[lane]:
                # At each width generate every aligned, safe, maximal interval.
                # For a failed parent, (s-w)^3 < 4*w^2*N.
                end = max_age+1
                if width != self.top[lane]:
                    end = min(end, ceil_cbrt(4*width*width*N)+width)
                lo = max(ceil_cbrt(width*width*N), D-width)
                s0 = lo+(t*D-lo) % width
                for s in range(s0, end, width):
                    assert s+width >= D and self.safe(s, width) and width <= s and s*2 >= D
                    if width != self.top[lane]:
                        parent = s-(t*D-s) % (2*width)
                        if self.safe(parent, 2*width):
                            continue
                        assert s**3 <= 64*width*width*N and width*32*e > D
                    if s+width < self.threshold[lane]:
                        continue
                    yield lane, s, width
                if width == self.base[lane]:
                    break
                assert width % 2 == 0
                width //= 2

    def successors(self, t, state, upper):
        lane, s, w = state
        for i, op in enumerate(self.ops):
            if lane == HIGH or i >= 2:
                yield self.start(t, *image(*upper, op))
            elif lane == OVER:
                yield state
            else:
                extra = self.top[YOUNG] if i and lane == YOUNG else 0
                yield self.cell(t, lane, s+self.D+extra, w)


def audit(P, e, eta):
    dev = Wheel(P, e, eta)
    start = dev.start(0, 1, 1)
    catalog, names, count = [], [], Counter()
    digest = sha256()
    for t in range(P):
        phase, used = {}, {}
        for item in dev.all_labels(t):
            code = dev.code(item)
            assert code not in used and item not in phase
            used[code] = item
            hi, lo = dev.interval(item)
            u, v = hi
            assert 0 < u <= v
            # Nonempty interval with uniform x-error <= delta.
            assert lower_image((u, 0, 0, v), ID, lo)
            assert lower_image(lo, ID, ground(u, v, 32, e))
            phase[item] = (hi, lo, code)
            count[item[0]] += 1
        catalog.append(phase)
        names.append(len(phase))
    assert catalog[0][start][0][0] == catalog[0][start][0][1]
    digest.update((repr(("root", catalog[0][start][2]))+"\n").encode("ascii"))
    arcs = wraps = swaps = 0
    flags = Counter()
    for t, phase in enumerate(catalog):
        t1 = (t+1) % P
        for state, (hi, lo, code) in phase.items():
            row = []
            for i, dst in enumerate(dev.successors(t1, state, hi)):
                hi1, lo1, name = catalog[t1][dst]
                u, v = image(*hi, dev.ops[i])
                assert u*hi1[1] <= v*hi1[0] and lower_image(lo, dev.ops[i], lo1)
                row.append(name)
                arcs += 1
                wraps += int(t1 == 0)
                swaps += int(i < 2 and state[0] == YOUNG and dst[0] == LATE)
                if i < 2:
                    flags[(state[0], dst[0])] += 1
            assert len(row) == 4
            digest.update((repr((t, code, hi, tuple(row)))+"\n").encode("ascii"))
    assert arcs == 4*sum(names)
    # Actual reachable subgraph, counted separately from the stronger all-record test.
    order = [(0, start)]
    found = set(order)
    by_phase = Counter()
    active_grid = active_swap = 0
    for t, state in order:
        by_phase[t] += 1
        t1 = (t+1) % P
        for i, item in enumerate(dev.successors(t1, state, catalog[t][state][0])):
            if i < 2:
                active_grid += int(state[0] == HIGH and item[0] == YOUNG)
                active_swap += int(state[0] == YOUNG and item[0] == LATE)
            node = (t1, item)
            if node not in found:
                found.add(node)
                order.append(node)
    return dict(p=2, period=P, delta=Q(32, e), eta=eta, rounded_extra=dev.beta,
                loss_cap=Q(32, e*e), states=sum(names), per_phase_peak=max(names),
                by_lane={TAGS[k]: v for k, v in sorted(count.items())},
                checked_edges=arcs, wraps=wraps, young_to_late_swaps=swaps,
                grid_to_young=flags[HIGH, YOUNG], reachable_states=len(found),
                reachable_peak=max(by_phase.values()), live_wraps=4*by_phase[P-1],
                live_grid_to_young=active_grid, live_young_to_late=active_swap,
                table_sha256=digest.hexdigest())


def main():
    trials = [(1, 64, Q(0)), (3, 64, Q(0)), (17, 64, Q(0)), (67, 64, Q(0)),
              (1, 64, Q(1)), (3, 64, Q(7, 10)), (5, 64, Q(5, 13)),
              (7, 64, Q(7, 8)), (11, 128, Q(3, 20)), (23, 128, Q(1, 128))]
    rows = [audit(*args) for args in trials]
    totals = {key: sum(d[key] for d in rows) for key in
              ("states", "checked_edges", "wraps", "young_to_late_swaps",
               "grid_to_young", "reachable_states", "live_wraps",
               "live_grid_to_young", "live_young_to_late")}
    assert totals["live_grid_to_young"] and totals["live_young_to_late"]
    print(json.dumps(dict(trials=rows, totals=totals), sort_keys=True, indent=2, default=str))


if __name__ == "__main__":
    main()
