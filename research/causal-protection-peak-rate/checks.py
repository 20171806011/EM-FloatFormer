"""Exact finite checks of the fixed-alphabet rate law. Standard library only.

No floating-point arithmetic. The physical word-tree oracle uses reachability
sets of complete boards. The long-horizon computation uses a separate
one-slot recursion over unresolved blank counts before comparing the two
candidate suffixes. Fractional grids are lower probes, not LP certificates.
"""
from functools import lru_cache
from itertools import product
from fractions import Fraction as Q
import json

if not __debug__:
    raise RuntimeError("assertions disabled")


def ceil(n, d):
    return (n+d-1)//d


def physical_or_grid(d, half):
    # Symbols: positive/negative ideals occupy bits 1 and 0 of each row.
    # For half=True the state is instead a vector in {-2,-1,0,1,2}^d
    # and a unit budget gives two grid steps.
    if half:
        boards = list(product(range(-2, 3), repeat=d))
        table = {u: j for j, u in enumerate(boards)}
        start = table[(0,)*d]
        source = {sum((1 if x < 0 else 2) << (2*i) for i, x in enumerate(u)): 1 << j
                  for j, u in enumerate(boards) if all(abs(x) == 2 for x in u)}
        near = []
        for j, u in enumerate(boards):
            mask = 1 << j
            for i in range(d):
                for x in (u[i]-1, u[i]+1):
                    if abs(x) <= 2:
                        mask |= 1 << table[u[:i]+(x,)+u[i+1:]]
            near.append(mask)

        @lru_cache(maxsize=10000)
        def step(m):
            result = 0
            while m:
                low = m & -m
                result |= near[low.bit_length()-1]
                m -= low
            return result
    else:
        start = 0
        N = 4**d
        full = (1 << N)-1
        masks = [(1 << i, full//((1 << (1 << i))+1)) for i in range(2*d)]
        targets = [sum(x << (2*i) for i, x in enumerate(u))
                   for u in product((1, 2), repeat=d)]
        source = {t: 1 << t for t in targets}

        @lru_cache(maxsize=10000)
        def step(m):
            # A bit per whole board; allow a single branch deletion/insertion.
            result = m
            for shift, low in masks:
                result |= ((m & low) << shift) | ((m >> shift) & low)
            return result

    @lru_cache(maxsize=10000)
    def expand(m, b):
        for _ in range(b*(2 if half else 1)):
            m = step(m)
        return m

    def receipt(layer, b, A):
        possible = {w: expand(m, b) for w, m in layer.items()}
        out = possible
        for _ in range(1, A):
            merge = {}
            for u, p in out.items():
                for v, q in possible.items():
                    if p & q:
                        key = u | v
                        merge[key] = merge.get(key, 0) | (p & q)
            out = merge
        return out

    def can(layer, p):
        return bool(layer.get(4**d-1, 0) & expand(1 << start, p))

    return source, receipt, can


@lru_cache(maxsize=None)
def by_blanks(A, r):
    # k[n] is the largest number of initially lit pure rows that can
    # acquire their opposite sign somewhere, n other rows initially blank.
    # The initial stock of pure rows is unlimited in this recursion.
    if not r:
        return (0,)
    prev = by_blanks(A, r-1)
    val = []
    for n in range(r+1):
        choices = []
        if n < r:                 # do nothing
            choices.append(prev[n])
        if n >= 1:                # fill an old blank
            choices.append(prev[n-1])
        if n+1 < r:               # erase a pure row, fill it later
            choices.append(1+prev[n+1])
        val.append(A*max(choices))
    return tuple(val)


def direct(A, p, r):
    return max(n+min(p, x) for n, x in enumerate(by_blanks(A, r)))


def two_depths(A, p, r):
    # Accumulate actual prefix counts until saturation, not a max over n.
    i, count, earlier = 0, 0, r
    while count < p and 2*(i+1) <= r:
        earlier = r-2*i+min(p, count)
        count += A**(r-2*i-1)
        i += 1
    return max(earlier, r-2*i+min(p, count))


def short_checks():
    stats = dict(full_board=0, half_grid=0, burst_checks=0, strict_half_gains=[])
    for half in (False, True):
        for d in range(1, 5 if half else 7):
            src, receipt, can = physical_or_grid(d, half)
            for A in (2, 3, 4):
                layer = src
                for r in range(0, 6):
                    if r:
                        layer = receipt(layer, 1, A)
                    for p in range(0, d+2):
                        got = can(layer, p)
                        oracle = direct(A, p, r)
                        assert oracle == two_depths(A, p, r)
                        if not half:
                            assert got == (d <= oracle), (d, p, r, A)
                            stats['full_board'] += 1
                        else:
                            assert got or d > oracle
                            stats['half_grid'] += 1
                            if got and d > oracle:
                                stats['strict_half_gains'].append([d, A, p, r])
                        if got:
                            assert d <= p+r
                            assert 4*d <= 2*r+3*A**r
                            E = sum(A**i for i in range(1, r+1))
                            assert 2*d <= E and (A+1)*d <= E+r
                            if r:
                                assert 2*d <= r+thin(A, r-1)
            # Stop/burst witness: p=4, T=3, compare [4,2,0] vs [4,0,2].
            if d == 4:
                early = receipt(receipt(src, 0, 2), 2, 2)
                late = receipt(receipt(src, 2, 2), 0, 2)
                assert not can(early, 4) and can(late, 4)
                stats['burst_checks'] += 2
    return stats


@lru_cache(maxsize=None)
def thin(A, k):
    return 1 if not k else A*(1+thin(A, k-1))


def band(A, T):
    m, P = 0, 1
    while P*A <= T:
        m, P = m+1, P*A
    return m, P


def cases(A):
    # Sweep ordinary deadlines; add large powers and boundary zones.
    yield from range(1, 8193)
    C = Q(A*A, A*A-1)
    points = set()
    for m in range(8, 65):
        P = A**m
        for q in (Q(1), Q(7, 4), Q(A+1, 2), Q(A), C,
                  *(C*(1+Q(z, 8*(m+1))) for z in range(-8, 17))):
            n = P*q.numerator//q.denominator
            for j in (-1, 0, 1):
                if n+j > 8192:
                    points.add(n+j)
        points.add(P+m+1)
        points.add(P+m+2)
    yield from sorted(x for x in points if x > 8192)


def min_rate(A, T):
    # All unvisited suffixes are ruled out only after c*r >= T, using d<=T.
    best = 1
    r = 1
    while best*r < T:
        d = direct(A, T-r, r)
        assert d == two_depths(A, T-r, r)
        best = max(best, ceil(d, r))
        r += 1
    return best, r-1


def test_rates():
    stats = dict(cases=0, full_suffix_checks=0, peak_tests=0, band_certificates=0, combined_certificates=0,
                 in_front=0, in_back=0, first_order_q_tests=0, second_order_tests=0)
    samples = []
    for A in (2, 3, 4, 5, 7, 16):
        for T in cases(A):
            m, P = band(A, T)
            actual, n = min_rate(A, T)
            stats['cases'] += 1
            stats['full_suffix_checks'] += n
            if m > 1:
                assert T-2 <= actual*(m+2) and actual <= ceil(T, m)
            if m < 8:
                continue
            D = two_depths(A, T-m-1, m+1)
            base = ceil(T-2, m+2)
            pair = min(T-m-1, P)+m-1
            roof = min(T-2, (m+1+thin(A, m))//2)
            lo = max(base, ceil(pair, m+1))
            hi = max(base, ceil(roof, m+1))
            assert pair <= D <= roof
            assert lo <= actual <= hi
            assert actual == max(base, ceil(D, m+1))
            stats['peak_tests'] += 1
            stats['band_certificates'] += lo == hi
            r = m+1
            all_edges = A*(A**r-1)//(A-1)
            charged = (all_edges+r)//(A+1)
            high = max(T-4, P+4*r)
            assert D <= charged and D <= high
            sharper = min(hi, actual+1, max(base, ceil(min(charged, high), r)))
            assert actual <= sharper <= actual+1
            stats['combined_certificates'] += actual == sharper
            if T-m-1 <= P:
                assert actual == lo == hi == ceil(T-2, m+1)
                stats['in_front'] += 1
            if 7*P <= 4*T:
                assert actual == lo == hi == base
                stats['in_back'] += 1
            for q in range(1, m//4+1):
                assert abs(q*(m*actual-T)) <= T
                stats['first_order_q_tests'] += 1
            # Uniform O(1) error for the physical crossover model, via
            # cross multiplication against the two real-valued terms.
            den = A*A-1
            L = min(den*T, A*A*P)
            assert abs(den*D-L) <= den*(m+1)
            assert actual*(m+2) >= T-2
            assert actual*den*(m+1) >= L-den*(m+1)
            assert ((actual-2)*(m+2) <= T or
                    (actual-2)*den*(m+1) <= L)
            stats['second_order_tests'] += 1
            if A == 2 and T in (256, 264, 512, 2060, 2500, 4000, 8192):
                samples.append(dict(T=T, m=m, physical=actual, soft_lower=actual,
                                    soft_upper=sharper, band_upper=hi, exceptional_width=D, late_rate=base))
    stats['binary_samples'] = samples
    return stats


def replay_peak(A, T):
    # Construct and run every leaf of the exceptional-cut witness. Store
    # sets as integers; the 2 bits per row are real and independently charged.
    m, _ = band(A, T)
    r, p = m+1, T-m-1
    best = max((r-2*i+min(p, sum(A**(r-2*j+1) for j in range(1, i+1))), i)
               for i in range(1+r//2))
    d, L = best
    n = r-2*L
    k = d-n
    assert d == direct(A, p, r) and k <= p
    # Internal representation: low d bits are +, next d bits are -.
    initial = (1 << k)-1
    assert initial.bit_count() <= p
    seen = {}
    either = 0
    depths = [r-2*j+1 for j in range(1, L+1)]
    caps = [A**a for a in depths]
    for leaf in range(A**r):
        z = initial
        for i in range(1, r+1):
            old = z
            prefix = leaf//(A**(r-i))
            if i <= n:
                sign = int(leaf//(A**(r-1)) == 0)
                z |= 1 << (k+i-1+sign*d)
            else:
                j = (r-i)//2
                code = leaf//(A**(r-depths[j]))
                u = sum(caps[:j])+code
                if u < k:
                    if i == depths[j]:
                        z &= ~(1 << u)
                    else:
                        z |= 1 << (d+u)
            assert (z ^ old).bit_count() <= 1
            assert seen.setdefault((i, prefix), z) == z
        assert z.bit_count() == d and ((z >> d) & z) == 0
        either |= z
    assert either.bit_count() == 2*d
    return dict(T=T, symbols=A, tail=r, active=d, pairs=L, leaves=A**r, nodes=len(seen))


def five_tick():
    # All fractional values are recorded in half-units.
    registry = {}
    for a, b in product(range(2), repeat=2):
        j = 2*a+b
        tape = (0, 0, a, b, 0)
        path = [(0,)*4,(1,1,0,0),(1,)*4,
                tuple(1 if i//2 == a else 2 for i in range(4)),
                tuple(0 if i == j else 2 for i in range(4)),
                tuple(-2 if i == j else 2 for i in range(4))]
        for i, state in enumerate(path):
            assert registry.setdefault(tape[:i], state) == state
            if i:
                assert sum(abs(x-y) for x, y in zip(state, path[i-1])) == 2
    hard, _ = min_rate(2, 5)
    assert hard == 1
    assert all((1 if r == 1 else r+max(0, 5-r-(1 if 5-r < r else 2))) <= 2*r
               for r in range(1, 6))
    return dict(T=5, hard=hard, soft=2, leaves=4, prefixes=len(registry))


if __name__ == '__main__':
    print(json.dumps(dict(short_oracles=short_checks(), deadlines=test_rates(), five_tick=five_tick(),
                          operational_witnesses=[replay_peak(2, T) for T in (2060, 2500, 4000)]),
                     sort_keys=True, indent=2))
