"""Deterministic exact replay. Python 3.11+, standard library only."""
from fractions import Fraction
from functools import cache
from itertools import combinations
import json
from math import comb
from random import Random


def check(p, detail="check failed"):
    if not p:
        raise ValueError(detail)


def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b


def mask(indices):
    return sum(1 << i for i in indices)


def parity(values):
    s = 0
    for v in values:
        s ^= v
    return s


def volume(n, q):
    return sum(comb(n, i) for i in range(q+1))


def floorlog(x):
    return x.bit_length()-1


def modpoly(value, div):
    while value.bit_length() >= div.bit_length():
        value ^= div << (value.bit_length() - div.bit_length())
    return value


class Field:
    """Polynomial-basis GF(2^k); inverses exhaustively checked at initialization."""
    def __init__(self, k):
        self.k = k
        self.size = 1 << k
        self.mod = {4: 0x13, 5: 0x25, 7: 0x83, 10: 0x409, 12: 0x1053}[k]
        self.inv = [None]
        for i in range(1, self.size):
            x, y = i, 1
            e = self.size - 2
            while e:
                if e & 1:
                    y = self.mul(y, x)
                x = self.mul(x, x)
                e >>= 1
            check(self.mul(i, y) == 1)
            self.inv.append(y)

    def mul(self, x, y):
        result = 0
        while y:
            if y & 1:
                result ^= x
            y >>= 1
            x <<= 1
            if x & self.size:
                x ^= self.mod
        return result

    def solve(self, rows, cols):
        """Solve an augmented system, zero free variables, None for inconsistency."""
        a = [row[:] for row in rows]
        ind = []
        for j in range(cols):
            i = len(ind)
            v = next((k for k in range(i, len(a)) if a[k][j]), None)
            if v is None:
                continue
            a[v], a[i] = a[i], a[v]
            u = self.inv[a[i][j]]
            a[i] = [self.mul(u, z) for z in a[i]]
            for k in range(len(a)):
                if k != i and a[k][j]:
                    u = a[k][j]
                    a[k] = [z ^ self.mul(u, b) for z, b in zip(a[k], a[i])]
            ind.append(j)
        if any(row[cols] for row in a[len(ind):]):
            return None
        result = [0]*cols
        for i, j in enumerate(ind):
            result[j] = a[i][-1]
        return result


@cache
def field(k):
    return Field(k)


def seed(q):
    if q == 2:
        base = [0, 1, 2, 4, 8, 15]
        width = 4
    else:
        check(q == 3)
        base = [modpoly(1 << i, 0xae3) for i in range(23)]
        width = 11
    reps = {}
    if q == 2:
        # Each of the 15 nonzero syndromes is a sum of two different classes.
        for a, b in combinations(range(len(base)), 2):
            syn = base[a] ^ base[b]
            check(syn not in reps and syn)
            reps[syn] = (a, b)
        reps[0] = (0, len(base))
        base.append(0)
    else:
        for size in range(q+1):
            for js in combinations(range(len(base)), size):
                syn = parity(base[j] for j in js)
                check(syn not in reps)
                reps[syn] = js + tuple(range(len(base), len(base)+q-size))
        base.extend([0]*q)
    check(len(reps) == 1 << width)
    for syn, js in reps.items():
        check(len(set(js)) == len(js) == q and parity(base[j] for j in js) == syn)
    return width, base, reps


class OuterPayload:
    """Degree-eight RS after binary Hadamard, with reliability erasures."""
    def __init__(self, h):
        self.f = field(h)
        self.h = h
        self.Q = 1 << h
        self.length = self.Q**2
        self.had = [mask(i for i in range(self.Q) if (i & u).bit_count() % 2)
                    for u in range(self.Q)]
        check(self.had[0] == 0)
        check(all(w.bit_count() == self.Q // 2 for w in self.had[1:]))

    def encode(self, s):
        check(s < 1 << (9*self.h))
        coeff = [(s >> (self.h*i)) & (self.Q-1) for i in range(9)]
        word = 0
        for i in range(self.Q):
            v = 0
            for c in reversed(coeff):
                v = self.f.mul(v, i) ^ c
            word |= self.had[v] << (i*self.Q)
        return word

    def unique_outer(self, pts):
        if len(pts) < 9:
            return None
        e = (len(pts)-9)//2
        mat = []
        for i, w in pts:
            zp = [1]
            for _ in range(e+8):
                zp.append(self.f.mul(zp[-1], i))
            mat.append(zp + [self.f.mul(w, zj) for zj in zp[:e+1]])
        sol = self.f.solve(mat, 9+2*e)
        if sol is None:
            return None
        num, den = sol[:e+9], sol[e+9:] + [1]
        out = 0
        for i in reversed(range(9)):
            c = num[e+i]
            out |= c << (self.h*i)
            for j, w in enumerate(den):
                num[j+i] ^= self.f.mul(c, w)
        return None if any(num) else out

    def candidates(self, word, width):
        check(self.h*9 >= width)
        rows = []
        for i in range(self.Q):
            block = (word >> (i*self.Q)) & ((1 << self.Q)-1)
            d, w = min(((block ^ v).bit_count(), j) for j, v in enumerate(self.had))
            rows.append((i, w, max(0, self.Q-4*d)))
        # Reliability sums use integer numerator over Q, so no rounding.
        for theta in sorted({0} | {c for _, _, c in rows if c < self.Q}):
            s = self.unique_outer([(i, w) for i, w, c in rows if c > theta])
            if s is not None and s < 1 << width:
                yield s


class Audit:
    """Only checked finite cases; all leader dictionaries are generated on demand."""
    def __init__(self, n, q, t):
        self.n, self.q, self.t = n, q, t
        self.r = floorlog(volume(n, q))
        self.b = n - self.r
        self.outer = OuterPayload(5) if n == 29696 else None
        self.L = self.outer.length if self.outer else self.r
        if self.outer:
            check(self.r <= 45 and (32-8)*16 > 2*t)
        else:
            check(t <= 1)
        if q == 1:
            self.cols = list(range(1 << self.r))
            self.seed_dim = 0
            self.k = 0
            self.reps = {}
        else:
            self.seed_dim, base, self.reps = seed(q)
            self.k, rem = divmod(self.r-self.seed_dim, q)
            check(rem == 0)
            self.f = field(self.k)
            check(len(base) <= self.f.size)
            self.cols = []
            for i, a in enumerate(base):
                for u in range(self.f.size):
                    col, v = a, u
                    for j in range(q):
                        col |= v << (self.seed_dim+j*self.k)
                        v = self.f.mul(v, i)
                    self.cols.append(col)
        self.D = len(self.cols)
        check(self.D+self.L <= n)
        # Identify an invertible minor; store a right inverse on those pivots.
        self.pivot = {}
        self.pivot_mask = 0
        for i, a in enumerate(self.cols):
            sup = 1 << i
            while a:
                j = floorlog(a)
                if j not in self.pivot:
                    self.pivot[j] = (a, sup)
                    self.pivot_mask |= 1 << i
                    break
                a ^= self.pivot[j][0]
                sup ^= self.pivot[j][1]
            if len(self.pivot) == self.r:
                break
        check(len(self.pivot) == self.r)
        check(self.pivot_mask.bit_count() == self.r)
        self.gaps = []
        start, offset = 0, 0
        for j in list(bits(self.pivot_mask)) + [n]:
            self.gaps.append((start, offset, (1 << (j-start))-1))
            offset += j-start
            start = j+1
        check(offset == self.b)
        for i in range(self.r):
            z = self.fill(1 << i)
            check(self.synd(z) == 1 << i and not (z & ~self.pivot_mask))

    def synd(self, x):
        return parity(self.cols[i] for i in bits(x & ((1 << self.D)-1)))

    def fill(self, s):
        z = 0
        while s:
            a, b = self.pivot[floorlog(s)]
            z ^= b
            s ^= a
        return z

    def indices(self, s):
        if self.q == 1:
            return (s,)
        js = self.reps[s & ((1 << self.seed_dim)-1)]
        mat = []
        powers = [1]*self.q
        for d in range(self.q):
            val = (s >> (self.seed_dim + d*self.k)) & (self.f.size-1)
            mat.append(powers + [val])
            powers = [self.f.mul(t, i) for t, i in zip(powers, js)]
        params = self.f.solve(mat, self.q)
        check(params is not None)
        return tuple((i << self.k)+v for i, v in zip(js, params))

    def leader(self, s):
        check(0 <= s < (1 << self.r))
        payload = self.outer.encode(s) if self.outer else s
        return mask(self.indices(s)) | (payload << self.D)

    def pack(self, z):
        return sum(((z >> pos) & a) << dst for pos, dst, a in self.gaps)

    def tag(self, x):
        check(0 <= x < (1 << self.n))
        z = x ^ self.leader(self.synd(x))
        check(self.synd(z) == 0)
        msg = self.pack(z)
        check(msg.bit_length() <= self.b)
        return msg

    def recover(self, msg):
        check(0 <= msg < (1 << self.b))
        u = sum(((msg >> dst) & a) << pos for pos, dst, a in self.gaps)
        return u ^ self.fill(self.synd(u))

    def candidate(self, msg, y, t):
        check(0 <= t <= self.t and 0 <= y < 1 << self.n)
        w = self.recover(msg) ^ y
        code = (w >> self.D) & ((1 << self.L)-1)
        pool = self.outer.candidates(code, self.r) if self.outer else (
            [code] + ([code ^ (1 << i) for i in range(self.r)] if t else []))
        for s in pool:
            if (w ^ self.leader(s)).bit_count() <= t:
                return s
        return None

    def audit(self, msg, y, t, read):
        # No x argument: the read oracle is the only post-reveal access.
        s = self.candidate(msg, y, t)
        if s is None:
            return False
        z = self.recover(msg)
        js = self.indices(s)
        responses = [read(i) for i in js]
        return all(response != ((z >> i) & 1) for i, response in zip(js, responses))


def tiny(n, q, t):
    """Exhaustive decision-tree search AND exact minimum set partition, no code assumption."""
    m = 1 << n
    universe = (1 << m)-1
    coords = [mask(x for x in range(m) if x >> i & 1) for i in range(n)]
    tasks = [mask(x for x in range(m) if (x ^ y).bit_count() <= t) for y in range(m)]

    @cache
    def feasible(cell, yes, depth):
        if not yes or yes == cell:
            return True
        if not depth:
            return False
        return any(feasible(cell & z, yes & z, depth-1) and
                   feasible(cell & ~z, yes & ~z, depth-1)
                   for z in coords if (cell & z) and (cell & ~z))

    good = [cell for cell in range(1, universe+1)
            if all(feasible(cell, cell & task, q) for task in tasks)]
    best = max(c.bit_count() for c in good)
    by_min = [[] for _ in range(m)]
    for c in good:
        by_min[next(bits(c))].append(c)
    for row in by_min:
        row.sort(key=int.bit_count, reverse=True)

    @cache
    def solve(cell):
        if not cell:
            return ()
        opt = None
        lower = (cell.bit_count() + best - 1)//best
        for c in by_min[next(bits(cell))]:
            if (c & cell) != c:
                continue
            cand = (c,) + solve(cell ^ c)
            if opt is None or len(cand) < len(opt):
                opt = cand
                if len(opt) == lower:
                    break
        return opt
    cells = solve(universe)
    check(sum(cells) == universe and sum(c.bit_count() for c in cells) == m)
    if volume(n,t) & 1:
        check(best <= volume(n,q))
    out = dict(n=n, q=q, t=t, winner_bits=(len(cells)-1).bit_length(),
               classes=len(cells), max_cell=best, feasible_nonempty=len(good),
               volume=volume(n,q), witness=[[x for x in bits(c)] for c in cells])
    solve.cache_clear()
    feasible.cache_clear()
    return out


def fourier_check():
    """Direct character sums separately check both the recurrence and the rank bound."""
    full = pairs = odd = distinct = direct = 0
    for n in range(1, 37):
        for t in range(n):
            eig = [volume(n, t)]
            for r in range(1, n+1):
                eig.append(sum((-1)**i * comb(r-1, i) * comb(n-r, t-i)
                               for i in range(t+1)))
            for r in range(1, n+1):
                left = ((n-r) * eig[r+1] if r < n else 0) + (r-1)*eig[r-1]
                check(left == (n-1-2*t)*eig[r])
            check(all(a or b for a,b in zip(eig, eig[1:])))
            rank = sum(comb(n,r) for r in range(n+1) if eig[r])
            by_pairs = sum(comb(n-1,i) * (int(bool(eig[i])) + int(bool(eig[i+1])))
                           for i in range(n))
            check(rank == by_pairs >= (1 << (n-1))+1)
            if eig[0] & 1:
                check(rank == (1 << n))
                odd += 1
            full += int(rank == (1 << n))
            pairs += 1
            if n <= 8:
                A = [x for x in range(1 << n) if x.bit_count() <= t]
                for h in range(1 << n):
                    s = sum((-1)**((x & h).bit_count()) for x in A)
                    check(s == eig[h.bit_count()])
                    direct += 1
                    if eig[0] & 1:
                        check(sum((x^h).bit_count() <= t for x in A) % 2 == (h == 0))
                        distinct += 1
    return dict(thresholds=pairs, full_real_rank=full, odd_volume=odd,
                direct_walsh=direct, direct_delta=distinct)


def test_bridge():
    count = 0
    for n in range(1, 5):
        for T in (2, 8, 40):
            for x in range(1 << n):
                left = {i*T + ((x >> i)&1) for i in range(n)}
                for y in range(1 << n):
                    right = {i*T + ((y >> i)&1) for i in range(n)}
                    check(len(left) == len(right) == n)
                    d = (x ^ y).bit_count()
                    check(len(left & right) == n-d)
                    check(len(left ^ right) == 2*d)
                    count += 1
    # Even example: x1 XOR x2 suffices for the 3-bit majority mismatch test.
    for x in range(8):
        for y in range(8):
            tag = (x ^ (x >> 1)) & 1
            j = 2 if tag ^ ((y ^ (y >> 1)) & 1) else 0
            check(((x ^ y).bit_count() <= 1) == (((x ^ y) >> j) & 1 == 0))
    return dict(matched_examples=count, even_affine=64,
                T40_marginal=str(Fraction(1,40)), T40_parity_span=["0",str(Fraction(2,40))])


def fixed_instance(n,q,t):
    a = Audit(n,q,t)
    check(volume(n,t) % 2 == 1)
    check((1 << a.r) <= volume(n,q) < (1 << (a.r+1)))
    check(0 < a.r <= n)
    basis_cases = 0
    if q == 1:
        for i in range(1 << a.r):
            check(a.indices(i) == (i,) and a.cols[i] == i)
            basis_cases += 1
    else:
        # For every base representative, invert the zero suffix and each
        # unit basis vector over the field. Multiplication is GF(2^k)-linear.
        for b in range(1 << a.seed_dim):
            for suffix in [0]+[1 << (a.k*i) for i in range(q)]:
                s = b | (suffix << a.seed_dim)
                js = a.indices(s)
                check(len(set(js)) == q)
                check(parity(a.cols[i] for i in js) == s)
                basis_cases += 1
    leaders, comparisons, min_dist = 0,0,None
    if n == 124:
        rows = [a.leader(s) for s in range(1 << a.r)]
        leaders = len(rows)
        for s, x in enumerate(rows):
            check(a.synd(x) == s and (x & ((1 << a.D)-1)).bit_count() == q)
            check(a.tag(x) == 0)
        check(len({x & ((1 << a.D)-1) for x in rows}) == leaders)
        min_dist = min((x ^ y).bit_count() for x,y in combinations(rows,2))
        comparisons = comb(leaders, 2)
        check(min_dist > 2*t)

    rng = Random(0xC015+10*n+q)
    accepted = rejected = spoofed = missing = total_reads = 0
    tests = 4 if a.outer else 14
    for j in range(tests):
        x = rng.getrandbits(n)
        msg = a.tag(x)
        z = a.recover(msg)
        s = a.synd(x)
        check(z == x ^ a.leader(s))
        # Hit the boundary; imposter scenarios force the verifier to check markers.
        impostor = z ^ a.leader(s ^ (1 << (j % a.r)))
        cases = [(x,0), (x,t), (x ^ mask(rng.sample(range(n), t)),t),
                 (x ^ mask(rng.sample(range(n),t+1)),t),
                 (impostor,t), (impostor ^ mask(rng.sample(range(n), t)),t),
                 (x ^ ((1 << t)-1),t)]
        if a.outer:
            # 16 blocks with eight flips each can defeat a naive decoder
            # which ignores erasures. Also inject full wrong inner words.
            offset = a.D
            e1 = sum(0xff << (32*k) for k in range(16))
            e2 = sum(a.outer.had[1] << (32*k) for k in range(8))
            check(e1.bit_count() == e2.bit_count() == t)
            cases += [(x ^ (e1 << offset),t), (x ^ (e2 << offset),t)]
            # Robustness at smaller radii using the same tag.
            for smaller in (1, 32, 63, 127):
                cases.append((x ^ mask(rng.sample(range(n), smaller)), smaller))
        for y, threshold in cases:
            locs = []
            def read(i):
                check(0 <= i < a.D)
                locs.append(i)
                return (x >> i) & 1
            want = (x ^ y).bit_count() <= threshold
            got = a.audit(msg, y, threshold, read)
            check(got == want)
            check(len(locs) in (0,q) and len(set(locs)) == len(locs))
            accepted += int(got)
            rejected += int(not got)
            spoofed += int(not got and bool(locs))
            missing += int(not locs)
            total_reads += len(locs)
    check(accepted and rejected and spoofed >= 2*tests)
    return dict(n=n,q=q,t=t,volume=volume(n,q),message_bits=a.b,
                linear_or_early_reads=n-q,r=a.r,addresses=a.D,payload=a.L,
                basis_checks=basis_cases,exhaustive_leaders=leaders,
                exhaustive_leader_pairs=comparisons,exact_min_dist=min_dist,
                decision_yes=accepted,decision_no=rejected,
                without_candidate=missing,false_accepts_if_no_marker_check=spoofed,
                lineage_calls=total_reads)


def corrupt_example():
    # A [5,2,4] symbol code, 5 reads, 1 lie and 1 flagged erasure. Exact for
    # this marker layer. All ordered symbol pairs and all permitted corruptions
    # reduce to message differences by linearity and answer error masks.
    f = field(4)
    q, lies, erasures = 5, 1, 1
    nchecks = 0
    for code in range(256):
        a,b = code & 15, code >> 4
        misses = mask(i for i in range(q) if a ^ f.mul(b,i))
        check(code == 0 or misses.bit_count() >= 4)
        for erased in range(1 << q):
            if erased.bit_count() > erasures:
                continue
            for bad in range(1 << q):
                if bad.bit_count() > lies or erased & bad:
                    continue
                output = ((misses ^ bad) & ~erased).bit_count() <= lies
                check(output == (code == 0))
                nchecks += 1
    return dict(calls=q,lies=lies,erasures=erasures,
                difference_and_corruption_checks=nchecks)


def run():
    small = [tiny(*spec) for spec in [(3,1,1),(4,1,0),(4,1,1),(4,2,1),(4,2,2)]]
    check([a["classes"] for a in small] == [2,4,6,3,3])
    check([a["max_cell"] for a in small] == [4,4,3,6,6])
    results = [fixed_instance(n,q,t) for n,t,qmax in [(124,1,2),(922,1,3),(29696,128,3)]
               for q in range(1,qmax+1)]
    print(json.dumps(dict(scope="finite binary calibration; no hardware or training",
                          assay=test_bridge(), tiny=small, rank=fourier_check(),
                          constructions=results, corruption=corrupt_example(),
                          field_inverse_tests={str(k):field(k).size-1 for k in [4,5,7,10,12]},
                          result="PASS"), sort_keys=True, indent=2))


if __name__ == "__main__":
    run()
