"""Independent, standard-library exact tests. Run with assertions enabled."""
from collections import deque
from fractions import Fraction
from hashlib import sha256
from itertools import permutations, product
import json

if not __debug__:
    raise RuntimeError('Python assertions disabled')

C, S = range(2)


def machine(f):
    L = len(f)
    A, B = L, L+1
    D = [((i+1) % L, A if i==0 else i) for i in range(L)]
    D += [(A, A), (B, B)]
    return D, list(map(int, f))+[1, 0]


def toy():
    # Truth bits in lexicographic order, from the specification directly.
    f, n = '11010', 5
    L = len(f)
    W, T, A, B = L+2, L+1+n, L, L+1
    D, out = machine(f)
    masks = [[0]*2 for _ in range(T)]
    allbits = (1 << (2**T))-1
    target = 0
    for i, x in enumerate(product(range(2), repeat=T)):
        b = 1 << i
        for j,a in enumerate(x):
            masks[j][a] |= b
        z = B if x[0] == S else 1
        for a in x[1:]:
            z = D[z][a]
        if out[z]:
            target |= b
    residual = []
    for j in range(T+1):
        m = 2**(T-j)
        sep = (1 << m)-1
        residual.append(len({(target >> (m*i)) & sep for i in range(2**j)}))
    assert residual[L+1:L+4] == [W]*3

    # Bit-parallel all-word replay: integer st[z] tracks the words at z.
    def run(d, s, resets=(0,)*T):
        st = [0]*len(d)
        st[s] = allbits
        for mask, reset in zip(masks, resets):
            q = [0]*len(d)
            for z, v in enumerate(st):
                if v == 0:
                    continue
                if reset and z == A:
                    q[B] |= v
                else:
                    i, j = d[z]
                    q[i] |= v & mask[0]
                    q[j] |= v & mask[1]
            st = q
        return st

    def decode(st):
        return sum(v for v,b in zip(st, out) if b)

    assert decode(run(D+[(1, B)], W)) == target
    # a W+1st initial state cannot occur at time T
    assert run(D+[(1, B)], W)[W] == 0
    good = 0
    weight = 0
    for tape in product((0, 1), repeat=T):
        ok = decode(run(D, 0, tape)) == target
        assert ok == (any(tape[1:L+1]) and not any(tape[L+1:]))
        if ok:
            good += 1
            weight += 4**(T-sum(tape))
    rho = Fraction(weight, 5**T)
    assert rho == (1-Fraction(4, 5)**L)*Fraction(4, 5)**n

    # At a saturated (L+1)-cut relabel all names by the residual reference.
    # At L+2 the arbitrary bijection b determines the WHOLE stationary table.
    # A mixed final name rules out every decoder simultaneously.
    # Independently enumerate all automorphisms of U = D_C^{-1} D_S.
    inverse = {v[C]:i for i,v in enumerate(D)}
    U = [inverse[row[S]] for row in D]
    autos = [b for b in permutations(range(W))
             if all(U[b[i]] == b[U[i]] for i in range(W))]
    assert autos == [tuple(range(W))]
    tested = 0
    for b in permutations(range(W)):
        d = [tuple(b[t] for t in row) for row in D]
        for s in range(W):
            st = run(d, s)
            assert any((v & target) and (v & (allbits ^ target)) for v in st)
            tested += 1
    return dict(L=L, n=n, W=W, words=2**T, tapes=2**T, good_tapes=good,
                success_at_p_one_fifth=str(rho), residual_counts=residual,
                commuting_permutations=len(autos), normalized_table_initial_pairs=tested,
                normalized_triples_ruled_out=tested*2**W)


def short_cycle():
    # Generate a binary Euler tour without the two constant self-loops,
    # then splice at matching 13-bit contexts. No trust in this generator:
    # the complete shorter output is checked from scratch below.
    m = 1 << 13
    edge = [[0, 1] if (v ^ ((10*(v+1)) >> 11)) & 1 else [1, 0] for v in range(m)]
    edge[0], edge[-1] = [1], [0]
    stack, rev = [0], []
    while stack:
        v = stack[-1]
        if edge[v]:
            stack.append((2*v+edge[v].pop()) % m)
        else:
            rev.append(stack.pop() & 1)
    s = ''.join(map(str, rev[-2::-1]))
    assert len(s) == 16382
    cut, drop = 458, len(s)-11393
    u = s+s
    assert u[cut:cut+13] == u[cut+drop:cut+drop+13]
    q = u[cut+drop:cut+len(s)]
    i = (q+q).index('11')
    return q[i:]+q[:i]


def audit(f, r, n):
    L = len(f)
    W, A, B = L+2, L, L+1
    assert L >= 4 and n >= r+2
    assert f[:2] == '11'
    u = f*((r+1)//L + 2)
    windows = {u[i:i+r+1] for i in range(L)}
    assert len(windows) == L and all(set(w) == {'0','1'} for w in windows)
    D, out = machine(f)
    assert {z for z,row in enumerate(D) if len(set(row)) == 1} == {A,B}
    assert {z for z,row in enumerate(D) if row[C] == row[S]} == {A,B}
    inverse = {v[C]:i for i,v in enumerate(D)}
    assert len(inverse)==W
    assert [inverse[row[S]] for row in D] == [A]+list(range(L-1))+[A,B]
    # From the non-S start BFS over every possible letter. The S loop at c1
    # allows exact padding; the first S reaches absorbing B in the target.
    q, dist = deque([1]), {1: 0}
    while q:
        v = q.popleft()
        for w in D[v]:
            if w not in dist:
                dist[w] = dist[v]+1
                q.append(w)
    assert D[1][S] == 1 and B not in dist
    assert len(dist) == W-1 and max(dist.values()) == dist[A] == L
    assert {y for row in D for y in row} == set(range(W))
    # Exact-depth suffix partition on the entire binary transition graph.
    bits, sizes = out, {}
    for b in range(1,n+1):
        ids = {}
        bits = [ids.setdefault((bits[i], bits[j]), len(ids)) for i,j in D]
        if b >= n-2:
            sizes[b] = len(ids)
            assert len(ids) == W
    return dict(L=L, n=n, W=W, T=L+1+n, distinct_windows=len(windows), window_size=r+1,
                first_nonshortcut_bright=1+dist[A], suffix_counts=sizes,
                color_sha256=sha256(f.encode('ascii')).hexdigest())


def compressed():
    f = short_cycle()
    c = audit(f, 13, 15)
    L, n, d = c['L'], c['n'], 1719
    assert L+1 == 11394 and n == 15
    den = d**(L+n)
    num = (d**L-(d-1)**L)*(d-1)**n
    assert 100*num > 99*den and (L+1)*(den-num) >= den
    return dict(**c, p='1/1719', floor_success_times_10e12=10**12*num//den)


def check_marker():
    tests = []
    for K,t,s in [(1,2,7),(2,3,4),(10,2,1),(20,2,1)]:
        N = t*K+1
        M = (t+s)*K-1
        f = ''.join('1' if j in (0,1,M-1,b+3) else '0' for b in range(N) for j in range(M))
        assert len(f)+1 == K*(t*M+t+s)
        tests.append(audit(f, 2*M, t*M+t+s))
    return tests


def cuts():
    # Exact integer endpoint tests; unrelated to any uncounted random samples.
    def lower(k):
        return 99**(k+1) > 4*100**k
    def upper(k):
        return (100*k)**k > 99**k*(k+1)**(k+1)
    assert lower(319) and not lower(320)
    assert upper(760) and not any(upper(k) for k in range(1,760))
    assert 9912**761*1000 < 999*13*10000**760
    assert 999**10*10000 < 9913*1000**10
    # Exact comparison at aspect 11392/15; see the scoped argument in README.
    assert (100*11392)**11392 * 15**15 < 99**11392 * 11407**11407
    assert all(15*(2**(n-1)+n-1) <= 11392*n for n in range(2,15))
    return dict(balanced_sufficient_last=319, limiting_family_first=760,
                ring_minimum_under_three_cuts=11395)


print(json.dumps(dict(exhaustive=toy(), compressed=compressed(), marker=check_marker(),
                      cut_comparisons=cuts()), indent=2, sort_keys=True))
