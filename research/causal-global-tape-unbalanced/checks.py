"""Independent, standard-library exact tests. Run with assertions enabled."""
from collections import deque
from fractions import Fraction
from hashlib import sha256
from itertools import permutations, product
import json

if not __debug__:
    raise RuntimeError('Python assertions disabled')

C, S, H = range(3)


def machine(f):
    L = len(f)
    A, B = L, L+1
    D = [((i+1) % L, A if i==0 else (i+1) % L,
          1 if i==0 else A if i==L-1 else i) for i in range(L)]
    D += [(A, A, A), (B, B, B)]
    return D, list(map(int, f))+[1, 0]


def toy():
    # Truth bits in lexicographic order, from the specification directly.
    f, n = '1101', 5
    L = len(f)
    W, T, A, B = L+2, L+n, L, L+1
    D, out = machine(f)
    masks = [[0]*3 for _ in range(T)]
    allbits = (1 << (3**T))-1
    target = 0
    for i, x in enumerate(product(range(3), repeat=T)):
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
        m = 3**(T-j)
        sep = (1 << m)-1
        residual.append(len({(target >> (m*i)) & sep for i in range(3**j)}))
    assert residual[L:L+3] == [W]*3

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
                    i, j, k = d[z]
                    q[i] |= v & mask[0]
                    q[j] |= v & mask[1]
                    q[k] |= v & mask[2]
            st = q
        return st

    def decode(st):
        return sum(v for v,b in zip(st, out) if b)

    assert decode(run(D+[(1, B, 1)], W)) == target
    # a W+1st initial state cannot occur at time T
    assert run(D+[(1, B, 1)], W)[W] == 0
    good = 0
    weight = 0
    for tape in product((0, 1), repeat=T):
        ok = decode(run(D, 0, tape)) == target
        assert ok == (any(tape[1:L]) and not any(tape[L:]))
        if ok:
            good += 1
            weight += 4**(T-sum(tape))
    rho = Fraction(weight, 5**T)
    assert rho == (1-Fraction(4, 5)**(L-1))*Fraction(4, 5)**n

    # At a saturated L-cut relabel all names by the residual reference.
    # At L+1 the arbitrary bijection b determines the WHOLE stationary table.
    # A mixed final name rules out every decoder simultaneously.
    tested = 0
    for b in permutations(range(W)):
        d = [tuple(b[t] for t in row) for row in D]
        for s in range(W):
            st = run(d, s)
            assert any((v & target) and (v & (allbits ^ target)) for v in st)
            tested += 1
    return dict(L=L, n=n, W=W, words=3**T, tapes=2**T, good_tapes=good,
                success_at_p_one_fifth=str(rho), residual_counts=residual,
                normalized_table_initial_pairs=tested,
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
    cut, drop = 123, len(s)-11400
    u = s+s
    assert u[cut:cut+13] == u[cut+drop:cut+drop+13]
    q = u[cut+drop:cut+len(s)]
    i = (q+q).index('111')+1
    return q[i:]+q[:i]


def audit(f, r, n):
    L = len(f)
    W, A, B = L+2, L, L+1
    assert L >= 4 and L%2 == 0 and n >= r+2
    assert f[-1]+f[:2] == '111'
    u = f*((r+1)//L + 2)
    windows = {u[i:i+r+1] for i in range(L)}
    assert len(windows) == L and all(set(w) == {'0','1'} for w in windows)
    D, out = machine(f)
    assert {z for z,row in enumerate(D) if len(set(row)) == 1} == {A,B}
    assert {z for z,row in enumerate(D) if row[C] != row[S]} == {0}
    # From the non-S start BFS over every possible letter. The H loop at c1
    # allows exact padding; the first S reaches absorbing B in the target.
    q, dist = deque([1]), {1: 0}
    while q:
        v = q.popleft()
        for w in D[v]:
            if w not in dist:
                dist[w] = dist[v]+1
                q.append(w)
    assert D[1][H] == 1 and B not in dist
    assert len(dist) == W-1 and max(dist.values()) == dist[A] == L-1
    assert {y for row in D for y in row} == set(range(W))
    # Exact-depth suffix partition on the entire ternary transition graph.
    bits, sizes = out, {}
    for b in range(1,n+1):
        ids = {}
        bits = [ids.setdefault((bits[i], bits[j], bits[k]), len(ids)) for i,j,k in D]
        if b >= n-2:
            sizes[b] = len(ids)
            assert len(ids) == W
    return dict(L=L, n=n, W=W, T=L+n, distinct_windows=len(windows), window_size=r+1,
                first_nonshortcut_bright=1+dist[A], suffix_counts=sizes,
                color_sha256=sha256(f.encode('ascii')).hexdigest())


def compressed():
    f = short_cycle()
    c = audit(f, 13, 15)
    L, n, d = c['L'], c['n'], 1719
    assert L == 760*n
    den = d**(L+n-1)
    num = (d**(L-1)-(d-1)**(L-1))*(d-1)**n
    assert 100*num > 99*den and L*(den-num) >= den
    return dict(**c, p='1/1719', floor_success_times_10e12=10**12*num//den)


def check_marker():
    tests = []
    for K,t in [(1,2),(2,3),(10,2),(20,2)]:
        N = 2*t*K
        M = N+5
        f = ''.join('1' if j in (0,1,M-1,b+3) else '0' for b in range(N) for j in range(M))
        assert len(f) == K*(2*t*M)
        tests.append(audit(f, 2*M, 2*t*M))
    return tests


def cuts():
    # Exact integer endpoint tests; unrelated to any uncounted random samples.
    def lower(k):
        return 99**(k+1) > 4*100**k
    def upper(k):
        return (100*k)**k > 99**k*(k+1)**(k+1)
    assert lower(319) and not lower(320)
    assert upper(760) and not any(upper(k) for k in range(1,760))
    assert 9913**761*1000 < 999*13*10000**760
    assert 999**10*10000 < 9913*1000**10
    return dict(balanced_sufficient_last=319, limiting_family_first=760)


print(json.dumps(dict(exhaustive=toy(), compressed=compressed(), marker=check_marker(),
                      cut_comparisons=cuts()), indent=2, sort_keys=True))
