"""Independent finite stress tests of the projected continuation argument.

The tables between selected cuts are deliberately unrestricted. Synthetic
Bernoulli(1/3) masks, fair receipts, and one fixed query per run are used.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import json

from decoder import oracle, sign


class Fixture:
    """A reproducible deterministic table generator, not a randomness claim."""
    def __init__(self):
        self.x = 944269

    def pick(self, limit):
        self.x = (1664525*self.x + 1013904223) % 2**32
        return (self.x*limit) >> 32


def weights(m):
    return [1 << (m-x.bit_count()) for x in range(1 << m)]


def characters(m, q):
    return [[sign(oracle(x, y, 0, q)) for y in range(1 << m)]
            for x in range(1 << m)]


def table_gen(a, b, N, M, L, q, rng):
    A, B = 1 << a, 1 << b
    if rng is None:
        # Positive control: the boundary carries (pin, parity), and the
        # middle carries (pin, parity, moving); the query is fixed here.
        assert N == 2*A and M == N*B
        start = [2*p for p in range(A)]
        terminal = [[sign(oracle(s//2, z, s%2, q)) for z in range(A)] for s in range(N)]
        load = [[s*B+x for x in range(B)] for s in range(N)]
        feed = [[(t//B) ^ oracle(t%B, y, 0, q) for y in range(B)] for t in range(M)]
        return start, [(load, feed)]*L, terminal
    start = [rng.pick(N) for p in range(A)]
    terminal = [[sign(rng.pick(2)) for z in range(A)] for s in range(N)]
    blocks = []
    for _ in range(L):
        load = [[rng.pick(M) for x in range(B)] for s in range(N)]
        feed = [[rng.pick(N) for y in range(B)] for t in range(M)]
        blocks.append((load, feed))
    return start, blocks, terminal


def direct(a, b, q, start, blocks, terminal):
    w, d, A, B = weights(a), weights(b), 1 << a, 1 << b
    num = 0
    for p, z in product(range(A), repeat=2):
        for xy in product(range(B), repeat=2*len(blocks)):
            s = start[p]
            coeff = w[p]*sign(oracle(p, z, 0, q))
            for j, (load, feed) in enumerate(blocks):
                x, y = xy[2*j:2*j+2]
                coeff *= d[x]*sign(oracle(x, y, 0, q))
                s = feed[load[s][x]][y]
            num += coeff*terminal[s][z]
    return F(num, (A*3**a)*(B*3**b)**len(blocks))


def stress(a, b, N, M, L, q, rng, counts):
    A, B = 1 << a, 1 << b
    start, blocks, terminal = table_gen(a, b, N, M, L, q, rng)
    P, X = characters(a, q), characters(b, q)
    w, d = weights(a), weights(b)
    assert sum(w) == 3**a and sum(d) == 3**b
    topw = [F(sum(sorted(w, reverse=True)[:j]), 3**a) for j in range(A+1)]
    topd = [F(sum(sorted(d, reverse=True)[:j]), 3**b) for j in range(B+1)]
    scalar = (1+topd[min(M, B)])/2
    levels = [F(1, 5), F(1, 2), F(3, 4)]
    marked = {c: [] for c in levels}
    carry = {c: [F(1)]*A for c in levels}
    V, den = terminal, 1
    for h, (load, feed) in enumerate(reversed(blocks), 1):
        # Integer common denominator for the joint coefficients.
        D = A*B*den
        mx = [[0]*B for _ in range(A)]
        coeff = []
        for t in range(M):
            inc = [V[feed[t][y]] for y in range(B)]
            proj = [[sum(P[p][z]*row[z] for z in range(A)) for row in inc] for p in range(A)]
            C = [[sum(X[x][y]*proj[p][y] for y in range(B))
                  for x in range(B)] for p in range(A)]
            assert sum(v*v for row in C for v in row) == A*B*sum(v*v for row in inc for v in row)
            assert sum(v*v for row in C for v in row) <= D**2
            counts["joint_parseval"] += 1
            for p in range(A):
                for x in range(B):
                    mx[p][x] = max(mx[p][x], abs(C[p][x]))
            coeff.append(C)
        for c in levels:
            sets = [[x for x in range(B) if mx[p][x] > c*D] for p in range(A)]
            assert c*c*sum(map(len, sets)) <= M
            counts["support_budget"] += 1
            marked[c].append([len(row) for row in sets])
            for p in range(A):
                carry[c][p] *= F(sum(d[x] for x in sets[p]), 3**b)
        nxt = [[sum(d[x]*X[x][y]*V[feed[load[s][x]][y]][z]
                    for x in range(B) for y in range(B))
                for z in range(A)] for s in range(N)]
        V, den = nxt, den*3**b*B
        H = [[sum(P[p][z]*V[s][z] for z in range(A)) for p in range(A)] for s in range(N)]
        for s in range(N):
            for p in range(A):
                assert H[s][p] == sum(d[x]*coeff[load[s][x]][p][x] for x in range(B))
                counts["projection_commutes"] += 1
                g = F(abs(H[s][p]), A*den)
                assert g <= scalar**h
                for c in levels:
                    assert g <= c+(1-c)*carry[c][p]
                    counts["conditional_tail"] += 1
    score = F(sum(w[p]*H[start[p]][p] for p in range(A)), (3**a)*A*den)
    if rng is None:
        assert score == 1
        counts["exact_positive_controls"] += 1
    if a <= 2 and b <= 2 and L <= 3:
        assert score == direct(a, b, q, start, blocks, terminal)
        counts["direct_path_comparisons"] += 1
    for c in levels:
        for J in range(B):
            for K in range(A):
                if 2*M > c*c*K*(J+1):
                    continue
                hot = [p for p in range(A) if 2*sum(row[p] <= J for row in marked[c]) < L]
                assert len(hot) <= K
                prod = topd[J]**((L+1)//2)
                upper = c + (1-c)*(prod + (1-prod)*topw[K])
                assert abs(score) <= upper < 1
                counts["nontrivial_mixed_gates"] += 1
    counts["controllers"] += 1


def negative():
    # An ILLEGAL implementation sends the moving word through two labels
    # but bypasses them with (pin, accumulated parity). Its actual product
    # label count is 128, not two. Every bit of this hidden wire matters.
    a, b, L, M = 5, 1, 4, 2
    q = 1
    start, blocks, terminal = table_gen(a, b, 64, 128, L, q, None)
    assert direct(a, b, q, start, blocks, terminal) == 1
    c, K, J = F(1, 2), 8, 1
    assert 2*M <= c*c*K*(J+1)
    t = F(sum(sorted(weights(a), reverse=True)[:K]), 3**a)
    uk = F(2, 3)**((L+1)//2)
    cap = c+(1-c)*(uk+(1-uk)*t)
    assert cap < 1
    return dict(hidden_bits=6, claimed_middle_labels=M, actual_middle_labels=128,
                legal_upper_if_claim_true=str(cap), illegal_actual_gain="1")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    counts, rng = Counter(), Fixture()
    for a, b, q in product((1, 2, 3), (1, 2, 3), (0, 1)):
        for M, L in product((1, 2, 3, 9), (1, 3, 5)):
            stress(a, b, 5, M, L, q, rng, counts)
        stress(a, b, 2 << a, 2 << (a+b), 3, q, None, counts)
    print(json.dumps(dict(counts=counts, negative=negative()), indent=2, sort_keys=True))
