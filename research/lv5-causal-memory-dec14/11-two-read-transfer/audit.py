"""Finite, independent rational cross-check of the two-read transition kernel.
Not a proof of an infinite-horizon or an undecidability result.
Run: python3 -B audit.py.  No file writes or network access.
"""
from fractions import Fraction as Q
from functools import reduce
from itertools import product

BITS = (0, 1)
XY = tuple(product(BITS, repeat=2))
ROWS = tuple(product(XY, repeat=2))
REPORTS = tuple(product(XY, repeat=4))
CUT = Q(3, 1024)
ANCHOR = Q(-3, 8)
N = 7
U = (Q(1, N),) * N
J = range(N)


def score_table(d, commands):
    # Compute from the physical channel, without invoking the normal-form formula.
    risk = {x: {t: [Q(), Q()] for t in XY} for x in XY}
    for z, y in XY:
        r, b = commands[z]
        mass = Q()
        for i, j in XY:
            pz = Q(3, 4) if z == i else Q(1, 4)
            py = Q(1, 2)
            if r == i:
                py += (1 if y == j else -1) * (Q(1, 4) + b*d/32)
            assert Q(7, 32) <= py <= Q(25, 32)
            weight = pz*py/4
            mass += weight
            for t in XY:
                risk[(z, y)][t][0] += weight*(t[0] != i)
                risk[(z, y)][t][1] += weight*(t[1] != j)
        assert mass == Q(1, 4)
    return risk


def all_rows(d):
    # 4^2 probe pairs * 4^4 joint decoder tables covers arbitrary answer coupling.
    scores = []
    for commands in ROWS:
        mat = score_table(d, commands)
        for out in REPORTS:
            q = tuple(sum(mat[a][b][c] for a, b in zip(XY, out)) for c in BITS)
            scores.append((commands, out, q))
    opt = tuple(min(q[i] for _, _, q in scores) for i in BITS)
    assert any(q == opt for _, _, q in scores)
    assert opt == (Q(1, 4), Q(1, 2) - Q(3, 4)*(Q(1, 4) + max(d, 0)/32))
    valid = {}
    bad = []
    static = []
    for cmds, out, q in scores:
        gap = max(v-ref for v, ref in zip(q, opt))
        if cmds[0][0] == cmds[1][0]:
            static.append(q[1]-opt[1])
        if gap < Q(1, 16):
            assert out == XY and all(cmds[z][0] == z for z in BITS)
            assert gap == Q(3, 256)*sum(max(d*(1-2*b), 0) for _, b in cmds)
            valid[cmds] = gap
        else:
            bad.append(gap)
    assert len(scores) == 4096 and len(valid) == 4 and len(bad) == 4092
    assert min(static) >= Q(1, 16)
    print('kernel', d, 'rows', len(scores), 'admissible', len(valid), 'other_min', min(bad),
          'fixed_route_min_V', min(static), 'reference', *opt)
    return valid


def two_stops():
    reset = all_rows(ANCHOR)
    for d in (Q(), Q(13, 112), Q(1, 8), Q(5, 28), Q(1, 8) + Q(1, 2**265)):
        here = all_rows(d)
        for m, k in product((1, 2), (2, 3, 4)):
            # Two different histories; with two old names we can remember the flag,
            # while each intermediate command must work globally. For normalized
            # rows, a repeated command always has the same z and suffix outputs.
            best = min(max(v1, v2)
                       for a, v1 in reset.items() for b, v2 in here.items()
                       if (m > 1 or a == b) and len(set(a) | set(b)) <= k)
            predicted = Q(3, 256)*d*(2 if m == 1 or k == 2 else 4-k)
            assert best == predicted
            print('two-stop', d, 'mkl', m, k, 4, 'best', best, 'fits', best <= CUT)


def check(M):
    assert min(map(min, M)) > 0
    assert all(sum(r) == 1 for r in M) and all(sum(c) == 1 for c in zip(*M))
    return M


def update(p, M):
    return tuple(sum(p[i]*M[i][j] for i in J) for j in J)


def shrink(p, M):
    return tuple((a+b)/2 for a, b in zip(U, update(p, M)))


def perm(k):
    return check(tuple(tuple((Q(int((i+k) % N == j))+U[j])/2 for j in J) for i in J))


def six():
    # Test trajectories, not the matrices of the external theorem.
    # Include a reset and the empty history in the word pool.
    alph = tuple(perm(k) for k in range(1, 7)) + (None,)
    p = tuple(Q(2**i, 127) for i in J)
    count = 0
    for m in range(5):
        for w in product(alph, repeat=m):
            x = reduce(lambda state, a: U if a is None else shrink(state, a), w, p)
            if None in w:
                assert x == U
            else:
                y = reduce(update, w, p)
                assert all((a-b)*2**m == c-b for a, b, c in zip(x, U, y))
            count += 1
    assert count == 2801
    print('six permutations + reset, trajectories', count)


def finite_rays():
    # 7 signed accepting rays, one cyclic letter, first acceptance at card-1.
    M = perm(1)
    p = tuple(Q(int(i == 1)) for i in J)
    reached = []
    for n in range(15):
        assert all(p[j]-U[j] == (Q(j == (1+n) % 7)-U[j]) / 4**n for j in J)
        if p[0] > U[0]:
            reached.append(n)
        p = shrink(p, M)
    assert reached == [6, 13]
    print('positive finite-ray bound, first breach', min(reached), 'with 7 directions')


def late():
    v = (1, -1, 0, 0, 0, 0, 0)
    w = (1, 1, -2, 0, 0, 0, 0)
    M = check(tuple(tuple(U[j] + Q(v[i]*v[j], 8) + Q(w[i]*w[j], 48)
                          for j in J) for i in J))
    b = Q(1, 32)
    for t in (1, 2, 8, 16, 32, 64):
        a = b / 2**(t-1)
        p = tuple(U[j] + a*v[j] - b*w[j] for j in J)
        assert min(p) > 0 and sum(p) == 1
        gaps = []
        for n in range(t+8):
            z = p[0] - U[0]
            assert z == a/8**n - b/16**n
            g = Q(3, 128)*(Q(1, 8) + z/16) - CUT
            assert (g > 0) == (n >= t) and (g == 0) == (n == t-1)
            gaps.append(g)
            p = shrink(p, M)
        assert gaps[t] == max(gaps) == Q(3, 2048)*b / 16**t
        print('unary', 'first_breach', t, 'excess_over_cap', gaps[t],
              'binary64_sees_breach', float(CUT + gaps[t]) > float(CUT))
    assert float(CUT + gaps[64]) == float(CUT)


if __name__ == '__main__':
    two_stops()
    six()
    finite_rays()
    late()
    print('PASS: exact finite checks only')
