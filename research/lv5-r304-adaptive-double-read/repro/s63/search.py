"""Search the three-interior paths in supplement 63, without loading paths.json.
The LP proposes coefficients. The last step uses the standalone rational checker.
Run from the research directory with Python, NumPy and SciPy.
"""
import itertools as it
import math
import sys
import json
from contextlib import redirect_stdout
from functools import lru_cache
from itertools import product
import numpy as np
from scipy import optimize as opt
from paths import verify, catalogue, REMAIN
Q3, R3 = (0.452635694307432, 0.283617917258345)
C3 = math.sqrt(1 + Q3 * Q3 + 2 * Q3 * R3 * R3)

def bit(M, i):
    return M >> i & 1
roles = {'P': (1, 2), 'B': (2, 2), 'R': (2, 4), 'T': (3, 228), 'M': (3, 226), 'N': (3, 46), 'D': (3, 184), 'I': (3, 116), 'A': (2, 8), 'X': (2, 6), 'U': (3, 78)}
bounds = {'P': (188, 203, 133, 190, 56, 113, 476), 'B': (126, 201, 23, 169, 0, 113, 469), 'A': (115, 150, 2, 64, 53, 113, 326), 'X': (223, 272, 196, 283, 45, 113, 668), 'T': (128, 236, 26, 227, 0, 113, 566), 'U': (184, 280, 115, 310, 0, 113, 690)}
for codes in ['BR', 'TMD', 'UNI']:
    for letter in codes[1:]:
        bounds[letter] = bounds[codes[0]]

@lru_cache(None)
def trees(d):
    full = (1 << (1 << d)) - 1
    ports = [sum(((m >> j & 1) << m for m in range(1 << d))) for j in range(d)]
    unary = [0, full] + ports + [full ^ i for i in ports]
    return sorted(set([a & c | (full ^ a) & b for a, b, c in it.product(ports, unary, unary)] + unary))

def exterior_states(rl, rr, shared=None):
    dl, drl = roles[rl]
    dr, drr = roles[rr]
    if shared is None:
        shared = tuple(range(dl - 1, dl + dr - 2))
    n = max([dl - 2, *shared]) + 1
    st = np.arange(4 << n)
    x = st & 1
    z = st >> 1 & 1
    ext = [st >> 2 + i & 1 for i in range(n)]
    ll = st >> 2 & (1 << dl - 1) - 1
    hr = sum(((1 << i) * ext[t] for i, t in enumerate(shared))) if shared else x * 0
    return (x, z, ext, ll, hr, dl, drl, dr, drr)

def initial_rows(rl, rr, shared=None, seq=(2, 4, 2)):
    x, z, ext, ll, hr, dl, drl, dr, drr = exterior_states(rl, rr, shared)
    p = np.zeros_like(x, dtype=float)
    num = np.zeros((2, 3, len(x)))
    for inn in it.product(range(2), repeat=len(seq)):
        w = (x, *inn, z)
        f = bit(drl, inn[0] + 2 * ll)
        g = bit(drr, inn[-1] + 2 * hr)
        v = Q3 ** sum(inn) * R3 ** ((f ^ x) + (g ^ z) + sum((u ^ bit(a, w[j] + 2 * w[j + 2]) for j, (u, a) in enumerate(zip(inn, seq))))) / C3 ** len(inn)
        p += v
        num += v * np.array([[x, f, x ^ f], [z, g, z ^ g]])
    rows = {}
    tags = []
    cond = num / p
    for i, let in enumerate([rl, rr]):
        bd = bounds[let]
        for j, v in enumerate(cond[i]):
            rows['c', i, 2 * j] = 0.001 * bd[2 * j] - v
            rows['c', i, 2 * j + 1] = v - 0.001 * bd[2 * j + 1]
        rows['c', i, 6] = cond[i].sum(axis=0) - 0.001 * bd[6]
    for j, v in enumerate(ext):
        rows['b', j, 0] = 0.115 - v
        rows['b', j, 1] = v - 0.283

    def menu(z, y, other, d, withnew=1):
        out = {}
        for m in trees(d if withnew else d - 1):
            vv = bit(m, 2 * other[None, :] + np.arange(2)[:, None] if withnew else np.stack([other, other]))
            for b in range(2):
                out['k', m, b] = Q3 ** ((1 - 2 * z) * b) * R3 ** (z ^ vv)
        for k in range(4):
            arr = (z == (k if k < 2 else y ^ k - 2)) * C3 / Q3 ** z
            out['d', k] = np.stack([arr, arr])
        return out
    pair = x + 2 * z
    for d0 in [0, 1]:
        M = menu(x, z, ll, dl, d0)
        N = menu(z, x, hr, dr, d0)
        for j in [0, 1, 2, 3]:
            rows['y', j] = np.where(pair == j, C3 ** 2 / Q3 ** (x + z) / p, 0.0) - 1.0
        cases = list(range(16)) if d0 else [-1]
        t0 = np.array([bit(m, pair) for m in cases])
        t = np.stack([R3 ** t0, Q3 * R3 ** (1 - t0)], axis=1) / C3 if d0 else (0.5 + 0 * t0[:, None, :]).repeat(2, axis=1)
        tags.append((list(M), list(N), cases, np.stack(list(M.values())), np.stack(list(N.values())), t / p))
    return (rows, tags, p)

def hidden_columns(rl, rr, shared, seq):
    x, z, ext, ll, hr, dl, drl, dr, drr = exterior_states(rl, rr, shared)
    p = np.zeros_like(x, dtype=float)
    num = np.zeros((len(seq), 3, len(x)))
    y = np.stack(list(it.product(range(2), repeat=len(seq))))[:, :, None] + np.zeros_like(x)
    w = np.concatenate([np.broadcast_to(x, (len(y), 1, len(x))), y, np.broadcast_to(z, (len(y), 1, len(x)))], axis=1)
    v1 = bit(drl, w[:, 1] + 2 * ll)
    v2 = bit(drr, w[:, -2] + 2 * hr)
    f = np.stack([bit(a, w[:, j] + 2 * w[:, j + 2]) for j, a in enumerate(seq)], axis=1)
    v = Q3 ** y.sum(axis=1) * R3 ** ((v1 ^ x) + (v2 ^ z) + (y ^ f).sum(axis=1)) / C3 ** len(seq)
    p = v.sum(axis=0)
    M = np.stack(np.broadcast_arrays(x, z, *ext, *[y[:, j] for j in range(len(seq))]))
    G = np.stack([v1, v2, *[v * 0 for _ in ext], *[f[:, j] for j in range(len(seq))]]).astype(int)
    return (M, G, v / p)

def partial_deletions(rows, tags, p, rl, rr, shared, seq):
    M, G, v = hidden_columns(rl, rr, shared, seq)
    for j, u in enumerate(seq, start=len(M) - len(seq)):
        bd = bounds['B' if u in (2, 4) else 'A']
        labels = []
        for w, V in enumerate([M[j], G[j], M[j] ^ G[j]]):
            val = (V * v).sum(axis=0)
            rows['a', j, 2 * w] = bd[2 * w] * 0.001 - val
            rows['a', j, 2 * w + 1] = val - bd[2 * w + 1] * 0.001
            labels.append(val)
        rows['a', j, 6] = sum(labels) - bd[6] * 0.001
    n = len(M)
    inv = C3 * Q3 ** (-M) * R3 ** (-(G ^ M))
    inv[2:n - len(seq)] = C3 * Q3 ** (-M[2:n - len(seq)])
    for ix in range(1, 1 << n):
        if ix.bit_count() > 4 or not ix & (1 << n) - 1 - (1 << n - 3) + 4:
            continue
        s = [j for j in range(n) if ix >> j & 1]
        arr = np.prod(inv[s], axis=0) * v
        w = sum((M[j] << r for r, j in enumerate(s)))
        for k in range(1 << len(s)):
            row = (arr * (w == k)).sum(axis=0) - 1
            if row.max() > 1e-08:
                rows['const', tuple(s), k] = row
q, r, c = (Q3, R3, C3)
alphabet = (0, 1, 2, 4, 8, 10, 12)

def mat(m):
    U = np.zeros((4, 4))
    for x, y, z in product(range(2), repeat=3):
        U[2 * x + y, 2 * y + z] = q ** y * r ** (y ^ m >> x + 2 * z & 1) / c
    return U

def path(ms):
    V = np.eye(4)
    for m in ms:
        V = V @ mat(m)
    return V.ravel()

@lru_cache(None)
def catalog(n):
    seq = [p for j in range(n % 2, n + 1, 2) for p in product(alphabet, repeat=j)]
    return (np.stack([path(p) for p in seq]), seq)

def menu(z, L, t, odd):
    h = np.arange(2)
    out = {}
    for k in (0, 2, 3, 6):
        a = {0: h, 2: 0 * h, 3: 0 * h + 1, 6: 1 - h}[k]
        g = L[:, None] >> a & 1
        for b in range(2):
            out['w', k, b] = q ** ((1 - 2 * z[:, None]) * b) * r ** (z[:, None] ^ g)
    if not odd:
        for a, b in product(range(2), repeat=2):
            u = L >> (t ^ a) & 1 ^ z
            val = r ** u * q ** ((1 - 2 * z) * b)
            out['b', a, 0, b] = np.stack([val, val], axis=1)
    for i in range(4 if odd else 2):
        val = (z == (i if i < 2 else t ^ i & 1)) * c / q ** z
        out['d', i] = np.stack([val, val], axis=1)
    return out

def add_path_oracle(rows, tags, p, rl, rr, shared, seq, full=False):
    partial_deletions(rows, tags, p, rl, rr, shared, seq)
    x, z, ext, ll, hr, dl, drl, dr, drr = exterior_states(rl, rr, shared)
    L = menu(x, drl >> 2 * ll & 3, z, True)
    N = menu(z, drr >> 2 * hr & 3, x, True)
    U, seqs = catalog(len(seq))
    T = []
    acts = []
    j = np.arange(4)
    for u, X in L.items():
        X = X[:, j % 2] * (j // 2 == x[:, None])
        for v, Y in N.items():
            if u[0] == v[0] == 'd' and min(u[1], v[1]) >= 2:
                continue
            Y = Y[:, j // 2] * (j % 2 == z[:, None])
            acts.append((u, v))
            T.append((X[:, :, None] * Y[:, None, :]).reshape(len(x), 16))
    T = np.stack(T) / p[None, :, None]
    assert np.max(abs(T[0] @ path(seq) - 1)) < 1e-10

    def more(mu):
        vals = T.transpose(0, 2, 1) @ mu @ U.T
        pick = vals.argmax(axis=1)
        cnt = 0
        for i in np.argsort(-vals.max(axis=1)):
            k = pick[i]
            if vals[i, k] < 1.00000005:
                break
            key = ('tr', seqs[k], *acts[i])
            if key not in rows:
                rows[key] = T[i] @ U[k] - 1
                cnt += 1
                if cnt >= 25:
                    break
        return cnt
    tags.append(more)

def solve(rl, rr, shared=None, seq=(2, 4, 2), verb=False, bonus=None):
    rows, tags, p = initial_rows(rl, rr, shared, seq)
    if bonus:
        bonus(rows, tags, p, rl, rr, shared, seq)
    for k in range(60):
        M = np.stack(list(rows.values()))
        n = len(p)
        res = opt.linprog(np.r_[np.zeros(n), 1.0], np.c_[M, -np.ones(len(M))], np.zeros(len(M)), np.r_[np.ones(n), 0.0][None, :], [1], bounds=[(0, None)] * n + [(None, None)])
        assert res.success
        if res.fun > 1e-07:
            witness = {a: float(w) for a, w in zip(rows, -res.ineqlin.marginals) if w > 1e-10}
            if verb:
                print(rl, rr, k, round(res.fun * 1000000.0), len(witness))
            return (res.fun, witness)
        cnt = 0
        for item in tags:
            if callable(item):
                cnt += item(res.x[:-1])
                continue
            lm, ln, cases, Am, Bm, t = item
            for code, T in zip(cases, t):
                e = (Am * (T * res.x[:-1])).reshape(len(Am), -1) @ Bm.reshape(len(Bm), -1).T
                for _ in range(5):
                    i, j = np.unravel_index(e.argmax(), e.shape)
                    if e[i, j] <= 1.00000002:
                        break
                    if lm[i][0] == ln[j][0] == 'd' and lm[i][1] > 1 and (ln[j][1] > 1):
                        e[i, j] = 0.0
                        continue
                    cnt += 1
                    rows['o', code, lm[i], ln[j]] = (Am[i] * T * Bm[j]).sum(axis=0) - 1
                    e[i, j] = 0.0
        if not cnt:
            break
    if verb:
        print(rl, rr, 'FAIL', k, round(res.fun * 1000000.0), res.x[:-1].round(3))
    return (res.fun, res.x[:-1])

def add_exterior_oracle(rows, tags, p, rl, rr, shared, seq):
    add_path_oracle(rows, tags, p, rl, rr, shared, seq)
    x, z, ext, ll, hr, dl, drl, dr, drr = exterior_states(rl, rr, shared)
    n = len(ext)
    choices = []
    multipliers = []
    for dead in range(1, 1 << n):
        delset = [i for i in range(n) if dead >> i & 1]
        keep = [i for i in range(n) if not dead >> i & 1]
        opts = [(x * 0, 0), (x * 0 + 1, 1)] + [(ext[j] ^ b, 2 * j + 2 + b) for j in keep for b in range(2)]
        for values in it.product(opts, repeat=len(delset)):
            v = np.ones(len(x))
            for j, (bit, b) in zip(delset, values):
                v *= (ext[j] == bit) * C3 / Q3 ** ext[j]
            if np.max(v) == 0:
                continue
            choices.append(tuple(((i, b[1]) for i, b in zip(delset, values))))
            multipliers.append(v)
            rows['pro', choices[-1]] = v - 1.0
    U = np.stack(multipliers)

    def more(mu):
        cnt = 0
        for item in tags[:2]:
            lm, ln, cases, Am, Bm, t = item
            if len(cases) > 1:
                continue
            a = Am[:, 0, :]
            b = Bm[:, 0, :]
            O = np.stack([a[i] * b[j] / p for i in range(len(a)) for j in range(len(b)) if not (lm[i][0] == ln[j][0] == 'd' and lm[i][1] >= 2 and (ln[j][1] >= 2))])
            acts = [(lm[i], ln[j]) for i in range(len(a)) for j in range(len(b)) if not (lm[i][0] == ln[j][0] == 'd' and lm[i][1] >= 2 and (ln[j][1] >= 2))]
            mat = U * mu @ O.T
            for _ in range(15):
                i, j = np.unravel_index(mat.argmax(), mat.shape)
                if mat[i, j] <= 1.0000001:
                    break
                key = ('pro2', choices[i], *acts[j])
                if key not in rows:
                    rows[key] = U[i] * O[j] - 1
                    cnt += 1
                mat[i, j] = 0.0
        return cnt
    tags.append(more)

def generate():
    records = []
    for names, shared in catalogue():
        a, b = names
        val, h = solve(a, b, shared, bonus=add_path_oracle)
        if val <= 1e-07:
            val, h = solve(a, b, shared, bonus=add_exterior_oracle)
        if val <= 1e-07:
            print('unseparated', names, shared, file=sys.stderr)
            continue
        if (names, shared) in REMAIN:
            raise RuntimeError(('additional case, check separately', names, shared))
        terms = [[k, round(w * 10 ** 11)] for k, w in h.items() if w > 5e-12]
        records.append([names, shared, terms])
    with redirect_stdout(sys.stderr):
        verify(records)
    return records
if __name__ == '__main__':
    print(json.dumps(generate(), separators=(',', ':')))
