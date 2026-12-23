"""Search for dual witnesses for Supplement 66. Run with one BLAS thread.
The integer verifier does not use this program or the optimizer.
Specify an unused output file as the only argument.
"""
import itertools as it, time, math, numpy as np, scipy.optimize as opt
Q_WEIGHT = 0.452635694307432
R_WEIGHT = 0.283617917258345
c_norm = (1 + Q_WEIGHT ** 2 + 2 * Q_WEIGHT * R_WEIGHT ** 2) ** 0.5
bounds = {'P': (188, 203, 133, 190, 56, 113, 476), 'B': (126, 201, 23, 169, 0, 113, 469), 'T': (128, 236, 26, 227, 0, 113, 566), 'U': (184, 280, 115, 310, 0, 113, 690)}
import json, sys
import verify

# Local prediction changes and substitutions, evaluated on all columns.
def menus(kind='**BB', hi=0):
    ksx = lambda k: [0] if k == 'P' else [0, 1] if k == 'B' else [0, 1, 2]
    ksy = lambda k: [0] if k == 'B' else [0, 1]
    x, u, y, v, i, j, a, b = np.array(list(it.product([0, 1], [0, 1], [0, 1], [0, 1], ksx(kind[0]), ksx(kind[1]), ksy(kind[2]), ksy(kind[3]))), int).T
    c = (i > 0).astype(int)
    d = (j > 0).astype(int)
    C = (i == 2).astype(int)
    D = (j == 2).astype(int)
    n = len(x)
    M = np.array([x, u, y, v])
    F = np.array([(1 - c) * y + C, (1 - d) * v + D, (1 - u) * x + u * a, (1 - x) * u + x * b])
    E = M ^ F
    rows = {}
    for l, k in enumerate(kind):
        bd = bounds.get(k)
        if bd is None:
            if k == 'L':
                bd = (126, 236, 23, 227, 0, 113, 566)
            else:
                bd = (126, 280, 23, 310, 0, 113, 690)
        for h, w in enumerate([M[l], F[l], E[l]]):
            for p, val0 in enumerate([0.001 * bd[h * 2] - w, w - 0.001 * bd[h * 2 + 1]]):
                if max(val0) > 1e-09:
                    rows['m', l, 2 * h + p] = val0
        rows['m', l, 6] = M[l] + F[l] + E[l] - 0.001 * bd[6]
    for l, w in enumerate([c, d, a, b]):
        if kind[l] in ('P', '*') and l < 2:
            continue
        if l >= 2 and kind[l] == 'B':
            continue
        val0 = w if l < 2 or kind[l] == 'T' else 1 - w
        if l >= 2 and kind[l] == '*':
            continue
        rows['p', l, 0] = 0.115 - val0
        rows['p', l, 1] = val0 - 0.283
    const = np.array([C, D])
    base = [c, d, a, b]
    menus = []
    for l in range(4):
        ports = (y, v, c, d) if l < 2 else (x, u, a, b)
        T = {('f',): F[l], ('z',): x * 0}
        for h, z in enumerate(ports):
            T['r', h] = z
        for h in range(4 if hi else 2):
            for o in range(4 if hi else 2):
                if h == o:
                    continue
                T['b', h, o] = ports[h] * (1 - ports[o])
                if h < o:
                    T['a', h, o] = ports[h] * ports[o]
                    T['x', h, o] = ports[h] ^ ports[o]
        if l < 2:
            for h in range(2):
                T['k', h] = (1 - base[l]) * ports[h] + const[l]
        seen = set()
        keep = {}
        de = {}
        for k, z in T.items():
            t = z.tobytes()
            if t not in seen:
                keep[k] = R_WEIGHT ** ((M[l] ^ z) - E[l])
                seen.add(t)
        cv = c_norm / Q_WEIGHT ** M[l] / R_WEIGHT ** E[l]
        for h in range(4):
            de['d', h] = cv * (M[l] == (h if h < 2 else M[l ^ 1] ^ h - 2))
        for j, A in enumerate([a, b] if l < 2 else [c, d]):
            for h in range(2):
                de['J', j, h] = cv * (M[l] == A ^ h)
        menus.append((keep, de))
    return (rows, menus, n, M, F, E, (c, d, a, b))

def join_bank(menus, m=0, subset=None, ext=False):
    k = 2 * m
    L, R = menus[k:k + 2]
    HH = []
    V = []
    for ld, rd in it.product(range(2), repeat=2):
        for (l, v), (r, w) in it.product(L[ld].items(), R[rd].items()):
            if ld == rd == 1 and (l[0] == 'd' and l[1] > 1 or (r[0] == 'd' and r[1] > 1)):
                continue
            if subset and (not subset(l, r)):
                continue
            HH.append((l, r))
            V.append(v * w)
    return (HH, np.stack(V))

def initial(z, lv=0):
    rows, M, n, _, _, E = z[:6]
    for i, mm in enumerate(M):
        for k, v in {**mm[0], **mm[1]}.items():
            if k[0] == 'f':
                continue
            rows['op', *tuple((k if l == i else ('f',) for l in range(4)))] = v - 1
    for i, j in it.combinations(range(4), 2):
        for a in range(2):
            for b in range(2):
                k = ('d', a)
                l = ('d', b)
                ops = tuple((k if h == i else l if h == j else ('f',) for h in range(4)))
                rows['op', *ops] = M[i][1][k] * M[j][1][l] - 1
    for i, j in [(0, 2), (1, 3)]:
        op = tuple((('r', h % 2) if h in (i, j) and ('r', h % 2) in M[h][0] else ('f',) for h in range(4)))
        rows['op', *op] = M[i][0][op[i]] * M[j][0][op[j]] - 1

def single_pin(A, kind, cols, V, base, mode=1):
    acts = list(cols)
    pp = [V]
    for i in range(2):
        k = kind[2 + i] if base == 0 else kind[i]
        if base == 0 and k in 'B*' or (base == 2 and k in 'P*L'):
            continue
        p = A[-1][2 + i if base == 0 else i]
        if k == 'U' and base == 0:
            p = 1 - p
        score = c_norm / Q_WEIGHT ** p
        for h in range(6):
            if h >= 2 and (not mode):
                continue
            p0 = h if h <= 1 else A[3][base + (h // 2 - 1)] ^ h % 2
            pay = score * (p == p0)
            ids = [l for l, v in enumerate(cols) if h < 2 or v[h // 2 - 1][0] not in ('J', 'd')]
            arr = V[ids] * pay[None, :]
            uidx = np.where(arr.max(1) > 1.0 + 1e-08)[0]
            pp.append(arr[uidx])
            acts.extend([(*cols[ids[j]], ('out', base, i, h)) for j in uidx])
    VV = np.vstack(pp)
    kt = np.sort(np.unique(VV, axis=0, return_index=True)[1])
    return ([acts[i] for i in kt], VV[kt])

# A free coordinate may be fixed. Otherwise average over its Gibbs kernel.
def faces(h, k):
    return np.array([[float(t is not None) for t in ray] for ray in verify.rays(h, k)])

def distinct_pins(z, kind, cols, V, base, repeat=False, simple=1, lc=1):
    a, b = z[-1][2:] if base == 0 else z[-1][:2]
    sols = list(cols)
    arrs = [V]

    def eligible(row):
        return all((k[0] in 'fdJ' for k in row)) if simple == 2 else any((k[0] in 'dJ' for k in row)) if simple else True
    ids = np.array([i for i, v in enumerate(cols) if eligible(v)])

    def put(score, labels, ix):
        Q = V[ix] * score[None, :]
        use = np.where(Q.max(1) > 1.0 + 1e-07)[0]
        sols.extend([(*cols[ix[h]], *labels) for h in use])
        arrs.append(Q[use])
    for i, p in enumerate([a, b]):
        for g in range(2):
            put((p == g) * (c_norm / Q_WEIGHT ** g), [('out', base, i, g)], ids)
        if lc and (not repeat):
            for s in range(2):
                u = [h for h in ids if all((k[0] != 'J' or k[1] != i for k in cols[h]))]
                put((p == [b, a][i] ^ s) * c_norm / Q_WEIGHT ** p, [('alias', base, i, s)], u)
    if not repeat:
        for i, j in it.product(range(2), repeat=2):
            put(((a == i) & (b == j)) * (c_norm * c_norm / Q_WEIGHT ** (i + j)), [('out', base, 0, i), ('out', base, 1, j)], ids)
    MM = np.vstack(arrs)
    ids = np.sort(np.unique(MM, axis=0, return_index=True)[1])
    return ([sols[i] for i in ids], MM[ids])

# Search the two banks jointly by separating products of the bank menus.
def find(kind, mode, alias, cap, loop=85):
    hi = 0
    debug = 0
    sub = None
    special = alias is not None
    if not special:
        alias = (0, 0)
    t = time.time()
    z = menus(kind, hi)
    rows, M, nn, A, F, E = z[:6]
    cond = Q_WEIGHT ** (A[0] + A[1]) * R_WEIGHT ** E.sum(0)
    groups = faces(*mode)
    ids0 = np.arange(nn).reshape(4, -1)
    c, d, a, b = z[-1]
    ok = np.ones(nn, bool)
    if alias[0]:
        ok &= a == b
    if alias[1]:
        ok &= c == d
    ids0 = ids0[:, ok[ids0[0]]]
    wts = groups[:, :, None] * cond[ids0][None, :, :]
    pp = wts / wts.sum(1, keepdims=True)
    n = pp.size // 4

    def red(V):
        return np.einsum('ijk,ljk->ilk', V[:, ids0], pp).reshape(len(V), -1)
    initial(z)
    U, X = join_bank(M, 0, sub)
    W, Y = join_bank(M, 1, sub)
    if special:
        U, X = distinct_pins(z, kind, U, X, 0, alias[0])
        W, Y = distinct_pins(z, kind, W, Y, 2, alias[1])
    else:
        U, X = single_pin(z, kind, U, X, 0, 0)
        W, Y = single_pin(z, kind, W, Y, 2, 0)
    if debug:
        print(kind, n, X.shape[0], Y.shape[0], len(rows), flush=True)
    for step in range(loop):
        N = red(np.stack(list(rows.values())))
        res = opt.linprog(np.r_[np.zeros(n), 1.0], np.c_[N, -np.ones(len(N))], np.zeros(len(N)), np.r_[np.ones(n), 0][None, :], [1.0], bounds=[(0, None)] * n + [(None, None)], method='highs-ipm' if special else 'highs')
        if not res.success:
            print('err', res.message)
            break
        if res.fun > 1e-07:
            break
        p = np.zeros(nn)
        p[ids0] = (pp * res.x[:-1].reshape(len(pp), 1, -1)).sum(0)
        active = np.flatnonzero(p > 1e-11)
        V = X[:, active] * p[active][None, :] @ Y[:, active].T - 1.0
        top = V.max()
        if debug > 1:
            print('step', step, len(rows), round(res.fun, 7), round(top, 6), len(active), round(time.time() - t, 2), flush=True)
        if top < 1e-07:
            break
        found = 0
        seen = set()
        K = V.ravel()
        M0 = min(len(K), cap * 12)
        take = np.argpartition(-K, M0 - 1)[:M0]
        for ix in take[np.argsort(-K[take])]:
            a, b = divmod(ix, len(Y))
            v = V[a, b]
            if v < min(1e-07, res.fun + 1e-07):
                continue
            km = ('op', *U[a][:2], *W[b][:2], *U[a][2:], *W[b][2:])
            if km in rows or round(v, 10) in seen:
                continue
            seen.add(round(v, 10))
            rows[km] = X[a] * Y[b] - 1.0
            found += 1
            if found >= cap:
                break
        if not found:
            break
    if debug:
        print('result', kind, step, len(rows), float(res.fun), round(time.time() - t, 2), flush=True)
    wt = {k: float(-v) for k, v in zip(rows, res.ineqlin.marginals) if v < -1e-09}
    return (wt, res, z)

def peer_pins(z, kind, cols, V, base, rep, sl):
    x, u = z[3][base:base + 2]
    a, b = z[-1][2:] if base == 0 else z[-1][:2]
    sols = list(cols)
    arr = [V]

    def keep(ops):
        return all((k[0] in 'fdJ' for k in ops)) if sl >= 2 else any((k[0] in 'dJ' for k in ops)) if sl == 1 else True
    ii = [i for i, r in enumerate(cols) if keep(r)]

    def add(sc, labels, rem=-1):
        ids = [i for i in ii if rem < 0 or cols[i][rem][0] not in 'Jd']
        X = V[ids] * sc[None, :]
        sel = np.where(X.max(1) > 1 + 1e-07)[0]
        sols.extend(((*cols[ids[j]], *labels) for j in sel))
        arr.append(X[sel])
    for i, p in enumerate([a, b]):
        if rep and i:
            break
        for h in (0, 1):
            add((p == h) * (c_norm / Q_WEIGHT ** h), [('out', base, i, h)])
            if not rep:
                add((p == [b, a][i] ^ h) * c_norm / Q_WEIGHT ** p, [('alias', base, i, h)])
        for h in range(4):
            add((p == [x, u][h // 2] ^ h & 1) * c_norm / Q_WEIGHT ** p, [('peer', base, i, h)], h // 2)
    if not rep:
        for f, g in it.product(range(2), repeat=2):
            add(((a == f) & (b == g)) * (c_norm * c_norm / Q_WEIGHT ** (f + g)), [('out', base, 0, f), ('out', base, 1, g)])
    T = np.vstack(arr)
    ids = np.sort(np.unique(T, axis=0, return_index=True)[1])
    return ([sols[i] for i in ids], T[ids])

def allow_flips(z, kind, cols, V, base, rep, sl):
    sols = list(cols)
    arr = [V]
    c, d = z[-1][2:] if base == 0 else z[-1][:2]
    for h in range(1, 2 if rep else 4):
        score = Q_WEIGHT ** ((h & 1) * (1 - 2 * c) + (h >> 1) * (1 - 2 * d))
        T = V * score[None, :]
        use = np.where(T.max(1) > 1e-07 + 1)[0]
        sols.extend(((*cols[i], ('flip', base, h)) for i in use))
        arr.append(T[use])
    K, H = peer_pins(z, kind, cols, V, base, rep, sl)
    sols.extend(K)
    arr.append(H)
    T = np.vstack(arr)
    ids = np.sort(np.unique(T, axis=0, return_index=True)[1])
    return ([sols[i] for i in ids], T[ids])

# Distinct external controls. -2 flips, -1 keeps, 0 and 1 pin.
# Higher codes substitute a surviving literal.
def two_pins(z, side, hi=0, sl=1):
    rows, M, nn, A = z[:4]
    a, b = z[-1][2 - side:4 - side]
    x, u = A[side:side + 2]
    ops, U = join_bank(M, side // 2, lambda r, s: any((k[0] in 'dJ' for k in [r, s])) or all((k[0] not in 'abx' or max(k[1:]) < 2 for k in (r, s))))
    allops = []
    arrs = []
    for i, j in it.product(range(-2, 8), repeat=2):
        if i in (2, 3) and j >= 0 or (j in (2, 3) and i >= 0):
            continue
        need = [k // 2 - 2 for k in [i, j] if k >= 4]

        def allow(kw):
            if any((kw[q][0] in 'dJ' for q in need)):
                return False
            return i < 0 and j < 0 or sl == 0 or (sl == 1 and any((t[0] in 'dJ' for t in kw))) or (sl == 2 and all((t[0] in 'fdJ' for t in kw)))
        ids = [q for q, kw in enumerate(ops) if allow(kw)]

        def fact(h, a, b):
            if h == -2:
                return Q_WEIGHT ** (1 - 2 * a)
            if h == -1:
                return 1.0
            v = 0 if h < 2 else b if h < 4 else x if h < 6 else u
            return (v ^ h & 1 == a) * c_norm / Q_WEIGHT ** a
        V = U[ids] * (fact(i, a, b) * fact(j, b, a))
        use = np.flatnonzero(V.max(1) > 1 + 1e-07)
        arrs.append(V[use])
        allops.extend([(*ops[ids[q]], ('ex', side, i, j)) for q in use])
    V = np.vstack(arrs)
    ids = np.sort(np.unique(V, axis=0, return_index=True)[1])
    return ([allops[q] for q in ids], V[ids])

def swap_pairs(k):

    def swap(u):
        tag, *a = u
        if tag == 'flip':
            return (tag, a[0], 3 ^ a[1] if a[1] != 3 else 3)
        if tag == 'ex':
            sw = lambda x: x ^ 2 if x >= 4 else x
            return (tag, a[0], sw(a[2]), sw(a[1]))
        if tag in ('d', 'f', 'z'):
            return u
        if tag in ('J', 'alias', 'out', 'peer'):
            return (tag, *a[:-2], a[-2] ^ 1, a[-1] ^ (2 if tag == 'peer' else 0))
        return (tag, *(b ^ 1 for b in a))
    if k[0] == 'op':
        return ('op', *(swap(k[i]) for i in [2, 1, 4, 3]), *map(swap, k[5:]))
    return (k[0], k[1] ^ 1, k[2])

# In BBTT the exchange of pairs acts on assignments as four bit swaps.
def symmetric(alias, cap, loop=140):
    hi = 0
    sl = 1
    mode = 'ipm'
    power = 0.7
    debug = 0
    z = menus('BBTT', hi)
    rows, M, nn, A, F, E = z[:6]
    c, d, a, b = z[-1]
    ok = np.ones(nn, bool)
    if alias[0]:
        ok &= a == b
    if alias[1]:
        ok &= c == d
    rev = np.arange(256).reshape([2] * 8).transpose(1, 0, 3, 2, 5, 4, 7, 6).ravel()
    left = np.where(ok & (np.arange(256) <= rev))[0]
    right = rev[left]
    n = len(left)
    t = time.time()
    initial(z)

    def prep(j):
        U, X = join_bank(M, j)
        if sl < 0:
            return (U, X)
        return allow_flips(z, 'BBTT', U, X, j * 2, alias[j], sl)
    if alias == (0, 0):
        U, X = two_pins(z, 0)
        W, Y = two_pins(z, 2)
        rows['p', 0, 1] = c - 0.28
        rows['p', 1, 1] = d - 0.28
    else:
        U, X = prep(0)
        W, Y = prep(1)
    if debug:
        print(alias, n, len(U), len(W), len(rows), flush=True)
    h2 = np.asarray(X * X @ (Y * Y).T / nn + 1.0, np.float32) ** (-power * 0.5)
    for step in range(loop):
        N = np.stack(list(rows.values()))
        N = (N[:, left] + N[:, right]) * 0.5
        scales = (1 + np.mean((N + 1) ** 2, 1)) ** (-power * 0.5)
        N = N * scales[:, None]
        res = opt.linprog(np.r_[np.zeros(n), 1.0], np.c_[N, -np.ones(len(N))], np.zeros(len(N)), np.r_[np.ones(n), 0][None, :], [1.0], bounds=[(0, None)] * n + [(None, None)], method='highs-' + mode)
        if not res.success:
            print('err', res.message)
            break
        if res.fun > 1e-07:
            break
        p = np.zeros(nn)
        p[left] += res.x[:-1] * 0.5
        p[right] += res.x[:-1] * 0.5
        ix = np.flatnonzero(p > 1e-11)
        V = np.empty_like(h2)
        YT = Y[:, ix].T.copy()
        for j in range(0, len(X), 420):
            V[j:j + 420] = (X[j:j + 420, ix] * p[None, ix] @ YT - 1) * h2[j:j + 420]
        if debug > 1 and (not step % 5):
            print('step', step, len(rows), round(V.max(), 7), round(res.fun, 7), len(ix), round(time.time() - t, 2), flush=True)
        if V.max() < 1e-07:
            break
        K = V.ravel()
        M0 = min(len(K), cap * 12)
        vvmax = V.max()
        take = np.flatnonzero(K > max(1e-07, vvmax * 0.15))
        if len(take) > M0:
            take = take[np.argpartition(-K[take], M0 - 1)[:M0]]
        seen = set()
        added = 0
        for i in take[np.argsort(-K[take])]:
            if K[i] < 1e-07:
                break
            a, b = divmod(i, len(Y))
            km = ('op', *U[a][:2], *W[b][:2], *U[a][2:], *W[b][2:])
            if km in rows or round(float(K[i]), 10) in seen:
                continue
            seen.add(round(K[i], 10))
            rows[km] = X[a] * Y[b] - 1.0
            added += 1
            if added >= cap:
                break
        if not added:
            break
    if debug:
        print('result', alias, step, len(rows), float(res.fun), round(time.time() - t, 2), flush=True)
    wt = {}
    for k, v, s in zip(rows, res.ineqlin.marginals, scales):
        if v < -1e-10:
            for key in (k, swap_pairs(k)):
                wt[key] = wt.get(key, 0) + float(-v * s * 0.5)
    return (wt, res, p)
CASES = [['**BT', [0, 0]], ['BBBB', [-1, -1]], ['BBBT', [-1, -1]], ['BPBT', [-1, -1]], ['BPTU', [-1, -1]], ['PBBB', [-1, -1]], ['PBBT', [-1, -1]], ['PBTT', [-1, -1]], ['PPBB', [-1, -1]], ['PPBT', [-1, -1]], ['PPBU', [-1, -1]], ['PPTT', [-1, -1]], ['PPTU', [-1, -1]], ['PPUU', [-1, -1]], ['ZBBT', [0, -1]], ['ZBTB', [0, -1]], ['ZPBB', [0, -1]], ['ZPBT', [0, -1]], ['ZPTB', [0, -1]], ['ZPTT', [0, -1]], ['ZPTU', [0, -1]], ['ZZBB', [0, -1]], ['ZZTT', [0, 0]], ['BBTT', [-1, -1]], ['ZBTT', [0, -1]], ['ZPBU', [-1, -1]], ['ZPUB', [-1, -1]], ['ZPUU', [-1, -1]], ['ZPUT', [-1, -1]], ['ZBUT', [-1, -1]], ['ZZBU', [-1, -1]], ['ZZUU', [-1, -1]], ['ZZTU', [0, -1]]]

def generate():
    result = []
    for code, deg in CASES:
        batch = []
        for al in it.product(range(2), repeat=2) if code in ('BBTT', 'ZBTT') else [None]:
            print(code, deg, al, flush=True)
            for cap in [60, 42, 75] if code == 'BBTT' and al == (0, 0) else [42, 36, 50] if code == 'BBTT' and al == (1, 0) else [24, 28, 38, 50] if al else [42 if code == 'ZZTU' else 40, 38, 48, 64]:
                if code == 'BBTT' and al[1] == 0:
                    wt, res, _ = symmetric(al, cap)
                else:
                    wt, res, _ = find(code, deg, al, cap)
                if res.fun > 1e-07:
                    break
            else:
                raise RuntimeError((code, deg, al))
            rows = [[int(round(v * verify.S)), list(k)] for k, v in wt.items() if round(v * verify.S) > 0]
            verify.check_one(code, deg, rows, al)
            batch.append([al, rows])
        result.append([code, deg, batch])
    verify.verify(result)
    return result
if __name__ == '__main__':
    with open(sys.argv[1], 'x', encoding='utf-8') as f:
        json.dump(generate(), f, separators=(',', ':'))
