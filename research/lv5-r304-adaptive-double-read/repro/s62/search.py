"""Find small witnesses for ports.py with NumPy and SciPy. Python >=3.10.
Every output is independently checked with rational arithmetic before printing.
"""
from itertools import product
from functools import lru_cache
from contextlib import redirect_stdout
import sys
import json
import numpy as np
from scipy.optimize import linprog
from ports import check, DEN

q, r = .452635694307432, .283617917258345
c = (1+q*q+2*q*r*r)**.5
alphabet = (0, 1, 2, 4, 8, 10, 12)


def mat(m):
    U = np.zeros((4, 4))
    for x, y, z in product(range(2), repeat=3):
        U[2*x+y, 2*y+z] = q**y*r**(y ^ ((m >> (x+2*z)) & 1))/c
    return U


def path(ms):
    V = np.eye(4)
    for m in ms:
        V = V @ mat(m)
    return V.ravel()


@lru_cache(None)
def catalog(n):
    seq = [p for j in range(n % 2, n+1, 2) for p in product(alphabet, repeat=j)]
    return np.stack([path(p) for p in seq]), seq


def menu(z, L, t, odd):
    h = np.arange(2)
    out = {}
    for k in (0, 2, 3, 6):
        a = {0: h, 2: 0*h, 3: 0*h+1, 6: 1-h}[k]
        g = (L[:, None] >> a) & 1
        for b in range(2):
            out["w", k, b] = q**((1-2*z[:, None])*b)*r**(z[:, None] ^ g)
    if not odd:
        for a, b in product(range(2), repeat=2):
            u = ((L >> (t ^ a)) & 1) ^ z
            val = r**u*q**((1-2*z)*b)
            out["b", a, 0, b] = np.stack([val, val], axis=1)
    for i in range(4 if odd else 2):
        val = (z == (i if i < 2 else (t ^ (i & 1))))*c/q**z
        out["d", i] = np.stack([val, val], axis=1)
    return out


def solve(rows, labels, oracle=None):
    for _ in range(100):
        M = np.stack(rows)
        n = M.shape[1]
        ans = linprog(np.r_[np.zeros(n), 1], np.c_[M, -np.ones(len(rows))],
                      np.zeros(len(rows)), np.r_[np.ones(n), 0][None, :], [1],
                      bounds=[(0, None)]*n+[(None, None)])
        assert ans.success
        if ans.fun > 1.e-7:
            return [[k, round(float(v)*DEN)] for k, v in zip(labels, -ans.ineqlin.marginals)
                    if v > 1.e-9]
        assert oracle
        oracle(ans.x[:-1])
    raise ArithmeticError("no candidate")


def wire(key, codes):
    n = len(codes)
    st = np.arange(64)
    a, b, l, h = st & 1, (st >> 1) & 1, (st >> 2) & 3, st >> 4
    lt = menu(a, l, b, n % 2)
    rt = menu(b, h, a, n % 2)
    j = np.arange(4)
    AB, acts = [], []
    for u, L in lt.items():
        x = L[:, j % 2]*((j // 2) == a[:, None])
        for v, R in rt.items():
            if u[0] == v[0] == "d" and min(u[1], v[1]) >= 2:
                continue
            y = R[:, j // 2]*((j % 2) == b[:, None])
            acts.append((u, v))
            AB.append((x[:, :, None]*y[:, None, :]).reshape(64, 16))
    T = np.stack(AB)
    T /= (T[0] @ path(codes))[None, :, None]
    U, seq = catalog(n)
    rows, names = [np.zeros(64)], [("unused",)]
    if key == "R4":
        rows += [a-.283, b-.283]
        names += [("cap", 0, 1), ("cap", 5, 1)]
    if key == "BR":
        rows += [.717-(l == 2), (l != 2) & (l != 0), h >= 2, b-.201]
        names += [("br", i) for i in (0, 1, 2, 4)]
    if key in ("HH", "HL", "LL"):
        for i, t in enumerate((l, h)):
            rows += [.717-(t == 2) if key[i] == "H" else (t == 2)-.283, t == 1]
            names += [("sgn", i, key[i]), ("sign", i)]

    def add(p):
        val = (T.transpose(0, 2, 1) @ p) @ U.T
        pick = val.argmax(axis=1)
        count = 0
        for i in np.argsort(-val.max(axis=1)):
            k = int(pick[i])
            if val[i, k] <= 1.00000001:
                break
            rec = ("op", seq[k], acts[i])
            if rec not in names:
                rows.append(T[i] @ U[k]-1)
                names.append(rec)
                count += 1
                if count == 20:
                    break
        assert count
    return solve(rows, names, add)


def end(key):
    t = np.arange(8)
    z, L = t & 1, t >> 1
    if key in ("PH", "PL"):
        acts = menu(z, L, z*0, True)
        def weight(ms, op):
            arr = path(ms).reshape(4, 4)[:2].sum(axis=0).reshape(2, 2)
            return (arr[:, z].T * acts[op]).sum(axis=1)
        W = weight((12, 2, 4), ("w", 0, 0))
        rows = [.717-(L == 2) if key == "PH" else (L == 2)-.283, L == 1]
        names = [("sgn", 1, key[1]), ("sign", 1)]
        for v in ((), (12,), (12, 2)):
            for act in acts:
                if act[0] == "d" and act[1] >= 2:
                    continue
                names.append(("pend", v, act))
                rows.append(weight(v, act)/W-1)
        return solve(rows, names)

    v, w = L & 1, L >> 1
    W, S = np.zeros(8), np.zeros(8)
    for p, x in product(range(2), repeat=2):
        f = (w if x else v) if key == "CT" else np.where(v, x, w)
        y = q**(p+x)*r**((p ^ x)+(x ^ (p*(1-z)))+(z ^ f))/c**2
        W += y
        S += y*f
    rows = [.115-v, .115-w, c*(1-z)/W-1]
    names = [("v", 0, 0), ("v", 1, 0), ("del", 0)]
    if key == "CT":
        rows.append(S/W-.227)
        names.append(("cap", 2, 2))
    for m in range(16):
        rows.append(r**(z ^ ((m >> L) & 1))/W-1)
        names.append(("sole", m, 0))
    return solve(rows, names)


def main():
    tab = {k: wire(k, ms) for k, ms in [
        ("R4", (4, 2, 4, 2)), ("AAA", (8, 8, 8)), ("BR", (2, 4, 2)),
        *[(name, (2, 4, 2, 4)) for name in ("HH", "HL", "LL")]]}
    tab.update({k: end(k) for k in ("PH", "PL", "CT", "CD")})
    text = json.dumps(tab, separators=(",", ":"))
    with redirect_stdout(sys.stderr):
        check(json.loads(text))
    print(text)


if __name__ == "__main__":
    main()
