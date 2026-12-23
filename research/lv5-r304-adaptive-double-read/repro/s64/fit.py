"""Fit the two antisymmetric tables for Supplement 64.
Use --fresh to start from the unmodified coefficients of supplement 27.
Every result is verified by the exact program, independently of the optimiser.
"""
import os
os.environ['OPENBLAS_NUM_THREADS'] = '1'
import argparse
import math
import time
from math import log
from pathlib import Path
from collections import defaultdict
import numpy as np
import scipy.sparse as sp
from scipy import optimize as opt
import json
import verify as V
old64 = V.old
QA = 0.452635694307432
RA = 0.283617917258345
CA = math.sqrt(1 + QA ** 2 + 2 * QA * RA ** 2)

def ops64(case):
    d, m, nei = case
    dd = tuple((g[0] for g in nei))
    other = tuple((0 if u == 3 else 1 if h < 16 else 2 if h < 32 else 4 if h == 50 else 3 for u, h, j in nei))
    p = old64.patterns(dd, other)
    if d == 2:
        l, t, a, b = old64.two_power(nei)
        O = [a, b]
        weights = [(4 * l, 2), (4 * t, 2)]
    else:
        O = sorted(range(d), key=lambda j: nei[j][0])
        weights = [(24 // nei[j][0], 2) for j in O]
    order = [sum(((i >> j & 1) << s for j, s in enumerate(O))) for i in range(1 << d)]
    for num, (pat, mult, ids, stages) in enumerate(p):
        combined = []
        for a, b in weights + stages:
            if combined and combined[-1][0] == a:
                combined[-1] = (a, combined[-1][1] * b)
            else:
                combined.append((a, b))
        fx = ids.index(1) << d
        yield ((case, num), tuple(combined), fx, order, np.array(ids, np.int32), pat, mult)
labels64 = [(t, x, w) for t in old64.ix for x in range(2) for w in range(1 << t[0] - 1)]
L64 = len(labels64)
pos64 = {a: i for i, a in enumerate(labels64)}
fees64 = np.zeros((3, L64, L64))
for k, vv in enumerate(old64.E):
    for (v, w), a in vv.items():
        fees64[k, pos64[v], pos64[w]] = math.log(a / old64.D) / 3

def vector64(case, ord0):
    d, m, nei = case
    dd = tuple((a[0] for a in nei))
    lo = np.arange(1 << sum(dd) + 1, dtype=np.int32)
    y = np.array(ord0, np.int32)[lo & (1 << d) - 1]
    b = lo >> d
    x = b & 1
    f = m >> y & 1
    nm = 1
    U = []
    W = []
    rpm = 1 - 2 * f
    Y = []
    Z = []
    E0 = []
    E1 = []
    for j, (u, h, t) in enumerate(nei):
        a = (d, m, j) if (d, m, j) in old64.ix else (d, m, 0)
        i = pos64[a, 0, 0]
        s = pos64[(u, h, t), 0, 0]
        w = (y & (1 << j) - 1) + (y >> j + 1 << j)
        v = b >> nm & (1 << u - 1) - 1
        yj = y >> j & 1
        U.append(i + (x << d - 1) + w)
        W.append(s + (yj << u - 1) + v)
        nm += u - 1
        h0 = (v & (1 << t) - 1) + (v >> t << t + 1)
        f0 = h >> h0 & 1
        f1 = h >> h0 + (1 << t) & 1
        rpm += (f1 ^ f0) * (1 - 2 * (f0 ^ yj))
        Y.append(yj)
        Z.append(v)
        E0.append(f0)
        E1.append(f1)
    price = 2 * (x * log(QA) + (x ^ f) * log(RA) - log(CA))
    logits = log(QA) + rpm * log(RA)
    return (x, y, f, np.array(Y), np.array(Z), np.array(E0), np.array(E1), np.array(U), np.array(W), price, logits)

def convert64(cs, lim=1000000):
    groups = defaultdict(list)
    for case in cs:
        maps = None
        d, m, nei = case
        for tag, steps, fx, order, ids, pat, mult in ops64(case):
            if maps is None:
                maps = vector64(case, order)
            *ex, U, W, price, logit = maps
            ci = ((ids[:, None] << d) + np.arange(1 << d, dtype=np.int32)).ravel()
            idx = (np.array(mult, dtype=np.int32)[:, None] * L64 + U[:, ci]) * L64 + W[:, ci]
            groups[steps, fx, d].append((tag, idx, price[ci], logit[ci]))
    return groups

class Bucket64:

    def __init__(self, shape, arr):
        steps, fx, d = shape
        self.key = shape
        self.steps = steps
        tags, idx, price, logit = zip(*arr)
        self.tags = list(tags)
        self.base = np.stack(price)
        self.idx = np.stack(idx, axis=1)
        self.logit = np.stack(logit)
        n = self.logit.shape[1]
        self.lo = np.arange(n) & fx == 0
        self.hi = ~self.lo
        self.a = self.logit[:, self.lo].copy()
        self.p = 1 / (1 + np.exp(-self.a))
        self.shift = np.zeros_like(self.a)
        self.step = min((w for w, k in steps)) / 24.0
        self.xcoef = np.where(self.lo[None, :], 0.0, 1.0) - 1 / (1 + np.exp(-self.logit))
        self.fx = fx

    def run(self, t=None, it=18, zero=False, grad=0, lr=1.0, err=1e-08, shift=None):
        """Eliminate matched groups, then backpropagate marginal log odds for the root correction."""
        if t is None:
            t = fees64.ravel()
        base = self.base + t[self.idx].sum(axis=0)
        if shift is None:
            shift = self.shift
        if zero:
            shift.fill(0)
        step = self.step * lr
        defect = 0.0
        hist = []
        for num in range(it + 1):
            b = base.copy()
            b[:, self.lo] -= shift * self.p
            b[:, self.hi] += shift * (1 - self.p)
            record = []
            for a, k in self.steps:
                w = a / 24.0
                m = (b / w).reshape(-1, k)
                nxt = np.log(np.exp(m).sum(axis=1))
                record.append((m, nxt))
                b = nxt * w
            if num == it and (not grad):
                break
            back = 0
            for m, nxt in record[::-1]:
                back = (m + (back - nxt)[:, None]).ravel()
            back.shape = base.shape
            gap = self.a - (back[:, self.hi] - back[:, self.lo])
            defect = abs(gap).max()
            if defect < err or num == it:
                break
            shift += step * gap
        self.last = defect
        self.num = num
        if grad:
            return (b * 0.5, np.exp(back))
        return b * 0.5

def evb64(bb, pr=1, **kw):
    out = {}
    t = time.time()
    for b in bb:
        vals = b.run(**kw)
        out.update(zip(b.tags, vals))
    if pr:
        print(len(out), 'dt', round(time.time() - t, 3), 'max', round(1000000.0 * max(out.values()), 2), 'err', round(max((b.last for b in bb)), 6), 'cnts', [(u, sum((v > -u * 1e-06 for v in out.values()))) for u in (0, 100, 500, 1000, 2000, 4000)])
        for k, v in sorted(out.items(), key=lambda x: -x[1])[:pr]:
            print(k, round(v * 1000000.0, 1))
    return out

def shape64(tag):
    (d, m, nei), num = tag
    dd = tuple((g[0] for g in nei))
    other = tuple((0 if u == 3 else 1 if h < 16 else 2 if h < 32 else 4 if h == 50 else 3 for u, h, j in nei))
    return old64.patterns(dd, other)[num]

def terms64(tag, extra=1, actual=1):
    (d, m, nei), num = tag
    pat, mult, ids, st = shape64(tag)
    t = 0
    dic = {}
    for j, (u, l, k) in enumerate(nei):
        a = (d, m, j) if (d, m, j) in old64.ix else (d, m, 0)
        b = (u, l, k)
        same = pat[t:t + u - 1]
        t += u - 1
        if actual:
            mu = sum((pat.count(y) - 1 for y in same))
        else:
            mu = mult[j]
        if a != b:
            yield ((0, mu, min(a, b), max(a, b)), 1 if a < b else -1)
        for i, r in zip([i for i in range(u) if i != k], same):
            if u == 2 and l in old64.sym:
                k1 = i1 = 0
            else:
                k1 = k
                i1 = i
            dic.setdefault(r, []).append(((u, l, k1, i1), a, mu))
    for key, val in dic.items():
        if extra and len(val) > 1:
            w = tuple(sorted((a for a, b, h in val)))
            v = tuple(sorted(((u, l, i, k) for u, l, k, i in w)))
            if v != w:
                yield ((1, min(v, w), max(v, w)), 1 if w < v else -1)

def indices64(bb, tms=0):
    J = np.unique(np.concatenate([b.idx.ravel() for b in bb]))
    return J
baseKL64 = fees64

def compact64(bb, keys):
    out = []
    for b in bb:
        ij = [i for i, k in enumerate(b.tags) if k in keys]
        if not ij:
            continue
        if len(ij) == len(b.tags):
            out.append(b)
            continue
        b1 = Bucket64(b.key, [(b.tags[i], b.idx[:, i, :], b.base[i], b.logit[i]) for i in ij])
        b1.shift = b.shift[ij].copy()
        out.append(b1)
    return out

def crossindex64(u):
    k, w = divmod(u, L64 * L64)
    a, b = divmod(w, L64)
    return k * L64 * L64 + b * L64 + a

class Train64:

    def __init__(self, bb, extra=0, mode='none', cap=1.5, reg=2e-06, kzero=0):
        self.bb = bb
        ids = indices64(bb)
        self.ids = ids = ids[ids // L64 % L64 != ids % L64]
        self.cap = cap
        self.reg = reg
        self.mode = mode
        self.kzero = kzero
        self.full = full = baseKL64.ravel().copy()
        self.extra = extra
        self.index = idx = np.zeros(len(full), np.int32)
        self.sgn = sgn = np.zeros(len(full), np.int32)
        unique = sorted(set(np.minimum(ids, crossindex64(ids)) % (L64 ** 2 if kzero else len(full))))
        self.u = uu = np.array(unique)
        self.u2 = crossindex64(uu)
        self.dim = len(uu)
        self.nn = len(full)
        lookup = {u: i for i, u in enumerate(uu)}
        for t in ids:
            u = crossindex64(t)
            ix = min(t, u) % (L64 ** 2 if kzero else len(full))
            idx[t] = lookup[ix]
            sgn[t] = 1 if t < u else -1
        self.indices = iii = np.arange(len(full))
        self.weight = None
        self.part = self.bb
        self.tags = [k for b in bb for k in b.tags]
        self.dat = {}
        self.coef = {}
        self.priors = {k: 0.0 for k in self.tags}
        self.w0 = np.zeros(self.dim)
        if extra:
            self.prepareextra()

    def prepareextra(self):
        self.nfee = self.dim
        allcoef = [list(terms64(k, extra=1)) for k in self.tags]
        q = sorted({code for terms in allcoef for code, v in terms if code[0] == 1})
        self.xindx = {c: k for k, c in enumerate(q)}
        self.xlen = len(q)
        self.dim += len(q)
        self.w0 = np.zeros(self.dim)
        self.coef = {k: [(self.xindx[c], v) for c, v in values if c[0] == 1] for k, values in zip(self.tags, allcoef)}

    def select(self, keys=None, margin=None):
        self.part = self.bb if keys is None else compact64(self.bb, keys)
        self.nd = []
        self.now = []
        if margin is not None:
            self.priors = margin
        self.pr = []
        for b in self.part:
            self.now += b.tags
            self.pr.extend([self.priors.get(tag, 0.0) for tag in b.tags])
        self.pr = np.array(self.pr)
        if self.extra:
            a = [(j, i, v) for j, k in enumerate(self.now) for i, v in self.coef[k]]
            if a:
                j, i, v = zip(*a)
                self.xx = sp.coo_matrix((v, (j, i)), shape=(len(self.now), self.xlen)).tocsr()
            else:
                self.xx = sp.csr_matrix((len(self.now), self.xlen))

    def unpack(self, z):
        f = self.full
        f[self.ids] = baseKL64.ravel()[self.ids] + self.sgn[self.ids] * z[self.index[self.ids]]
        return f

    def eval(self, z, iters=10, lr=1.5, grad=1, err=1e-06):
        t = self.unpack(z)
        pp = []
        vals = []
        for b in self.part:
            if grad:
                v, p = b.run(t, it=iters, grad=1, err=err, lr=lr)
                pp.append(p)
            else:
                v = b.run(t, it=iters, grad=0, err=err, lr=lr)
            vals.append(v)
        h = np.concatenate(vals)
        if self.extra:
            h += self.xx @ z[self.nfee:]
        self.pp = pp
        self.vals = h
        self.hist = list(zip(self.now, h))
        return h

    def deriv(self, c, z=None):
        dw = np.zeros(self.nn)
        j = 0
        for b, p in zip(self.part, self.pp):
            j1 = j + len(b.tags)
            m = 0.5 * p * c[j:j1, None]
            for u in b.idx:
                dw += np.bincount(u.ravel(), m.ravel(), minlength=self.nn)
            j = j1
        grad = np.bincount(self.index[self.ids], self.sgn[self.ids] * dw[self.ids], minlength=self.dim)
        if self.extra:
            grad[self.nfee:] = self.xx.T @ c
        return grad

    def setwt(self, x):
        self.weight = x

    def obj(self, z, target=0.0007, power=2.5, reg=None, it=5, err=1e-05, temp=None):
        v = self.eval(z, iters=it, err=err) + self.pr
        if temp:
            t = max(v)
            w = np.exp((v - t) / temp)
            if self.weight is not None:
                w *= self.weight
            h = t + temp * np.log(w.sum())
            g = w / w.sum()
        else:
            t = np.maximum(0.0, 1000 * (v + target))
            g = t ** (power - 1)
            if self.weight is not None:
                g *= self.weight
            h = g @ t / power
            g *= 1000.0
        grad = self.deriv(g)
        if reg is None:
            reg = self.reg
        return (h + 0.5 * reg * (z @ z), grad + reg * z)

def trust64(tr, z, steps=50, rad=0.003, reg=0.0, it=6, pr=5, inv=None, **kw):
    t = time.time()
    bds = list(zip(z - rad, z + rad))

    def obj(x):
        h, g = tr.obj(x, reg=reg, it=it, **kw)
        return (h, g)
    r = opt.minimize(obj, z, method='L-BFGS-B', jac=True, bounds=bds, options={'maxiter': steps, 'ftol': 1e-14, 'gtol': 1e-12, 'maxcor': 15, 'maxls': 12})
    z1 = r.x.copy()
    score = tr.eval(z1, iters=25, err=1e-07) + tr.pr
    if pr:
        print('n', len(score), 'iters', r.nit, r.nfev, 'dt', round(time.time() - t, 2), 'top', round(1000000.0 * max(score), 1), 'nz', np.count_nonzero(score > 0), 'fun', round(r.fun, 7), 'step', round(np.linalg.norm(z1 - z), 5), 'max', round(max(abs(z1 - z)), 5), flush=True)
        for j in np.argsort(-score)[:pr - 1]:
            print(tr.now[j], round(1000000.0 * score[j], 1))
    return (z1, r)

def subfamily64(keys):
    cs = sorted({k[0] for k in keys})
    g = convert64(cs)
    selected = []
    for k, v in g.items():
        vv = [b for b in v if b[0] in keys]
        if vv:
            selected.append(Bucket64(k, vv))
    return selected

def unpack_data(dat):
    fees = fees64.ravel().copy()
    den = dat['unit']
    for i, w in dat['edge']:
        fees[i] += w / den
        fees[crossindex64(i)] -= w / den
    chi = {(1, tuple(map(tuple, a)), tuple(map(tuple, b))): w / den for a, b, w in dat['cross']}
    return (fees, chi)

def export_data(fees, chi):
    den = V.DEN
    edge = []
    for i in np.flatnonzero(fees != fees64.ravel()):
        if i >= crossindex64(i):
            continue
        value = round(float(fees[i] - fees64.ravel()[i]) * den)
        if value:
            edge.append((int(i), value))
    extra = []
    for k, v in sorted(chi.items()):
        w = round(v * den)
        if w:
            extra.append((k[1], k[2], w))
    return dict(unit=den, edge=edge, cross=extra)

def scan(fees, chi):
    cases = list(filter(V.admitted, old64.tasks()))
    out = {}
    t = time.time()
    for i in range(0, len(cases), 350):
        groups = convert64(cases[i:i + 350])
        blocks = [Bucket64(key, arr) for key, arr in groups.items()]
        res = evb64(blocks, pr=0, it=38, lr=1.48, t=fees)
        for key, val in res.items():
            val += sum((sign * chi.get(code, 0.0) for code, sign in terms64(key) if code[0] == 1))
            out[key] = val
    print('scan', len(out), 'in', round(time.time() - t, 2), flush=True)
    return out

def fit(nrounds, start=None):
    """Screen all stars between trust-region steps on near-active inequalities."""
    if start is None:
        start = dict(unit=V.DEN, edge=[], cross=[])
    fees, chi = unpack_data(start)
    raw = scan(fees, chi)
    stay = set()
    interior = {k: V.interior(k[0], shape64(k)[0]) for k in raw}
    caps = {k: log(float(V.BULK if v else V.BORDER)) for k, v in interior.items()}
    for rnd in range(nrounds):
        gaps = {k: v - caps[k] for k, v in raw.items()}
        mx = max(gaps.values())
        print('round', rnd, 'max excess', round(mx * 1000000.0, 4), flush=True)
        if mx < -1e-06:
            break
        radius = (0.014, 0.009, 0.005, 0.003, 0.0018, 0.001)[min(5, rnd)]
        safety = max(0.00026, radius * 0.105)
        stay.update((k for k, v in gaps.items() if v > -safety))
        pool = {k for k, v in gaps.items() if v > -max(0.002, radius * 1.6) or k[0][0] < 3}
        pool.update(stay)
        tr = Train64(subfamily64(pool), extra=1)
        pad = max(1.2e-05, min(8e-05, max(mx, 5e-06) * 0.08))
        tr.priors = {k: pad - caps[k] for k in pool}
        z = tr.w0.copy()
        z[:tr.nfee] = fees[tr.u] - fees64.ravel()[tr.u]
        for a, j in tr.xindx.items():
            z[tr.nfee + j] = chi.get(a, 0.0)
        for i in range(4):
            tr.select(stay)
            z, _ = trust64(tr, z, steps=220, pr=1, it=8, rad=radius, target=0.0, power=2.0)
            tr.select()
            v = tr.eval(z, iters=27, grad=0) + tr.pr
            stay.update((k for k, d in zip(tr.now, v) if d > -safety))
            print('screen', i, len(stay), round(1000000.0 * max(v), 3), flush=True)
            if max(v) < pad - 3e-06:
                break
        fees[tr.ids] = tr.unpack(z)[tr.ids]
        for a, j in tr.xindx.items():
            chi[a] = float(z[tr.nfee + j])
        raw = scan(fees, chi)
        stay = {k for k, v in raw.items() if v - caps[k] > -safety}
    print('maxima', max((v for k, v in raw.items() if interior[k])), max((v for k, v in raw.items() if not interior[k])), flush=True)
    return export_data(fees, chi)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--fresh', action='store_true')
    parser.add_argument('--rounds', type=int, default=23)
    parser.add_argument('--workers', type=int, default=1)
    parser.add_argument('--output', default='candidate64.json')
    args = parser.parse_args()
    start = None if args.fresh else json.loads(Path(__file__).with_name('charges.json').read_text())
    if args.fresh and args.rounds > 13:
        start = fit(13)
        args.rounds -= 13
    dat = fit(args.rounds, start)
    V.verify(dat, args.workers)
    with open(args.output, 'x', encoding='utf-8') as f:
        print(json.dumps(dat, separators=(',', ':')), file=f)
if __name__ == '__main__':
    main()
