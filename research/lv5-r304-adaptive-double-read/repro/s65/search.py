"""Optional search for Supplement 65.
Read audit.py for the checked statement. The numerical objective alone
cannot certify an inequality. The default seed is the saved witness.
"""
import os
os.environ['OPENBLAS_NUM_THREADS'] = '1'
import copy
import json
import time
import argparse
from math import log
from pathlib import Path
from itertools import combinations
from collections import defaultdict
import numpy as np
import scipy.sparse as sp
from scipy import optimize as opt
import audit as V
import fit as num
QA, RA, CA = (num.QA, num.RA, num.CA)
L65 = num.L64
fees65 = num.fees64
indices65 = num.indices64
crossindex65 = num.crossindex64
M65 = V.GATES
canon65 = V.gate
labels = {}
patterns = {}
soft65 = 0.00016

def labels65(key):
    return labels[key]

def terms65(kk, extra=1):
    t, (c, ix) = kk
    d, m, nei = c
    pat = patterns[c, ix][0]
    groups = defaultdict(list)
    k = 0
    for u, h, j in nei:
        for a in range(u):
            if a == j:
                continue
            b, e = (0, 0) if u == 2 and h in V.old.sym else (j, a)
            groups[pat[k]].append((u, h, b, e))
            k += 1
    for g in groups.values():
        if len(g) < 2:
            continue
        q = tuple(sorted(g))
        v = V.ref.reverse(q)
        if v != q:
            yield ((1, min(q, v), max(q, v)), 1 if q < v else -1)

def assemble():
    """The same true word can have several synthetic contexts."""
    packed = defaultdict(list)
    simple = defaultdict(list)
    for c in filter(V.allowed, V.old.tasks()):
        d, m, nei = c
        keep, drop, order, blocks = V.plan(c)
        x, y, f, yn, _, _, _, u, v, price, odds = num.vector64(c, order)
        if drop:
            s = len(keep) / d
            dy = sum(((yn.sum(axis=0) - d * yn[j]) / (d - 1) for j in keep))
            price = (2 * x + 0.5 * dy) * log(QA) - 2 * log(CA) + (1 - s) * log(1 + RA ** 2) + 2 * s * (x ^ f) * log(RA)
        for ix, pat, mult, ids, stages, good in V.split_patterns(c):
            steps = tuple(V.merge(blocks + stages))
            patterns[c, ix] = (pat, ids)
            off = ((np.array(ids, dtype=np.int32)[:, None] << d) + np.arange(1 << d, dtype=np.int32)).ravel()
            idx = ((np.array(mult, dtype=np.int32)[:, None] * L65 + u[:, off]) * L65 + v[:, off])[keep, :]
            if not drop:
                key = (0, (c, ix))
                labels[key] = int(not good)
                packed[steps, ids.index(1) << d, d].append((key, idx, price[off], odds[off]))
            key = (2 if drop else 1, (c, ix))
            labels[key] = 3 if drop else 2
            simple[steps, len(keep)].append((key, idx, price[off]))
    return [num.Bucket64(g, arr) for g, arr in packed.items()] + [Fast65(g, arr) for g, arr in simple.items()]

class Fast65:
    """Uncorrected stars. Smooth maxima only for the optimiser."""

    def __init__(self, key, arr):
        self.key = key
        self.steps = key[0]
        self.tags = [t for t, i, p in arr]
        self.idx = np.stack([i for t, i, p in arr], axis=1)
        self.base = np.stack([p for t, i, p in arr])

    def run(self, t, it=0, grad=0, **kw):
        b = self.base + t[self.idx].sum(axis=0)
        record = []
        for h, k in self.steps:
            w = h / 24.0
            if not h:
                w = soft65
            m = b.reshape(-1, k)
            if w:
                u = m / w
                if not h:
                    u = u - u.max(axis=1, keepdims=True)
                z = np.log(np.exp(u).sum(axis=1))
                b = z * w if h else z * w + m.max(axis=1)
                if grad:
                    record.append(u - z[:, None])
            else:
                b = m.max(axis=1)
                if grad:
                    u = np.where(m == b[:, None], 1.0, 0.0)
                    record.append(np.where(u > 0, -np.log(u.sum(axis=1, keepdims=True)), -np.inf))
        if not grad:
            return b * 0.5
        back = 0
        for u in record[::-1]:
            back = (u + back).reshape(-1, 1)
        return (b * 0.5, np.exp(back.reshape(len(self.tags), -1)))

def compact65(bb, keys):
    out = []
    for b in bb:
        ij = np.array([i for i, k in enumerate(b.tags) if k in keys], int)
        if not len(ij):
            continue
        if len(ij) == len(b.tags):
            out.append(b)
            continue
        b1 = copy.copy(b)
        b1.tags = [b.tags[i] for i in ij]
        b1.idx = b.idx[:, ij, :]
        for name in ('base', 'p', 'shift', 'a', 'logit', 'xcoef'):
            if hasattr(b, name):
                setattr(b1, name, getattr(b, name)[ij])
        out.append(b1)
    return out

class Train65:
    """Index both orientations of each shared charge by one unknown."""

    def __init__(self, bb, extra=0, mode='none', cap=1.5, reg=2e-06, kzero=0):
        self.bb = bb
        ids = indices65(bb)
        self.ids = ids = ids[ids // L65 % L65 != ids % L65]
        self.cap = cap
        self.reg = reg
        self.mode = mode
        self.kzero = kzero
        self.full = full = fees65.ravel().copy()
        self.extra = extra
        self.index = idx = np.zeros(len(full), np.int32)
        self.sgn = sgn = np.zeros(len(full), np.int32)
        unique = sorted(set(np.minimum(ids, crossindex65(ids)) % (L65 ** 2 if kzero else len(full))))
        self.u = uu = np.array(unique)
        self.u2 = crossindex65(uu)
        self.dim = len(uu)
        self.nn = len(full)
        lookup = {u: i for i, u in enumerate(uu)}
        for t in ids:
            u = crossindex65(t)
            ix = min(t, u) % (L65 ** 2 if kzero else len(full))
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
        allcoef = [list(terms65(k, extra=1)) for k in self.tags]
        q = sorted({code for terms in allcoef for code, v in terms if code[0] == 1})
        self.xindx = {c: k for k, c in enumerate(q)}
        self.xlen = len(q)
        self.dim += len(q)
        self.w0 = np.zeros(self.dim)
        self.coef = {k: [(self.xindx[c], v) for c, v in values if c[0] == 1] for k, values in zip(self.tags, allcoef)}

    def select(self, keys=None, margin=None):
        self.part = self.bb if keys is None else compact65(self.bb, keys)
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
        f[self.ids] = fees65.ravel()[self.ids] + self.sgn[self.ids] * z[self.index[self.ids]]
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
                np.add.at(dw, u, m)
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

def atoms65(key):
    t, ((d, m, nei), num) = key
    ord0 = V.plan((d, m, nei))[2]
    ids = patterns[key[1]][1]
    xx = np.repeat(np.array(ids) & 1, 1 << d)
    yy = np.tile(ord0, len(ids))
    yn = yy[:, None] >> np.arange(d) & 1
    fn = m >> yy & 1
    ex = np.stack([np.repeat(np.array(ids), 1 << d) >> j & 1 for j in range(1, 1 + sum((t[0] - 1 for t in nei)))], axis=1) if max(ids) > 1 else np.zeros((len(xx), 0), int)
    y = yn.T
    z = [xx] + list(y)
    f = [fn]
    pos = 0
    for l, (u, h, j) in enumerate(nei):
        a = xx << j
        for k in range(u):
            if k != j:
                a = a + (ex[:, pos] << k)
                pos += 1
        f.append(h >> a & 1 if h != 1 else None)
    return (z, f, ex.T)

def recipes65(key, level=1):
    """Vectorised proposals. The integer checker reconstructs the terms independently."""
    t, ((d, m, nei), num) = key
    z, f, ex = atoms65(key)
    pr = [(d, m)] + [(u, h) for u, h, j in nei]
    y = [i for i, v in enumerate(f) if v is not None]
    er = [None if fi is None else zi ^ fi for zi, fi in zip(z, f)]
    for i in range(1 + d):
        if i not in y:
            yield (('mi', i), 0.115 - z[i])
            yield (('ma', i), z[i] - 0.283)
            continue
        p, s, e = (z[i], f[i], er[i])
        a, b, k, l, u, v, c = M65[canon65(*pr[i])]
        for j, term in enumerate((0.001 * a - p, p - 0.001 * b, 0.001 * k - s, s - 0.001 * l, 0.001 * u - e, e - 0.001 * v, p + s + e - 0.001 * c)):
            yield (('m', i, j), term)
        for b in [0, 1]:
            yield (('const', i, b), RA ** ((p ^ b) - e) - 1.0)
        if i:
            x = z[0] ^ z[i]
            yield (('P', i), RA ** (2 * x - er[0] - e) - 1.0)
            yield (('p', i), RA ** (x - er[0]) - 1.0)
            yield (('r', i), RA ** (x - e) - 1.0)
    for i, x in enumerate(ex):
        yield (('mi2', i), 0.115 - x)
        yield (('ma2', i), x - 0.283)
        for a in (0, 1):
            yield (('sub', i, a), (z[0] == x ^ a) * CA * QA ** (-z[0].astype(float)) * RA ** (-er[0].astype(float)) - 1.0)
    for i in y:
        if i == 0:
            continue
        for j in range(1, d + 1):
            if i == j:
                continue
            for a in (0, 1):
                yield (('mer', i, j, a), (z[i] == z[j] ^ a) * CA * QA ** (-z[i].astype(float)) * RA ** (-er[i].astype(float)) - 1.0)
    for j in range(1, min(d + 1, level + 1) + 1):
        for G in combinations(range(d + 1), j):
            w = CA ** j
            for i in G:
                w = w * QA ** (-z[i].astype(float))
                if i in y:
                    w = w * RA ** (-er[i].astype(float))
            for a in range(1 << j):
                l = w
                for b, i in enumerate(G):
                    l = l * (z[i] == a >> b & 1)
                yield (('del', sum((1 << i for i in G)), a), l - 1.0)
    if level >= 2:
        for i in range(1, d + 1):
            for j in range(1, i):
                for a in range(16):
                    x = a >> z[i] + 2 * z[j] & 1
                    yield (('new', i, j, a), RA ** ((z[0] ^ x) - er[0]) - 1.0)

class Pen65:
    """Sparse local constraints and trust-region steps. Screen every pattern after each fit."""

    def __init__(self, tr, z):
        self.tr = tr
        self.z = z.copy()
        self.v = {}
        self.R = {}
        self.taglist = defaultdict(list)
        self.vals = {}
        self.nt = tr.dim

    def merge(self, tag, op, vec, factor):
        key = (tag, op)
        if key in self.v:
            return False
        self.R[key] = (factor, vec * factor)
        self.v[key] = 0.0
        self.taglist[tag].append(key)
        return True

    def bind(self, keys):
        tr = self.tr
        tr.select(keys)
        self.base = []
        self.end = [0]
        i = 0
        R = []
        J = []
        V = []
        active = []
        for b in tr.part:
            self.base.append(b.base)
            m = b.base.shape[1]
            for tag in b.tags:
                for key in self.taglist[tag]:
                    u, v = self.R[key]
                    ii = np.arange(i, i + m)
                    R.append(ii)
                    J.append(np.full(m, len(active), int))
                    V.append(v)
                    active.append(key)
                i += m
            self.end.append(i)
        self.active = active
        self.n = i
        if R:
            self.A = sp.csr_matrix((np.concatenate(V), (np.concatenate(R), np.concatenate(J))), shape=(i, len(active)))
        else:
            self.A = sp.csr_matrix((i, 0))
        self.AT = self.A.T.tocsr()
        self.initial = np.r_[self.z, [self.v[k] for k in active]]

    def update(self, x):
        tr = self.tr
        u = self.A @ x[self.nt:]
        for j, (b, p) in enumerate(zip(tr.part, self.base)):
            b.base = p - u[self.end[j]:self.end[j + 1]].reshape(p.shape)

    def clear(self):
        for b, p in zip(self.tr.part, self.base):
            b.base = p

    def obj(self, x, pad=0.0, it=6):
        self.update(x)
        tr = self.tr
        f, g = tr.obj(x[:self.nt], target=pad, power=2.0, reg=0.0, it=it, err=2e-07)
        c = 500000.0 * np.maximum(tr.vals + tr.pr + pad, 0.0)
        if tr.weight is not None:
            c *= tr.weight
        ids = []
        j = 0
        for p in tr.pp:
            ids.append((p * c[j:j + len(p), None]).ravel())
            j += len(p)
        grad = -self.AT @ np.concatenate(ids)
        return (f, np.r_[g, grad])

    def fit(self, keys, steps=300, pad=1.4e-05, rad=0.005, limit=0.21, it=6, pr=1):
        t = time.time()
        self.bind(keys)
        self.tr.weight = None
        x = self.initial
        bds = list(zip(self.z - rad, self.z + rad)) + [(max(0.0, p - rad * 2), min(limit, p + rad * 2)) for p in x[self.nt:]]
        res = opt.minimize(self.obj, x, args=(pad, it), method='L-BFGS-B', bounds=bds, jac=True, options={'maxiter': steps, 'ftol': 1e-14, 'gtol': 1e-12, 'maxcor': 18, 'maxls': 18})
        self.z = res.x[:self.nt].copy()
        for k, v in zip(self.active, res.x[self.nt:]):
            self.v[k] = float(v)
        self.clear()
        if pr:
            print('fit', len(keys), len(self.active), len(self.z), res.nit, res.nfev, round(time.time() - t, 2), round(res.fun, 7), round(max(abs(x - res.x)), 5), flush=True)

    def vals_at(self, keys=None, it=35, pr=0, sep=0, level=2, thresh=-7e-05, only=None):
        self.bind(keys)
        self.update(self.initial)
        tr = self.tr
        w = tr.eval(self.z, iters=it, grad=bool(sep), err=3e-08) + tr.pr
        self.clear()
        vals = dict(zip(tr.now, map(float, w)))
        if sep:
            num = 0
            for b, probs in zip(tr.part, tr.pp):
                for k, p in zip(b.tags, probs):
                    if vals[k] < thresh or (only is not None and k not in only):
                        continue
                    cand = []
                    for op, a in recipes65(k, level):
                        if (k, op) in self.R:
                            continue
                        u = a @ p
                        if u <= 0.0001:
                            continue
                        f = min(3.0, 0.45 / (np.sqrt(a ** 2 @ p) + 0.01), 8 / max(0.01, np.max(a)))
                        cand.append((u * f, op, a, f))
                    for u, op, a, f in sorted(cand, key=lambda x: -x[0])[:sep]:
                        num += self.merge(k, op, a, f)
        if pr:
            if sep:
                print('+rows', num, 'tot', len(self.v), end=' ')
            for h in range(4):
                sub = [v for k, v in vals.items() if labels65(k) == h]
                if sub:
                    print(f'{sum((v > 0 for v in sub))}/{max(sub) * 1000000.0:.1f}', end=' ')
            print('peak', max(vals, key=vals.get), flush=True)
        return vals

    def cycle(self, n=4, rad=0.004, pad=1.5e-05, span=0.00012, steps=200, sep=5, level=2, pr=1, soft=0.00042, thresh=-4e-05, mem=1, it=6):
        global soft65
        soft65 = soft
        keys = set()
        for i in range(n):
            v = self.vals_at(pr=pr, it=22, sep=0)
            if max(v.values()) < -pad * 0.4:
                break
            if mem < 1:
                keys.clear()
            keys.update((k for k, u in v.items() if u > -span))
            if sep:
                self.vals_at(keys, it=27, sep=sep, level=level, thresh=thresh, pr=pr)
            self.fit(keys, steps=steps, pad=pad, rad=rad, it=it, pr=pr)
        return self.vals_at(pr=1, it=42)

def save65(p, coarse=0):
    tr = p.tr
    E = []
    C = []
    W = defaultdict(list)
    for j, u in enumerate(tr.u):
        a = round(10000000000.0 * p.z[j])
        if abs(a) > coarse:
            E.append([int(u), a])
    for key, i in sorted(tr.xindx.items()):
        a = round(10000000000.0 * p.z[tr.nfee + i])
        if abs(a) > coarse:
            C.append([key[1], key[2], a])
    for k, v in p.v.items():
        if v <= 0.0:
            continue
        a = round(10000000000.0 * p.R[k][0] * v)
        if a > coarse:
            W[k[0]].append([k[1], a])
    rows = [[t, d, m, nei, n, sorted(ww)] for (t, ((d, m, nei), n)), ww in sorted(W.items())]
    return dict(unit=10 ** 10, edge=E, cross=C, rows=rows)

def initialise(data):
    """Initialise the signed edge variables and nonnegative local multipliers."""
    tr = Train65(assemble(), extra=1)
    for key in tr.tags:
        t, ((d, m, nei), ix) = key
        tr.priors[key] = -log(float(V.limit(labels65(key), nei.count(V.FAKE), (d, m, nei), ix)))
    w = tr.w0.copy()
    edges = dict(data['edge'])
    w[:tr.nfee] = [edges.get(int(i), 0) / data['unit'] for i in tr.u]
    for q, v, a in data['cross']:
        code = (1, tuple(map(tuple, q)), tuple(map(tuple, v)))
        if code in tr.xindx:
            w[tr.nfee + tr.xindx[code]] = a / data['unit']
    p = Pen65(tr, w)
    for t, d, m, nei, n, ops in data.get('rows', []):
        key = (t, ((d, m, tuple(map(tuple, nei))), n))
        lookup = dict(recipes65(key, 3))
        for name, a in ops:
            op = tuple(name)
            row = lookup[op]
            fac = min(1.0, 4.0 / max(0.01, np.max(row)))
            p.merge(key, op, row, fac)
            p.v[key, op] = a / (data['unit'] * fac)
    return p

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--fresh', action='store_true', help='begin with 64, without local inequalities. Requires fitting iterations.')
    parser.add_argument('--rounds', type=int, default=0)
    parser.add_argument('--steps', type=int, default=300)
    parser.add_argument('--radius', type=float, default=0.0015)
    parser.add_argument('--workers', type=int, default=1)
    parser.add_argument('--output', default='candidate65.json')
    args = parser.parse_args()
    base = Path(__file__).resolve()
    path = base.parents[1] / 's64' / 'charges.json' if args.fresh else base.with_name('costs.json')
    p = initialise(json.loads(path.read_text(encoding='utf-8')))
    p.cycle(n=args.rounds, steps=args.steps, rad=args.radius, sep=6, level=3, soft=0.00016)
    candidate = save65(p)
    V.verify(candidate, args.workers)
    with open(args.output, 'x', encoding='utf-8') as out:
        print(json.dumps(candidate, separators=(',', ':')), file=out)
if __name__ == '__main__':
    main()
