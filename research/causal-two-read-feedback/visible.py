"""Integer controller and exact independent checks with a noisy action stamp.

The environment exposes the current stamp. The true sign is never retained.
Only the writer can see pulses. The verifier outside it sums both latent signs.
"""
from fractions import Fraction as Q
from itertools import product

from raw import Frame, SIGNS, circle, norm2, dot
from wheel import Wheel, Pre, Mid, decode
from check_wheel import verify_update


class Sense(Wheel):
    def __init__(self, r, k, split, gamma):
        if not isinstance(gamma, (int, Q)) or not 0 <= gamma <= 1:
            raise ValueError("gamma must be a rational in [0,1]")
        self.gamma = Q(gamma)
        self.ell = 0
        while self.gamma*(1 << k) > (1 << self.ell):
            self.ell += 1
        self.down_n = 1 << self.ell
        super().__init__(r, k, bool(split and self.ell))

    def widths(self):
        base = self.n*self.down_n*(1+int(self.split))
        return base << sum(self.depths), 2*base, 4*self.n


    def components(self, tag):
        y = 4*self.down_n+2*tag.down+1
        scale = Q(self.n, self.down_n)*self.gamma if self.ell else 0
        return 8*self.n+2*tag.up+1, scale*y


def allocation(r, split, gamma, budget):
    """Stop at the first test that fails. None means the one-state zero reporter."""
    if len(budget) != 3 or min(budget) < 1:
        raise ValueError("three positive integer state budgets required")
    prev, k = None, 0
    while True:
        w = Sense(r, k, split, gamma)
        if any(need > n for need, n in zip(w.widths(), budget)):
            floor = Q(7, 32768 * (4**k))
            upper = Q(98) if not k else Q(40, 4**(k-1))
            assert upper <= (1 << 20)*floor
            return prev, floor, upper
        prev, k = w, k+1


def compare_latent(k, e, gamma, t, u, w):
    v = circle(t)
    p = 2*v[1]
    assert 0 <= p < 1
    table = Sense(0, k, True, gamma)
    n, m = table.n, table.down_n
    pre = Pre(e if table.split else 1, (int(n*p),), int(n*u), int(m*w))
    a = decode(table.first(pre), k)
    b, reports = {}, {}
    for z in SIGNS:
        j = table.hand(pre, z)
        b[z] = decode(table.second(j), k)
        for y in SIGNS:
            l = table.save(j, y)
            reports[z, y] = tuple(32*table.reply(l, q) for q in ("U", "V"))
    assert (b[1] != b[-1]) == bool(table.ell)

    def field(c):
        return Frame(v, (0, 4+u, 0), (8, 0, c*(2+w)), (0, c, 0))

    mixed = field(e*gamma)
    risk, ref, fee, _, _ = mixed.run(a, b, reports, Q(1, 8))
    latent = [(Q(1+j*e*gamma, 2), field(j).run(a, b, reports, Q(1, 8))[0])
              for j in SIGNS]
    assert risk == sum(prob*r for prob, r in latent)
    assert ref == 1-Q((4+u)**2+64+(gamma*(2+w))**2, 2048)
    assert 0 <= fee <= Q(40, n*n)
    price = mixed.fixed(v, (1, 0), Q(1, 8))[2]
    assert price == (gamma*(2+w))**2
    return fee*n*n


def check_visible():
    updates, commands = [], 0
    cases = (Q(0), Q(1, 8), Q(1, 4), Q(9, 32), Q(1, 2), Q(2, 3), Q(1))
    for gamma in cases:
        for k in (1, 2, 3):
            w = Sense(int(k < 3), k, True, gamma)
            updates.append([gamma, w.r, k, w.ell, w.widths(), verify_update(w)])
        w = Sense(1, 4, True, gamma)
        for i, j, e, z in product(range(w.n), range(w.down_n),
                                  SIGNS if w.split else (1,), SIGNS):
            m = Mid(e, z, i, j)
            b = decode(w.second(m), w.k)
            target = (4+Q(2*i+1, 2*w.n),
                      e*z*gamma*(2+Q(2*j+1, 2*w.down_n)) if w.ell else 0)
            assert norm2(b) == 1 and dot(b, target) > 0
            assert dot(b, target)**2 >= (1-Q(2, w.q**2))**2*norm2(target)
            l = w.save(m, -1)
            radius = -32*w.reply(l, "V")
            assert (radius-Q(1, w.n))**2 <= norm2(target) < (radius+Q(1, w.n))**2
            commands += 1
    fees = [compare_latent(k, e, gamma, t, u, w)
            for k, e, gamma, t in product((0, 1, 3, 7), SIGNS, cases, (Q(0), Q(1, 5)))
            for u, w in ((Q(0), Q(0)), (Q(4, 5), Q(3, 7)))]
    budgets = ((1, 1, 1), (1, 2, 4), (64, 64, 64), (2**17, 2**9, 2**7),
               (2**64, 2**16, 2**14))
    fits = []
    for gamma, B in product(cases, budgets):
        w, floor, upper = allocation(2, True, gamma, B)
        if w is not None:
            assert all(need <= have for need, have in zip(w.widths(), B))
            assert all(gamma*w.n > 1 << i for i in range(w.ell))
        fits.append([gamma, B, [w.k, w.ell, w.widths()] if w else None, floor, upper])
    return {"orthotope_edges": updates, "all_second_rows_k4": commands,
            "latent_risk_cases": len(fees), "peak_fee_times_4_to_k": max(fees),
            "uniform_lean_bound": 40, "budget_test": fits}
