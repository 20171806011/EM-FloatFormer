"""Exact independent summation over latent signs, receipts and late questions."""
from fractions import Fraction as Q
from itertools import product
from typing import NamedTuple

SIGNS = (-1, 1)
ZERO = Q(0)


def dot(x, y):
    assert len(x) == len(y)
    return sum((p*q for p, q in zip(x, y)), ZERO)


def norm2(x):
    return dot(x, x)


def circle(t):
    t = Q(t)
    return ((1-t*t)/(1+t*t), 2*t/(1+t*t))


def square(q, truth, report):
    return (truth[q]-Q(report[q], 32))**2


def hamming(q, truth, report):
    return int(truth[q] != report[q])


def raw(latents, first, second, a, b, reports, loss):
    """No posterior formula or analytic residual is used in this summation."""
    probs, answers, mixed, risk = {}, {}, ZERO, ZERO
    states = tuple(product(SIGNS, repeat=latents))
    for z, y in product(SIGNS, repeat=2):
        mass, su, sv = ZERO, ZERO, ZERO
        for state in states:
            f = first(state, a, z)
            g = second(state, b[z], y)
            assert isinstance(f, Q) and isinstance(g, Q)
            assert 0 < f < 1 and 0 < g < 1
            weight = f*g / len(states)
            mass += weight
            su += weight * state[0]
            sv += weight * state[1]
            for q in (0, 1):
                risk += weight*loss(q, state, reports[z, y])/2
        assert mass == Q(1, 4)
        probs[z, y] = mass
        answers[z, y] = su/mass, sv/mass
        mixed += z*y*sv
    assert sum(probs.values()) == 1
    return risk, answers, mixed


class Frame(NamedTuple):
    v: tuple
    g: tuple
    d: tuple
    h: tuple

    def run(self, a, b, reports, kappa):
        v, g, d, h = self
        assert norm2(a) == norm2(v) == 1 and all(norm2(b[z]) == 1 for z in SIGNS)
        assert g[0] == dot(d, h) == 0
        assert 0 <= kappa < 1 and norm2(h) <= kappa**2 * norm2(d)
        assert abs(d[0]) <= 8 and abs(h[0]) <= 2
        assert sum(abs(g[i])+2*(abs(d[i])+abs(h[i])) for i in (1, 2)) <= 24

        def first(state, cmd, z):
            u, _, h0, r0 = state
            x = u*d[0]+16*h0
            y = u*h[0]+16*r0
            bias = dot(cmd, (v[0]*x-v[1]*y, v[1]*x+v[0]*y))
            probability = (32+z*bias)/64
            assert Q(1, 32) <= probability <= Q(31, 32)
            return probability

        def second(state, cmd, y):
            _, truth, h0, r0 = state
            signal = tuple(g[i]+2*h0*d[i]+2*r0*h[i] for i in (1, 2))
            probability = (32+y*truth*dot(cmd, signal))/64
            assert Q(1, 8) <= probability <= Q(7, 8)
            return probability

        risk, ans, mixed = raw(4, first, second, a, b, reports, square)
        ref = 1-(norm2(g)+norm2(d))/2048
        alpha, gamma = dot(v, a), dot((-v[1], v[0]), a)
        col = tuple(alpha*x+gamma*y for x, y in zip(d, h))
        taps, spill, total = {}, ZERO, ZERO
        for z in SIGNS:
            for y in SIGNS:
                vbar = dot(b[z], tuple(g[i]+z*col[i] for i in (1, 2)))
                assert ans[z, y] == (z*col[0]/32, y*vbar/32)
            (um, vm), (up, vp) = (reports[z, j] for j in SIGNS)
            amplitude = Q(vp-vm, 2)
            tap = (Q(um+up, 2), amplitude*b[z][0], amplitude*b[z][1])
            taps[z] = tap
            spill += ((up-um)**2+(vp+vm)**2)*Q(1, 8)
            qz = tuple(z*(t-g0) for t, g0 in zip(tap, g))
            total += (norm2(qz)+norm2(d)-2*dot(qz, col))/2
        mu = tuple(Q(t+s, 2) for t, s in zip(taps[1], taps[-1]))
        nu = tuple(Q(t-s, 2) for t, s in zip(taps[1], taps[-1]))
        delta = sum((x-y)**2 for x, y in zip(mu, g)) + spill
        delta += sum((a[i]*nu[j]-v[i]*d[j])**2 for i in range(2) for j in range(3))
        fee = 2048*(risk-ref)
        assert fee == total + spill
        assert (1-kappa)*delta <= fee <= (1+kappa)*delta
        if b[1] == b[-1]:
            assert mixed*32 == dot(b[1], col[1:])
        return risk, ref, fee, mixed, delta

    def fixed(self, a, b, kappa):
        """Choose the fixed Bayes answers, then score them by raw summation."""
        v, g, d, h = self
        alpha, gamma = dot(v, a), dot((-v[1], v[0]), a)
        col = tuple(alpha*x+gamma*y for x, y in zip(d, h))
        base, tilt = dot(g[1:], b), dot(col[1:], b)
        reports = {(z, y): (z*col[0], y*(base+z*tilt)) for z, y in product(SIGNS, repeat=2)}
        out = self.run(a, dict.fromkeys(SIGNS, b), reports, kappa)
        assert out[0] == 1-(col[0]**2+base**2+tilt**2)/2048
        return out


def direct(x, e, a, b, reports):
    """The direct model has only three hidden signs."""
    amplitude = 2+2*x

    def first(state, cmd, z):
        u, _, h = state
        return Q(32+z*cmd[0]*(8*u+16*h), 64)

    def second(state, cmd, y):
        _, v, h = state
        return Q(32+y*v*(4*cmd[0]+2*e*h*amplitude*cmd[1]), 64)

    risk, answers, mixed = raw(3, first, second, a, b, reports, square)
    ref = 1-Q(80+amplitude**2, 2048)
    for z in SIGNS:
        gain = 4*b[z][0]+e*z*a[0]*amplitude*b[z][1]
        for y in SIGNS:
            assert answers[z, y] == (Q(z*a[0], 4), Q(y*gain, 32))
    if b[1] == b[-1]:
        assert 32*mixed == e*amplitude*a[0]*b[1][1]
    return risk, ref, 2048*(risk-ref), mixed


def binary(c, beta, x, e, a, b, reports):
    assert Q(1, 2) <= c < 1 and 0 < beta <= c*c/16
    target = 1-2*((x-c)/c)**2

    def first(state, cmd, z):
        u, _, h = state
        p = Q(128+z*(u*(64-(cmd-x)**2)+32*h), 256)
        assert Q(1, 8) <= p <= Q(7, 8)
        return p

    def second(state, cmd, y):
        _, v, h = state
        t, w = cmd
        p = Q(128+y*v*(31-beta*(t-target)**2-w*w+8*e*w*h), 256)
        assert Q(1, 4) <= p <= Q(3, 4)
        return p

    risk, ans, mixed = raw(3, first, second, a, b, reports, hamming)
    ua = 64-(a-x)**2
    price = ZERO
    for z in SIGNS:
        t, w = b[z]
        vg = 32-beta*(t-target)**2-(w-e*z)**2
        for y in SIGNS:
            ru, rv = reports[z, y]
            price += Q(96-z*ru*ua-y*rv*vg, 4)
            assert ans[z, y] == (Q(z*ua, 128), Q(y*vg, 128))
    assert price == 512*(risk-Q(5, 16))
    if b[-1] == b[1]:
        assert 64*mixed == e*b[1][1]
    return risk, price, mixed
