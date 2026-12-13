"""Two-probe vector model. Direct latent-state scoring, including late queries."""
from fractions import Fraction as Q
from itertools import product
from typing import NamedTuple

B = (-1, 1)
PAIR = tuple(product(B, repeat=2))


def dot(x, y):
    return sum((a*b for a, b in zip(x, y, strict=True)), Q())


def scale(c, u):
    return tuple(c*a for a in u)


def plus(x, y):
    return tuple(a+b for a, b in zip(x, y, strict=True))


def sq(x):
    return dot(x, x)


def dist(x, y):
    return sum(((a-b)**2 for a, b in zip(x, y, strict=True)), Q())


def chart(p):
    s = sq(p)
    out = ((1-s)/(1+s),) + scale(2/(1+s), p)
    assert sq(out) == 1
    return out


def anchor(n, s):
    return (Q(s),)+(Q(0),)*(n-1)


def fan(t, v):
    """Generate the actual bank of channels via the wedge product."""
    a = (dot(t, v),) + tuple((ti*vj-tj*vi)*Q(1, 2)
                             for ti, vi in zip(t, v, strict=True)
                             for tj, vj in zip(t, v, strict=True)
                             for _ in B)
    assert sq(a) == sq(t)*sq(v)
    return a


def poles(t, rho=Q(1)):
    assert sq(t) == 1 and abs(rho) <= 1
    return tuple(((1+u*rho)*Q(1, 2), scale(u, t)) for u in B if u*rho != -1)


def mean(law):
    assert sum(p for p, _ in law) == 1
    return tuple(sum(p*t[i] for p, t in law) for i in range(len(law[0][1])))


class Scored(NamedTuple):
    task_losses: tuple
    extra: Q
    joint: tuple
    first_only: tuple
    second_only: tuple
    posterior: dict


def run(law, alpha, panels, answers):
    """Score the machine by summing both losses in the original sample space.

    answers[z,y]=(u,w). No unit-vector projection, minimization, posterior
    formula, wire constraint or geometric distortion is used to compute loss.
    """
    assert abs(alpha) <= 1
    assert all(p > 0 and sq(t) == 1 for p, t in law)
    x = mean(law)
    d = len(x)
    n = 1+2*d*d
    assert set(panels) == set(B) and all(sq(b) == 1 and len(b) == d+1
                                           for b in panels.values())
    assert set(answers) == set(PAIR) and all(len(w) == n for _, w in answers.values())
    assert all(isinstance(a, (int, Q)) for a in [alpha, *x, *sum(panels.values(), ())])
    losses = [Q(), Q()]
    post = {}
    mixed = [Q()]*n
    marginal1, marginal2 = {}, {}
    f = {(z, u, h): (64+z*alpha*(8*u+32*h))*Q(1, 128)
         for z, u, h in product(B, repeat=3)}
    assert all(Q(3, 16) <= a <= Q(13, 16) for a in f.values())
    for u, h in PAIR:
        assert sum(f[z, u, h] for z in B) == 1
    for z in B:
        c, *v = panels[z]
        fields = [(p, fan(t, v)) for p, t in law]
        for y in B:
            uhat, what = answers[z, y]
            mu = Q()
            mw = [Q()]*n
            prob = Q()
            for i in range(n):
                lead = 4*c if i == 0 else 0
                mass = Q()
                # The second task is to predict 64*n*S*e_i. I is never revealed.
                cost2 = {s: sum(((64*n*s*(j == i)-a)**2 for j, a in enumerate(what)),
                                Q())/4096 for s in B}
                for p, field in fields:
                    g = {(s, h): (64+y*s*(lead+6*h*field[i]))*Q(1, 128)
                         for s, h in PAIR}
                    assert all(Q(27, 64) <= a <= Q(37, 64) for a in g.values())
                    for u, s, h in product(B, repeat=3):
                        wt = p*f[z, u, h]*g[s, h]/(8*n)
                        mass += wt
                        mu += wt*64*u
                        mw[i] += wt*64*n*s
                        mixed[i] += z*y*wt*64*n*s
                        losses[0] += wt*(64*u-uhat)**2/4096
                        losses[1] += wt*cost2[s]
                    for s in B:
                        key = (i, z, y, s)
                        marginal2[key] = marginal2.get(key, Q())+p*sum(g[s, h] for h in B)/2
                assert mass == Q(1, 4*n)
                prob += mass
                for s in B:
                    assert marginal2[i, z, y, s] == (64+y*s*lead)*Q(1, 128)
            assert prob == Q(1, 4)
            post[z, y] = (mu/prob, tuple(q/prob for q in mw))
        for u in B:
            marginal1[z, u] = sum(f[z, u, h] for h in B)/2
            assert marginal1[z, u] == (64+z*alpha*(8*u))*Q(1, 128)
        for i in range(n):
            for s in B:
                assert sum(marginal2[i, z, y, s] for y in B) == 1
    # Only after raw evaluation, test the reduction.
    base = Q(1+n*n, 2)-(80+9*sq(x))/8192
    extra = 8192*(sum(losses)/2-base)
    predicted = Q()
    for z in B:
        c, *v = panels[z]
        a = z*alpha
        # Rebuild the posterior from the mean pole, independently of H.
        coord = [4*c+3*a*dot(x, v)]
        for i, j in product(range(d), repeat=2):
            q = 3*a*(x[i]*v[j]-x[j]*v[i])*Q(1, 2)
            coord.extend((q, q))
        lane = 64*(1-a*a)+16+9*sq(x)-sq(coord)
        for y in B:
            expected = (8*a, scale(y, coord))
            assert post[z, y] == expected
            uhat, what = answers[z, y]
            lane += ((uhat-8*a)**2+dist(what, expected[1]))/2
        predicted += lane/2
    assert predicted == extra >= 0
    if panels[1] == panels[-1]:
        assert tuple(mixed) == scale(3*alpha, fan(x, panels[1][1:]))
    return Scored(tuple(losses), extra, tuple(mixed), tuple(marginal1.values()),
                  tuple(marginal2.values()), post)


def optimal_fixed(law, a, b):
    """Check each fixed-pair Bayes score using direct optimal predictions."""
    c, *v = b
    x = mean(law)
    n = 1+2*len(x)**2
    reports = {(z, y): (8*z*a, scale(y, plus(anchor(n, 4*c), scale(3*z*a, fan(x, v)))))
               for z, y in PAIR}
    sc = run(law, a, dict.fromkeys(B, b), reports)
    assert sc.posterior == reports
    assert sc.task_losses == (1-Q(64*a*a, 4096),
                              n*n-(16*c*c+9*a*a*sq(x)*sq(v))/4096)
    assert sc.extra >= 9*sq(x)
    return sc


def center(law, target, amp):
    n = 1+2*len(target)**2
    assert amp > 0 and amp**2 == 16+9*sq(target)
    panels = {z: (4/amp,)+scale(3*z/amp, target) for z in B}
    answers = {(z, y): (8*z, anchor(n, y*amp)) for z, y in PAIR}
    sc = run(law, 1, panels, answers)
    assert sc.extra == 9*dist(mean(law), target)
    return sc


def check_wedge():
    p = (Q(3, 5), Q(4, 5))
    q = (Q(4, 5), Q(-3, 5))
    r = Q(5, 9)
    laws = [poles(p), poles(q), poles(p, r), poles(q, r)]
    # Equal means obtained from non-collinear mixtures.
    s = (Q(3, 5), Q(-4, 5))
    laws += [poles((Q(1), Q(0)), Q(3, 5)), ((Q(1, 2), p), (Q(1, 2), s))]
    audits = []
    for a, panel in [(Q(1), (Q(0), Q(1), Q(0))),
                     (Q(1), (Q(0), Q(0), Q(1))),
                     (Q(-3, 5), chart((Q(5, 7), Q(-2, 9)))),
                     (Q(1), anchor(3, 1))]:
        scans = [optimal_fixed(law, a, panel) for law in laws]
        assert len({t.first_only for t in scans}) == len({t.second_only for t in scans}) == 1
        for i in (0, 2, 4):
            assert scans[i].task_losses == scans[i+1].task_losses
        assert scans[4] == scans[5]
        audits.append(scans)
    assert [s.joint[0] for s in audits[0]] == [3*mean(law)[0] for law in laws]
    assert [s.joint[0] for s in audits[1]] == [3*mean(law)[1] for law in laws]
    assert [s.extra for s in audits[-1]] == [9*sq(mean(law)) for law in laws]
    assert center(laws[0], p, Q(5)).extra == center(laws[1], q, Q(5)).extra == 0
    wrong = center(laws[1], p, Q(5)).extra
    assert wrong == 18
    for i in (0, 1):
        assert center(laws[i+2], mean(laws[i+2]), Q(13, 3)).extra == 0
    # Off-axis commands, non-radial replies, and varying hidden poles.
    beta = Q(-5, 13)
    panel = {-1: chart((Q(1, 7), Q(7, 12))), 1: chart((Q(2, 5), Q(-3, 11)))}
    rep = {(z, y): (z*y*3-2*z, tuple(Q(z*j-y, 3+j) for j in range(9)))
           for z, y in PAIR}
    off = [run(law, beta, panel, rep) for law in laws]
    assert off[4] == off[5] and off[0].extra != off[1].extra
    # Two adaptive scalar measurements in R^3 can miss both antipodes.
    u = (Q(1, 3), Q(2, 3), Q(-2, 3))
    assert sq(u) == 1
    for t in (u, scale(-1, u)):
        probe1 = (Q(0),)+scale(Q(1, 3), (2, 1, 2))
        v = optimal_fixed(poles(t), 1, probe1).joint[0]
        probe2 = (Q(0),)+scale(Q(1, 3), (-2, 2, 1)) if v == 0 else anchor(4, 1)
        assert v == optimal_fixed(poles(t), 1, probe2).joint[0] == 0
    return {"dimension": 2, "orientations": [p, q], "static_first_scores":
            [a[0].task_losses for a in audits], "recovered":
            [[audits[j][i].joint[0]/3 for j in (0, 1)] for i in range(6)],
            "fixed_optimum": [s.extra for s in audits[-1]], "adaptive_optimum": 0,
            "cross_extra": wrong, "off_axis": [s.extra for s in off],
            "three_space_blind_antipodes": u}
