"""Finite kernels for all worked examples. No network, random draws, or floating point."""
from fractions import Fraction as Q
from itertools import product
from engine import Stage, Edge


def pure(n):
    return tuple(tuple(Q(i == j) for j in range(n)) for i in range(n))


def grid(n):
    return tuple((Q(n-i,n),Q(i,n)) for i in range(n+1))


def plain(nout, view, commands, laws=None):
    commands = tuple(tuple(tuple(edges) for edges in acts) for acts in commands)
    if laws is None:
        laws = pure(len(commands[0]))
    return Stage(nout, tuple(view), (commands,), ((laws,)*(max(view)+1),))


def gate(aligned):
    """A private report on a fair public task label, followed by a read or guess."""
    first = plain(2, [0], [[[
        Edge(Q(1,2), q, (q if aligned else 1-q,), int(((r >> q) & 1) != q)) for q in (0,1)]
        for r in range(4)]])
    last = plain(1, [0,1], [[[
        Edge(Q(1,2), 0, (paid,), int(((lo,hi)[t] if paid else guess) != q*t)) for t in (0,1)]
        for paid,guess,lo,hi in product(range(2),repeat=4)] for q in (0,1)])
    return first, last


def evidence(related, width):
    """Two independent isolatable scoring rounds. Z selects the useful probe.
    The first question is to guess an independent hidden fair bit, with no read.
    Its constant Bayes risk 1/2 has already been integrated. Any first report is private.
    """
    launch = plain(4, [0], [[[
        Edge(Q(1,2) if related and z == r else Q(0) if related else Q(1,4), 2*z+r, (0,), Q(1,2))
        for z,r in product(range(2),repeat=2)]]])
    write = plain(4*width, [0,1,0,1], [[[
        Edge(Q(1,2), (z*width+m)*2+q, (0,), 0) for q in range(2)]
        for m in range(width)] for z,r in product(range(2),repeat=2)])
    views, experiments = [], []
    for z,m,q in product(range(2),range(width),range(2)):
        views.append(2*m+q)
        acts = [[Edge(Q(1,2), 0, (0,), int(guess != (truth ^ q))) for truth in (0,1)]
                for guess in (0,1)]
        for probe, lo, hi in product(range(2),repeat=3):
            err = Q(1,8) if probe == (z ^ q) else Q(3,8)
            acts.append([Edge((err if flip else (1-err))/2, 0, (1,),
                              int((lo,hi)[truth ^ flip] != (truth ^ q)))
                         for truth,flip in product(range(2),repeat=2)])
        experiments.append(acts)
    return launch, write, plain(1, views, experiments)


def blind(remember, denominator=8):
    """Hidden task i demands both actions equal i. Only the charged cell can pass action 1."""
    first = plain(4, [0,0], [[[Edge(1, 2*i+a, (0,), 0)] for a in range(2)]
                         for i in range(2)], grid(denominator))
    last = plain(1, [0,1,0,1] if remember else [0]*4, [[[
        Edge(1, 0, (0,), int(a != i or b != i))] for b in range(2)]
        for i,a in product(range(2),repeat=2)], grid(denominator))
    return first, last


def toggles(n):
    """An unobserved bit and two additive hard costs. All 2^n control words are legal."""
    step = plain(2,[0,0],[[[Edge(1,x,(0,1),0)],
                          [Edge(Q(2,3),x,(1,0),0), Edge(Q(1,3),1-x,(1,0),0)]]
                         for x in (0,1)])
    return (step,)*n


def dyadic(n):
    """One fair branch carries the bit, one writes the selected bit."""
    step = plain(2,[0,0],[[[Edge(Q(1,2),x,(0,),0),Edge(Q(1,2),a,(0,),0)]
                           for a in (0,1)] for x in (0,1)])
    return (step,)*n


def tiny(seed, length=3):
    """Small nonstationary family. Includes zero-probability violations, hidden
    collisions, settings shared by both visible rows, and partial row legality.
    """
    value = seed+100
    def draw(stop):
        nonlocal value
        value = (1664525*value + 1013904223) % (2**32)
        return (value >> 11) % stop

    chain = []
    for t in range(length):
        view = [0, 1, draw(2)]
        menus, worlds = [], []
        for g in range(1+int(t == 1 and seed%3 == 0)):
            menus.append(tuple((grid(2) if (seed+t+y)%3 == 0 else pure(2)) for y in range(2)))
            states = []
            for x in range(3):
                acts = []
                for a in range(2):
                    p = Q(draw(5),4)
                    branches = []
                    for chance in (p,1-p):
                        dest = draw(3)
                        fee = (draw(2), draw(3))
                        legal = not a or draw(7) > 0
                        branches.append(Edge(chance,dest,fee,Q(draw(6),5),legal))
                    acts.append(tuple(branches))
                states.append(tuple(acts))
            worlds.append(tuple(states))
        chain.append(Stage(3, tuple(view), tuple(worlds), tuple(menus)))
    return tuple(chain)
