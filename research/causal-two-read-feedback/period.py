"""Finite rational two-read tables at the period-two transition.

Only the method and the index of a rank interval survive an input.
Commands, second measurements and answers are compiled from finite labels.
The fixed data consist entirely of integers and fractions.
"""
import argparse
from fractions import Fraction as Q
import json

from plateau import doubling_closure, edges
from raw import SIGNS, binary


C = Q(2, 3)


def target(x):
    return 1-2*((x-C)/C)**2


def first_action(beta, l, r):
    """The crossing of the two endpoint quadratics, clipped to their centres."""
    y = (l+r)/2 + beta*(target(r)**2-target(l)**2)/(2*(r-l))
    return min(r, max(l, y))


class PeriodTwo:
    def __init__(self, n, sigma, split):
        self.n, self.sigma, self.split = n, sigma, split
        if n < 0 or sigma not in (Q(1, 3), Q(3, 8)):
            raise ValueError("use nonnegative n and sigma in {1/3,3/8}")
        self.beta = sigma**2/9
        self.budget = self.beta*(1+Q(1, 4**n))
        factors = (Q(1), Q(3, 2), Q(5, 2)) if sigma == Q(1, 3) else (Q(1), Q(2))
        key = [Q(i, 8) for i in range(1, 8)] + [Q(1, 16), C, C-Q(1, 4), C+Q(1, 4)]
        # Even iterates create all required larger radii about C.
        for factor in factors:
            key.extend(C+s*factor/(1 << (n+3)) for s in SIGNS)
        cuts = doubling_closure(key)
        self.step = edges(cuts)
        self.table, self.worst = [], Q(0)
        extended = cuts+(Q(1),)
        for i, l in enumerate(cuts):
            r = extended[i+1]
            a = first_action(self.beta, l, r)
            self.table.append(a)
            for x in (l, r):
                fee = (a-x)**2+self.beta*target(x)**2
                self.worst = max(self.worst, fee)
                assert fee <= self.budget
            for digit, j in enumerate(self.step[i]):
                assert extended[j] <= (l+digit)/2 and (r+digit)/2 <= extended[j+1]
        assert len(cuts) <= 2*len(factors)*(n+4)+14

    def widths(self):
        return ((1+self.split)*len(self.table), 2*(1+self.split), 4)

    def advance(self, state, digit, sign):
        return sign if self.split else 1, self.step[state[1]][digit]

    def first(self, state):
        return self.table[state[1]]

    @staticmethod
    def hand(state, z):
        return state[0], z

    @staticmethod
    def second(tag):
        return Q(0), Q(tag[0]*tag[1])

    @staticmethod
    def save(tag, y):
        return tag[1], y

    @staticmethod
    def reply(last, question):
        if question not in ("U", "V"):
            raise ValueError("question must be U or V")
        return last[0] if question == "U" else last[1]


def demo(n, sigma, split, digits, modes, z, y, query):
    if len(digits) != len(modes) or set(digits+modes)-set("01"):
        raise ValueError("digits and modes must be binary words of the same length")
    w = PeriodTwo(n, sigma, split)
    state = (1, 0)
    for bit, mode in zip(digits, modes):
        state = w.advance(state, int(bit), 2*int(mode)-1)
    log = {"widths": w.widths(), "normalized_cap": str(w.budget), "pre": state,
           "first": str(w.first(state))}
    tag = w.hand(state, z)
    del state
    log.update(mid=tag, second=list(map(str, w.second(tag))))
    last = w.save(tag, y)
    del tag
    log.update(last=last, question=query, reply=w.reply(last, query))
    return log


def check_period():
    results = {}
    for sigma, leading in ((Q(1, 3), 6), (Q(3, 8), 4)):
        sizes = {}
        for n in (0, 1, 4, 8, 16, 32, 64, 128):
            w = PeriodTwo(n, sigma, False)
            sizes[str(n)] = w.widths()[0]
            if n >= 32:
                assert sizes[str(n)]-sizes[str(n//2)] == leading*n//2
            if n == 8:
                x, state = Q(0), (1, 0)
                for digit in (1, 0, 1, 1, 0, 1, 0, 1):
                    x, state = (x+digit)/2, w.advance(state, digit, 1)
                    a = w.first(state)
                    b = {z: w.second(w.hand(state, z)) for z in SIGNS}
                    answers = {(z, y): w.save(w.hand(state, z), y) for z in SIGNS for y in SIGNS}
                    assert binary(C, w.beta, x, 1, a, b, answers)[1] <= w.budget
        results[str(sigma)] = sizes
    return {"allocated_names_per_method": results,
            "trace": demo(8, Q(1, 3), True, "01100110101", "11001001110", -1, -1, "V")}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--n", type=int, default=8)
    p.add_argument("--sigma", type=Q, default=Q(1, 3))
    p.add_argument("--split", action="store_true")
    p.add_argument("--digits", default="01100110101")
    p.add_argument("--modes", default="11001001110")
    p.add_argument("--z", type=int, choices=(-1, 1), default=-1)
    p.add_argument("--y", type=int, choices=(-1, 1), default=-1)
    p.add_argument("--query", choices=("U", "V"), default="V")
    a = p.parse_args()
    print(json.dumps(demo(a.n, a.sigma, a.split, a.digits, a.modes, a.z, a.y, a.query),
                     sort_keys=True, indent=2))
