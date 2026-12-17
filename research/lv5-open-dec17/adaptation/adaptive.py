#!/usr/bin/env python3
"""A live, single-state ternary representation updater, separate from the panel.
Only queried credit, not the correctness of past guesses, enters learning.
On the test trace every fourth mode toggles. This is a mechanism check
for the displayed sticky implementation, not its hardest sequence.
"""
import json
from math import isqrt
from random import Random

class TernaryDebt:
    def __init__(self, coins):
        self.coins = coins  # independent draw stream in simulation
        self.epoch = 1
        self.left = 1
        self.debt4 = 0
        self.ledger16 = 0
        self.prev_mode = 0

    def choose(self):
        self.ledger16 += 1
        h = isqrt(self.epoch-1) + 1
        numerator = 5*self.debt4
        # A with probability λ/(λ+1/5), λ=Q/h, Q=debt4/4.
        return self.coins.randrange(numerator+4*h) < numerator

    @staticmethod
    def encode(record, codeA):
        assert record in (0,1,2)
        return int(record==1) if codeA else int(record==2)

    def reply(self, m, codeA, response):
        # No access to x except through a legal read (supplied by the harness).
        if response is not None:
            return response, False, False
        self.prev_mode ^= 1
        request = not codeA and not m
        self.debt4 = max(0, self.debt4+4*int(request)-1)
        self.left -= 1
        if self.left == 0:
            self.epoch *= 2
            self.left = self.epoch
            self.debt4 = 0
        if request and self.ledger16 >= 16:
            self.ledger16 -= 16
            return None, True, True
        return (m if codeA else (2 if m else 0)), request, False

def run(label, seed, ticks=2**20):
    p = TernaryDebt(Random(seed))
    nature = Random(seed+100)
    mode = mistakes5 = intended5 = asked = paid = changes = a_used = 0
    for t in range(1, ticks+1):
        if t % 4 == 0:
            mode ^= 1
        codeA = p.choose()
        # Content is drawn independently after the code choice, never inspected by choose().
        if label == 'half': x=nature.choice([0,1,2,2])
        elif label == 'heavy': x=nature.getrandbits(1)
        elif label == 'light': x=2
        elif label == 'alternating': x=(nature.getrandbits(1) if (t//8192)%2 else 2)
        elif label == 'asymmetric': x=nature.choice([0,1,2,2,2,2,2])
        else: raise ValueError
        m = p.encode(x,codeA)
        arm = p.prev_mode
        miss = arm != mode
        changes += int(miss)
        a_used += int(miss and codeA)
        decision, request, buy = p.reply(m,codeA,None if miss else x)
        if buy:
            assert arm ^ 1 == mode
            decision = x
        cost5 = int(decision != x)*(1 if x==2 else 5)
        mistakes5 += cost5
        if not request: intended5 += cost5
        asked += int(request)
        paid += int(buy)
        assert p.prev_mode == mode and 16*paid <= t and m in (0,1)
    assert changes*4 == ticks and asked >= paid and 0 <= mistakes5-intended5 <= 5*(asked-paid)
    return {"seed":seed,"trace":label,"ticks":ticks,"misses":changes,"requested":asked,
            "paid":paid,"effective_fraction_A_on_misses":a_used/changes,
            "intended_per_miss":intended5/(5*changes),"actual_per_miss":mistakes5/(5*changes),
            "actual_per_tick":mistakes5/(5*ticks)}

if __name__ == "__main__":
    print(json.dumps([run(label,290+i) for i,label in enumerate(
          ("half","heavy","light","alternating","asymmetric"))], indent=2,sort_keys=True))
