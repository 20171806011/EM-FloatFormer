"""Post-recovery cross-check, not a copy of the earlier transcript.

An independent table builder for a measure-zero setting of the analytic family.
Only the final latent-state cross-check reuses wedge.run.  No fitting or RNG.
"""
from bisect import bisect_right
from fractions import Fraction as Q
from hashlib import sha256
import json
import sys
from typing import NamedTuple

from exact import exact_data
import wedge

SIGNS = (-1, 1)


def line(x):
    return Q(1, 2) + x/4


def mark(j):
    return 1 if j % 2 else -1


def tune(t):
    return 8*t/(9-t*t)


def floor_tune(target, prec):
    # Largest eligible dyadic; comparisons are rational, not binary64.
    scale = 1 << prec
    left, right = 0, scale
    while left < right:
        mid = (left+right+1)//2
        if tune(Q(mid, scale)) <= target:
            left = mid
        else:
            right = mid-1
    assert tune(Q(left, scale)) <= target < tune(Q(left+1, scale))
    return left


class Table(NamedTuple):
    move: tuple      # [old m][digit] -> new m
    hand: tuple      # [m][first receipt > 0] -> j
    ticks: tuple     # [j]
    prec: int

    def cmd(self, j):
        t = Q(self.ticks[j], 1 << self.prec)
        b = (9-t*t)/(9+t*t), mark(j)*6*t/(9+t*t)
        assert b[0]**2+b[1]**2 == 1
        return b

    def save(self, j, y):
        return 2*j+int(y > 0)

    def answer(self, last, task):
        j, positive = divmod(last, 2)
        t = Q(self.ticks[j], 1 << self.prec)
        amp = 4*(9+t*t)/(9-t*t)
        if not task:
            return 8*mark(j)
        return (1 if positive else -1)*amp, Q(), Q()


def direct(table, state, x, negate=False):
    # External evaluator only. A mid-state never sees x, the word, m, or z.
    panels = {}
    reports = {}
    for z in SIGNS:
        j = table.hand[state][int(z > 0)]
        c, v = table.cmd(j)
        panels[z] = c, -v if negate else v
        for y in SIGNS:
            last = table.save(j, y)
            reports[z, y] = (table.answer(last, 0), table.answer(last, 1))
    assert panels[1] != panels[-1]
    law = wedge.poles((Q(1),), line(x))
    return wedge.run(law, Q(1), panels, reports).extra


def compile_challenge(n, k):
    # Analytic perturbation parameter u=0 (identity), not a typical setting.
    d = n % 2
    D = n*n + d
    seams = tuple(Q(i*n+d*(i % 2), D) for i in range(n+1))
    assert seams[0] == 0 and seams[-1] == 1
    orbit = set()
    for x in seams[1:-1]:
        while x and x not in orbit:
            orbit.add(x)
            x = (2*x) % 1
    assert all(0 < x < 1 and ((2*x) % 1 in orbit | {0}) for x in orbit)
    cuts = (Q(), *sorted(orbit), Q(1))
    # The intervals are [a,b) with closure used for the risk checks.
    cells = tuple(zip(cuts[:-1], cuts[1:], strict=True))
    # Independent orbitBill: bounded powers of 2 on integer residues, not
    # the loop closing fractions above.  stage_balance concerns the exact
    # real-command floor, not the positive-slack digital budget.
    bills = []
    for m in range(1, len(cells)+1):
        residues = {((i*n + d*(i%2))*pow(2, j, D)) % D
                    for i in range(1, n) for j in range(m+1)} - {0}
        bills.append(1+len(residues))
        if m < len(cells):
            assert bills[-1] > m
        else:
            assert bills[-1] == m and {Q(r, D) for r in residues} == orbit
    moves, hands = [], []
    for lo, hi in cells:
        row = []
        for bit in (0, 1):
            left, right = (lo+bit)/2, (hi+bit)/2
            j = bisect_right(cuts, left)-1
            assert cuts[j] <= left < right <= cuts[j+1]
            row.append(j)
        moves.append(tuple(row))
        i = bisect_right(seams, lo)-1
        assert seams[i] <= lo < hi <= seams[i+1]
        hands.append(tuple(sorted((i, i+1), key=mark)))
    # No useless states or padding; start at zero.
    reachable = {0}
    while True:
        more = {m for old in reachable for m in moves[old]} - reachable
        if not more:
            break
        reachable |= more
    assert reachable == set(range(len(cells)))
    assert {j for hand in hands for j in hand} == set(range(n+1))
    # Center locations are the two alternating knots, in the [1/2,3/4] axis.
    tokens = tuple(line(Q(2*n*j+d*(1+(-1)**j), 2*D)) for j in range(n+1))
    B = (n-1)*(2*D)**n
    nu = min(Q(1, 2048*B**2), Q(n, 100*D))
    bound = nu**2 / (8192*n*D)
    extra = 0
    while Q(1, 1 << extra) > bound:
        extra += 1
    prec = 2*k+extra
    table = Table(tuple(moves), tuple(hands),
                  tuple(floor_tune(c, prec) for c in tokens), prec)
    tuned = tuple(tune(Q(t, 1 << prec)) for t in table.ticks)
    best = Q(9, 32*D)
    limit = best + Q(9, 64)*(nu/(1 << k))**2/(16*n*D)
    peak, cheap = Q(), Q()
    raw_count = 0
    for state, (lo, hi) in enumerate(cells):
        active = hands[state]
        assert tuple(map(mark, active)) == SIGNS
        # Each fixed table row has convex quadratic excess, so endpoints suffice.
        for x in (lo, hi):
            bill = Q(9, 2)*sum((line(x)-tuned[j])**2 for j in active)
            ideal = Q(9, 2)*sum((line(x)-tokens[j])**2 for j in active)
            peak, cheap = max(peak, bill), max(cheap, ideal)
            assert ideal <= best and bill <= limit
        # Raw latent probability summation once per original interval.
        if lo in seams:
            bill = Q(9, 2)*sum((line(lo)-tuned[j])**2 for j in active)
            assert direct(table, state, lo) == bill
            raw_count += 1
    assert cheap == best <= peak <= limit and raw_count == n
    flipped = direct(table, 0, Q(), negate=True)
    assert flipped == Q(9, 2)*sum((line(Q())+tuned[j])**2 for j in hands[0])
    assert flipped > 9*line(Q())**2 > limit
    return {"n": n, "k": k, "names_before_witness": len(cells),
            "orbit_bills_for_first_m_1_to_witness": bills,
            "names_middle": n+1, "names_last": 2*(n+1),
            "transition_edges": 2*len(cells), "endpoint_checks": 2*len(cells),
            "raw_comparisons": raw_count, "flipped_first_state": flipped,
            "precision": prec, "ideal_peak": cheap, "digital_peak": peak,
            "calibrated_limit": limit, "slope_for_almost_every_setting": 2*(n-1)-(n//2 if d==0 else 1),
            "table_sha256": sha256(json.dumps(table, separators=(",",":")).encode()).hexdigest()}


def directions():
    out = []
    for k in range(3, 11):
        t = Q(1, 1 << k)
        delta = 2*t
        def joint(x, y):
            return (max(abs(x),abs(y)) <= 2*delta/3+delta**2
                    and abs(x+y) <= 2*delta**2)
        assert joint(t, -t) and not joint(t, t)
        out.append([t, delta, joint(t, -t), joint(t, t)])
    return out


if __name__ == "__main__":
    if sys.flags.optimize:
        raise RuntimeError("Enable assertions")
    data = {"identity_not_typical": [compile_challenge(n, 3) for n in range(2, 11)],
            "joint_test_n3": directions()}
    print(json.dumps(exact_data(data), sort_keys=True, indent=2))
