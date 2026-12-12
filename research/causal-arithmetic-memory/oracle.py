"""Exact arithmetic audit. No dependencies on Lean code, external data or files.

The unknown physical accuracy is *not* replaced when evaluating a surrogate.
Rational bounds bracket the explicit irrational in README.md. Chronological
letters are pairs (A,B); labels 0..3 mean 2*A+B.
"""
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from math import gcd
import json


def check(p):
    if not p:
        raise ValueError("arithmetic check failed")


B = (0, 1)
O = tuple(product(B, repeat=2))
ROOT = (1, 1, 2)
CELLS = tuple(product(B, (1, 2)))
TABLES = tuple(product(B, repeat=4))


def advance(z, o):
    x, y, D = z
    a, b = o
    return (x + a*D, (b+1)*D-y, 2*D)


def raw_losses(word, w):
    joint = {(m, h): F(1, 4) for m, h in O}
    for a, b in word:
        nxt = {(m, h): 0 for m, h in O}
        for (m, h), mass in joint.items():
            p1 = F((1+4*(1-h)+2*b if m else 1+4*h+2*a), 8)
            for port in B:
                sensor = w if b == m ^ port else 1-w
                for bit in B:
                    nxt[m, bit] += mass*sensor*(p1 if bit else 1-p1)/4
        joint = nxt
    pword = sum(joint.values())
    check(pword == F(1, 4**len(word)))
    prices, ties = [], 0
    for r, j in CELLS:
        p = [sum(joint[m, i]*(w if r == m else 1-w) for m in B) for i in B]
        check(sum(p) == pword/2)
        t = F(1, 4)+F(j, 6)
        costs = ((1-t)*p[1]/(2*pword), t*p[0]/(2*pword))
        ties += costs[0] == costs[1]
        prices.append(costs)
    risk = {a: sum(p[i] for p, i in zip(prices, a)) for a in TABLES}
    opt = min(risk.values())
    return ({a: t-opt for a, t in risk.items()}, ties)


def check_transfer():
    weights = tuple(map(F, ("1/2", "2/3", "3/4", "5/6", "11/12", "1")))
    comparisons = ties = histories = 0
    ratio = F(0)
    for n in range(4):
        for word in product(O, repeat=n):
            histories += 1
            costs = {}
            for w in weights:
                costs[w], t = raw_losses(word, w)
                ties += t
            for w, v in product(weights, repeat=2):
                if w == v:
                    continue
                for tag in TABLES:
                    gap = abs(costs[w][tag]-costs[v][tag])
                    check(2*gap <= abs(w-v))
                    ratio = max(ratio, gap/abs(w-v))
                    comparisons += 1
    check(ties > 0)
    return dict(histories=histories, table_comparisons=comparisons, tied_branches=ties,
                largest_observed_lipschitz_ratio=str(ratio))


def truncations():
    A, D = 2, 4
    vals = []
    for n in range(4):
        vals.append((A, D))
        if n:
            check(D & (D-1) == 0 and gcd(A, D) == 1)
        Q = D**(n+3)
        A, D = A*(Q//D)+1, Q
    return vals


def bracket(vals):
    A, d = vals[2]
    Q = vals[3][1]
    lo, hi = A*(Q//d)+1, A*(Q//d)+2
    check(0 < lo < hi < Q)
    return lo, hi, Q


def records(bounds, count=300000):
    # Exact nearest-integer intervals certify every comparison up to count,
    # not a rounded continued fraction from a floating-point approximation.
    lo, hi, Q = bounds
    rows = []
    bestlo = besthi = Q
    for d in range(1, count+1):
        a, b = lo*d, hi*d
        k = (2*a + Q)//(2*Q)
        check(k == (2*b+Q)//(2*Q))
        a -= k*Q
        b -= k*Q
        check(a*b > 0)
        left, right = sorted((abs(a), abs(b)))
        if right < bestlo:
            if d > 1:
                check(2*d*bestlo >= Q)
                old = rows[-1]
                check(d*old[1] != k*old[0])
            rows.append((d, k))
            bestlo, besthi = left, right
        else:
            check(besthi < left)
    return dict(through=count, record_denominator_numerator=rows,
                spacing_checks=len(rows)-1)


def orbit_code(A, d):
    # Exact four-floor implementation of the surrogate's canonical quotient.
    # All edge checks use independent integer dyadic representatives.
    def floors(z):
        x, y, D = z
        return tuple((3*(p*x+(d-p)*u))//D for p in (A, d-A) for u in (y, D-y))

    reps = [ROOT]
    ranks = {floors(ROOT): 0}
    answers, edges = [], []
    for z in reps:
        row, nexts = floors(z), []
        answers.append(tuple(int(row[2*r] >= d*j) for r, j in CELLS))
        for a, b in O:
            v = tuple((row[2*r+1-i]+3*(p*a+(d-p)*e))//2
                      for r, p in enumerate((A, d-A)) for i, e in enumerate((b, 1-b)))
            u = advance(z, (a, b))
            check(v == floors(u))
            if v not in ranks:
                ranks[v] = len(reps)
                reps.append(u)
            nexts.append(ranks[v])
        edges.append(tuple(nexts))

    def ids(rows):
        index = {}
        return [index.setdefault(row, len(index)) for row in rows]

    lab = ids(answers)
    sizes = [len(set(lab))]
    while True:
        new = ids((lab[i], tuple(lab[j] for j in children)) for i, children in enumerate(edges))
        if new == lab:
            break
        lab = new
        sizes.append(len(set(lab)))
    minimized = {}
    for i, children in enumerate(edges):
        row = (answers[i], tuple(lab[j] for j in children))
        check(row == minimized.setdefault(lab[i], row))
    return minimized, sizes, len(reps)


def actual_crossing(vals, bounds):
    # Search for a near-threshold terminal word. Then run the writer on the
    # visible bits only. Its decisions are evaluated under the original law.
    A, d = vals[1]
    v = F(A, d)
    lo, hi, Q = bounds
    low, high = F(lo, Q), F(hi, Q)
    eps = F(1, vals[2][1])
    check(v < low < high < v+2*eps)
    machine, sizes, count = orbit_code(A, d)
    D = 2**21
    rhs = (D*d-2)//3
    check(3*rhs == D*d-2)
    x = rhs//A
    x -= (x+1) % 2
    while x > 1:
        y, rem = divmod(rhs-A*x, d-A)
        if not rem and y > 0 and y % 2:
            break
        x -= 2
    check(0 < x < D and 0 < y < D and x % 2 == y % 2 == 1)
    z = (x, y, D)
    rev = []
    while z[2] > 2:
        X, Y, e = z
        half = e//2
        a, b = X//half, Y//half
        before = (X-a*half, (b+1)*half-Y, half)
        check(advance(before, (a, b)) == z)
        rev.append((a, b))
        z = before
    check(z == ROOT)
    word = tuple(reversed(rev))
    index = 0
    for letter in word:
        index = machine[index][1][O.index(letter)]
    table = machine[index][0]
    old, _ = raw_losses(word, v)
    check(old[table] == 0)

    def scores(w):
        return [((1-w)*x+w*y if r else w*x+(1-w)*y)/D-F(j, 3) for r, j in CELLS]

    ms, ml, mh = scores(v), scores(low), scores(high)
    check(ms[0] < 0 < ml[0] and not table[0])
    check(all(a*b > 0 for a, b in zip(ml, mh)))
    # The true optimum is unchanged between low and high, so the regret
    # is affine throughout the certified interval containing the true alpha.
    risk_bounds = sorted(raw_losses(word, u)[0][table] for u in (low, high))
    check(0 < risk_bounds[0] <= risk_bounds[1] <= eps)
    payload = json.dumps(list(machine.values()), separators=(",", ":")).encode()
    return dict(surrogate=str(v), raw_names=count, by_depth=sizes,
                quotient_sha256=sha256(payload).hexdigest(), table=table,
                word="".join(str(2*a+b) for a, b in word), xy_den=[x, y, D],
                signed_surrogate_margin=str(ms[0]), original_regret_interval=list(map(str, risk_bounds)),
                certified_all_word_tolerance=str(eps))


def scales(vals):
    # The small terms use the arrangement width, not dynamic enumeration.
    # At a truncated A/d in lowest terms every h < d has |h*A/d-j| >= 1/d.
    # The upper tail 2/Q therefore leaves at least 1/(2d) whenever Q>=4d^2.
    rows = []
    for n in (1, 2, 3):
        A, d = vals[n]
        Q = d**(n+3)
        check(gcd(A, d) == 1 and Q >= 4*d*d)
        peak_eps = F(1, 131072*d*d)
        check(2048*d*peak_eps < F(1, 32*d))
        peak_names = (d*d+255)//256
        row = dict(index=n, truncated_den=d, peak_epsilon=str(peak_eps),
                   peak_lower_names=peak_names, peak_price_lower=str(peak_eps*peak_names))
        if n < 3:
            dip_eps = F(1, Q)
            names = (12*d)**2+1
            row.update(dip_epsilon=str(dip_eps), dip_upper_names=names, dip_price_upper=str(dip_eps*names))
        rows.append(row)
    middle = rows[1]
    check(F(rows[2]["peak_epsilon"]) < F(middle["dip_epsilon"]) < F(middle["peak_epsilon"]))
    ratio = F(middle["peak_price_lower"])/F(middle["dip_price_upper"])
    check(ratio > 10**11)
    return dict(scales=rows, middle_peak_over_dip_at_least=str(ratio))


def main():
    vals = truncations()
    bounds = bracket(vals)
    result = dict(transfer=check_transfer(), alpha_lower_upper_den=bounds,
                  records=records(bounds), operational=actual_crossing(vals, bounds), symbolic=scales(vals))
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
