"""Exact finite checks. No Lean output, model files, network or third-party code."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import product
import json

B = (0, 1)
WORLDS = tuple(product(B, repeat=2))
WATCHES = tuple(product(B, repeat=4))
D = 48                       # denominator for rho, c in the purchase experiment
N = 4 * D                    # denominator for scores in that experiment


def check(ok, *detail):
    if not ok:
        raise ArithmeticError(detail)


def digest(x):
    return sha256(json.dumps(x, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def channel_test():
    """Integrate over the private truth, all report maps and both public signs."""
    count = 0
    for d, a, i in product(range(9), B, B):
        joint = {(y, z): F(8 + (1 if z == y else -1)*d*(a == i), 32)
                 for y, z in WORLDS}
        check(all(v >= 0 for v in joint.values()))
        for z in B:
            check(sum(joint[y, z] for y in B) == F(1, 2))
        for y in B:
            check(sum(joint[y, z] for z in B) == F(1, 2))
        for report in WORLDS:
            accuracy = sum(p for (y, z), p in joint.items() if report[z] == y)
            optimum = F(1, 2) + F(d, 16)*(a == i)
            check(accuracy <= optimum and (report != B or accuracy == optimum))
            count += 1
    return {"advantage_grid": "0,1/16,...,1/2", "report_maps_checked": count}


def coin_moves(b, r, c):
    """All 2 skip actions and 4 maps of the *actual* second bit. Keep duplicates."""
    out = [(D, 0), (0, D)]
    for f in WORLDS:
        row = tuple(sum((D-r if b == b2 else r) * (f[b2] == i)
                        for b2 in B) - c for i in B)
        out.append(row)
    return tuple(out)


def fiber_choices(rows, priced):
    """All maps at one public (action, sign), jointly over the two next questions.

    Sum over private sources collapsed to this action BEFORE the public watcher
    takes its minimum. Identical numeric rows carry multiplicities, never a
    policy restriction. For free tests the last coordinate is a fairness flag.
    """
    single = Counter((sum(p[0] for p in choices), sum(p[1] for p in choices))
                     for choices in product(*rows))
    adaptive, committed = Counter(), Counter()
    for (left, nl), (right, nr) in product(single.items(), repeat=2):
        mass = nl * nr
        if priced:
            guard = (4 // len(rows)) * min(*left, *right)
        else:
            guard = int(left[0] == left[1] and right[0] == right[1])
        # Keep all four fixed worlds: there is no per-prefix reselection of i.
        adaptive[tuple(min(left[i], right[j]) for i, j in WORLDS) + (guard,)] += mass
        committed[left + right + (0,)] += mass
    return adaptive, committed


def add(a, b):
    """Cartesian product of two independent policy tables; combine equal scores."""
    out = Counter()
    for (i, j, k, l, g), n in a.items():
        for (p, q, r, s, h), m in b.items():
            out[i+p, j+q, k+r, l+s, min(g, h)] += n*m
    return out


def totals(parts, priced):
    """A split into two public actions; each occupied action has two public signs."""
    first = True
    for rows in parts:
        if not rows:
            continue
        a, b = fiber_choices(rows, priced)
        aa, bb = add(a, a), add(b, b)   # z=0,1, separate response tables
        if first:
            wild, fixed, first = aa, bb, False
        else:
            wild, fixed = add(wild, aa), add(fixed, bb)
    return wild, fixed


def collapse(wild, fixed, m0, m1, q, priced):
    """Exact worst scores for one first question, retaining a joint histogram."""
    now = (2*m0, 2*m1)
    hit = tuple(now[h[q]] for h in WORLDS)
    g = min(now) if priced else int(m0 == m1)
    joint, pre = Counter(), Counter()
    for (u, v, w, x, y), n in wild.items():
        value = min(hit[0]+u, hit[1]+v, hit[2]+w, hit[3]+x)
        joint[value, min(y, g)] += n
    for (u, v, w, x, _), n in fixed.items():
        value = min(hit[0]+min(u, w), hit[1]+min(u, x),
                    hit[2]+min(v, w), hit[3]+min(v, x))
        pre[value] += n
        if not priced:
            check((value >= 2*(m0+m1)) == (m0 == m1 and u == v and w == x))
    return joint, pre


def pareto(hist):
    best, points = None, []
    for x, y in sorted(hist, reverse=True):
        if best is None or y > best:
            points.append((x, y))
            best = y
    return points


def enumerate_paid(r, c):
    """Private B1 has two equiprobable values; q1 is public, so tables for
    q1=0 and q1=1 are disjoint. No restriction on buying at any branch.
    """
    rows = tuple(coin_moves(b, r, c) for b in B)
    qcounts = [(Counter(), Counter()) for q in B]
    # Because both B2 maps and their reversals are included, relabelling the
    # two private b's leaves the one-action row multisets unchanged.
    check(Counter(rows[0]) == Counter(rows[1]))
    cache = {}
    for f in WORLDS:
        parts = tuple(tuple(rows[b] for b in B if f[b] == a) for a in B)
        key = f[0] == f[1]
        if key not in cache:
            cache[key] = totals(parts, True)
        wild, fixed = cache[key]
        for q in B:
            joint, pre = collapse(wild, fixed, D*f.count(0), D*f.count(1), q, True)
            check(sum(joint.values()) == sum(pre.values()) == 6**8)
            qcounts[q][0].update(joint)
            qcounts[q][1].update(pre)
    check(qcounts[0] == qcounts[1])   # check symmetry, do not assume it
    hist, pre = qcounts[0]
    check(sum(hist.values()) == sum(pre.values()) == 4*6**8)
    return pareto(hist), max(pre), digest([sorted(hist.items()), sorted(pre.items())])


def direct_watch(r, c):
    """Independent literal evaluation over all 16 public selectors. In particular
    do not allow choosing different q2 for hidden b with the same (a,z).
    """
    checks = 0
    for q, f, t, h in product(B, WORLDS, range(12), WORLDS):
        first = 2*D*sum(f[b] == h[q] for b in B)
        pay = {}
        for b, z, j in product(B, repeat=3):
            # Include all-skip, all-buy, mixed, constant-output and reversed maps.
            k = (t + b*(t//2) + z*(t//3) + j*(t//4)) % 6
            pay[b, z, j] = coin_moves(b, r, c)[k][h[j]]
        scores = [first + sum(pay[b, z, w[2*f[b]+z]] for b, z in WORLDS)
                  for w in WATCHES]
        optimum = first + sum(min(sum(pay[b, z, j] for b in B if f[b] == a)
                                  for j in B) for a, z in WORLDS)
        check(min(scores) == optimum)
        checks += len(scores)
    return checks


def no_sign_reference(r, c):
    """Directly scan the 4*6^4 policies for each first question after forgetting z1."""
    left, right = (coin_moves(b, r, c) for b in B)
    values = []
    for q in B:
        best = -10**6
        for f in WORLDS:
            first = tuple(D*f.count(h[q]) for h in WORLDS)
            for x, y, u, v in product(left, left, right, right):
                if f[0] == f[1]:
                    # Both hidden b give the same action: the public q2 must be common.
                    end = (min(x[i]+u[i], y[j]+v[j]) for i, j in WORLDS)
                else:
                    end = (min(x[i], y[j])+min(u[i], v[j]) for i, j in WORLDS)
                best = max(best, min(a+b for a, b in zip(first, end)))
        values.append(best)
    check(values[0] == values[1])
    return F(values[0], 2*D)


def paid_grid():
    cells, counts, samples = [], 0, []
    for r in range(0, D//2+1, 4):
        for c in sorted({0, r//4, r//2, 3*r//4, r, 5*r//4, 2*D//3, D, 5*D//4}):
            actual, pre, signature = enumerate_paid(r, c)
            counts += direct_watch(r, c)
            silent = no_sign_reference(r, c)
            check(silent == F(1, 2) + F(max(0, r-c), D))
            # Only after solving for the full payoff histograms, compare to theory.
            base, gain, floor = 3*D, 2*r-4*c, 4*max(0, r-c)
            expect = [(base + max(0, gain), 0)]
            if floor > 0:
                expect.append((base + gain, floor))
            check(actual == pareto(set(expect)) and pre == N, r, c, actual, pre)
            row = {"rho": str(F(r, D)), "cost": str(F(c, D)),
                   "pareto_total_guard": [[str(F(x, N)), str(F(y, N))] for x, y in actual],
                   "oblivious": str(F(pre, N)), "no_sign": str(silent)}
            cells.append([row, signature])
            if r == D//2 and c <= r:
                samples.append(row)
    return {"grid_cells": len(cells), "literal_selector_scores": counts,
            "no_sign_tables_directly_scanned": 2*len(cells)*4*6**4,
            "policy_tables_per_first_question_per_cell": 4*6**8,
            "both_question_branches_counted_with_multiplicity": 2*len(cells)*4*6**8,
            "joint_precommit_histograms_sha256": digest(cells),
            "samples": samples}


def equipartition(weights, cells):
    """Direct integer bin packing, independent of every question and sign."""
    if sum(weights) % cells:
        return False
    weights = tuple(sorted(weights, reverse=True))

    @lru_cache(None)
    def place(i, caps):
        if i == len(weights):
            return max(caps) == 0
        for j, size in enumerate(caps):
            if size >= weights[i] and (j == 0 or caps[j-1] != size):
                nxt = caps[:j] + (size-weights[i],) + caps[j+1:]
                if place(i+1, tuple(sorted(nxt))):
                    return True
        return False

    return place(0, (sum(weights)//cells,)*cells)


def unrestricted(weights):
    """Two rounds, arbitrary weighted finite seed. All legal deterministic plans
    up to unreachable histories: 5 bits per private atom for a fixed first q.
    """
    m = len(weights)
    total = sum(weights)
    partitions = Counter(tuple(tuple(sorted(weights[b] for b in range(m) if f[b] == a))
                               for a in B) for f in product(B, repeat=m))
    qcounts = [(Counter(), Counter()) for q in B]
    for part, mul in partitions.items():
        rows = tuple(tuple(((w, 0), (0, w)) for w in grp) for grp in part)
        wild, fixed = totals(rows, False)
        for q in B:
            hist, pre = collapse(wild, fixed, sum(part[0]), sum(part[1]), q, False)
            for (value, flag), n in hist.items():
                check((value >= 2*total) == bool(flag), weights, value, flag)
                qcounts[q][0][value] += mul*n
            for value, n in pre.items():
                qcounts[q][1][value] += mul*n
    check(qcounts[0] == qcounts[1])
    adaptive, committed = qcounts[0]
    check(sum(adaptive.values()) == sum(committed.values()) == 2**(5*m))
    check((max(adaptive) == 2*total) == equipartition(weights, 4))
    check((max(committed) == 2*total) == equipartition(weights, 2))
    return {"weights": list(weights), "tables_per_first_question": 2**(5*m),
            "adaptive": str(F(max(adaptive), 2*total)),
            "oblivious": str(F(max(committed), 2*total)),
            "adaptive_optimal_tables": adaptive[max(adaptive)],
            "precommitted_optimal_tables": committed[max(committed)]}


def unpriced_grid():
    weights = [(1,)*m for m in range(1, 9)]
    weights += [(1, 1, 2, 2, 2), (1, 1, 2, 4), (1, 2, 3, 4),
                (2, 3, 3, 4), (1, 1, 1, 1, 4), (1, 2, 2, 3), (1, 1, 1, 1, 2, 2, 2)]
    rows = [unrestricted(w) for w in weights]
    for n, row in enumerate(rows[:8], 1):
        for key, divisor in (("adaptive", 4), ("oblivious", 2)):
            expect = F(1) if not n % divisor else 1-F(1, 2*n)
            check(F(row[key]) == expect, row)
    return rows


def maximal(vectors):
    """Four world scores, not four independently selected continuation plans."""
    out = []
    for v in sorted(set(vectors), reverse=True):
        # Already sorted by the first coordinate, including ties.
        if not any(w[1] >= v[1] and w[2] >= v[2] and w[3] >= v[3] for w in out):
            out.append(v)
    return tuple(out)


def minkowski(a, b):
    return maximal(tuple(x+y for x, y in zip(u, v)) for u, v in product(a, b))


def restricted(masks, rule, horizon):
    """Three hidden fair bits, observed through selected and orientable tests.
    Rule 0: reuse. Rule 1: consume chosen test. Rule 2: an emitted one disables
    the next test in cyclic order. Every legal operation depends only on menu.
    """
    def options(menu):
        for k, mask in enumerate(masks):
            if menu & (1 << k):
                for flip in B:
                    y = menu & ~(1 << k) if rule == 1 else menu
                    z = menu & ~(1 << ((k+1) % len(masks))) if rule == 2 else y
                    yield (mask ^ (255*flip)), y, z

    @lru_cache(None)
    def extract(t, menu, s):
        if not t:
            return True
        return any((s & ~f).bit_count() == (s & f).bit_count()
                   and extract(t-1, y, s & ~f) and extract(t-1, z, s & f)
                   for f, y, z in options(menu))

    @lru_cache(None)
    def play(t, menu, s):
        # Unnormalized expected hits-minus-misses times 2^(t-1) for positive t.
        if not t:
            return ((0, 0, 0, 0),)
        row = [[], []]
        for f, y, z in options(menu):
            left, right = s & ~f, s & f
            by_action = minkowski(play(t-1, y, left), play(t-1, z, right))
            future = minkowski(by_action, by_action)  # both signs, independent tables
            delta = (right.bit_count()-left.bit_count()) * 2**(t-1)
            for q in B:
                now = tuple(delta*(2*h[q]-1) for h in WORLDS)
                row[q].extend(minkowski((now,), future))
        zero, one = map(maximal, row)
        # Given a fixed controller and world, the public selector picks the worse q.
        return maximal(tuple(min(x, y) for x, y in zip(u, v))
                       for u, v in product(zero, one))

    start = (horizon, (1 << len(masks))-1, 255)
    front = play(*start)
    value = F(horizon, 2) + F(max(map(min, front)), 8*2**horizon)
    possible = extract(*start)
    check(possible == (value == F(horizon, 2)), start, rule, value)
    return {"tests": list(masks), "rule": rule, "horizon": horizon,
            "frontier_size": len(front), "dp_states": play.cache_info().currsize,
            "extractable": possible, "adaptive_hits": str(value)}


def access_grid():
    # Bit j of a mask is its value at hidden source point j. 170,204,240 are
    # the three ordinary binary digits; 60 is the XOR of the two higher digits.
    return [restricted(masks, rule, t)
            for masks, rule, t in product([(170, 204, 240), (170, 204, 240, 60)],
                                          range(3), (2, 3))]


def main():
    record = {"channel": channel_test(), "weighted_seed": unpriced_grid(),
              "paid_controller": paid_grid(), "restricted_access": access_grid()}
    print(json.dumps(record, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
