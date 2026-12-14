"""Exact, offline falsification checks for continuous transfer. No floating point."""
from fractions import Fraction as F
from itertools import product, permutations, combinations
from math import ceil
import json


def dist(rho, x, left, right):
    assert -1 <= left <= right <= 1
    return (right-left)*(2+x*rho*(left+right))/4


def frontier(rho, budget, r):
    s = min(budget, F(r, r+1))
    return F(1, 2) - rho/4*(1+s-s*s+s**3*(1-F(1, r*r))/3)


def enumerate_adc():
    """All first gates, including asymmetric/disconnected, optimized second decisions."""
    rho, M = F(3, 4), 8
    # Conditional bin numerators, denominator 256
    p = [[int(256*dist(rho, x, -1+F(2*i, M), -1+F(2*i+2, M)))
          for i in range(M)] for x in (-1, 1)]
    assert p[1] == [11, 17, 23, 29, 35, 41, 47, 53] and p[0] == p[1][::-1]
    checks = []
    for r in (1, 2):
        b = F(1, 2)
        opt, dual, equalities = 10**9, 10**9, 0
        s = min(b, F(r, r+1))
        lam = rho/4*((1-s)**2-(s/r)**2)
        target = frontier(rho, b, r)
        target_int = target*2*256**2
        assert target_int.denominator == 1
        # Each code emits one of two immediate answers or one of r continuation labels.
        for code in product(range(r+2), repeat=M):
            masses = [[0, 0] for _ in range(r+2)]
            for i, j in enumerate(code):
                masses[j][0] += p[0][i]
                masses[j][1] += p[1][i]
            loss = 256*(masses[0][1]+masses[1][0])
            for lo, hi in masses[2:]:
                loss += sum(min(lo*pm, hi*pp) for pm, pp in zip(*p))
            costs = [sum(u[x] for u in masses[2:]) for x in (0, 1)]
            if max(costs) <= 128:
                opt = min(opt, loss)
            price = int(lam*256)
            assert price == lam*256
            penalized = loss + price*(sum(costs)-256)
            assert penalized >= target_int
            equalities += penalized == target_int
            dual = min(dual, penalized)
        assert opt == target_int == dual
        checks.append(dict(r=r, first_gates=(r+2)**M, dual_equalities=equalities,
                           optimum=target, dual_slope=lam))
    return checks


def one_controller(rho, budget, r, x, h, d, tilt):
    """Actual conditional error/continuation by integrating emitted leaf intervals."""
    s = min(budget, F(r, r+1))
    midpoints = [-s+(2*j+1)*s/r for j in range(r)]
    v = d*h/2 if tilt == "shift" else F(0)
    low, high = -s-v, s-v
    loss = dist(rho, x, -1, low) if x == 1 else dist(rho, x, high, 1)
    asked = F(0)
    for mu in midpoints:
        step = dist(rho, x, mu-s/r-v, mu+s/r-v)
        asked += step
        boundary = -mu - (d*h*(1-mu*mu)/2 if tilt == "tilt" else
                          (d*h if tilt == "anchor" else F(0)))
        loss += step*(dist(rho, x, -1, boundary) if x == 1 else dist(rho, x, boundary, 1))
    assert asked == s*(1-x*rho*v)
    return loss, asked


def tilt_sweep():
    checks, delta = 0, F(1)
    for rho, budget, r, d, x in product(
            [F(1, 12), F(1, 2), F(3, 4), F(999, 1000)],
            [F(0), F(1, 7), F(1, 2), F(2, 3), F(7, 8), F(1)],
            [1, 2, 3, 4, 7, 10], [F(1, 25), F(1, 4), F(1, 2), F(1)], [-1, 1]):
        s = min(budget, F(r, r+1))
        v = frontier(rho, budget, r)
        assert one_controller(rho, budget, r, x, F(0), d, "none") == (v, s)
        for lob in [F(-1), F(-1, 3), F(0)]:
            p = (d-lob)/(1-lob)
            law = [(p, x), (1-p, x*lob)]
            method = "shift" if s <= F(1, 2) else "tilt"
            loss, use = F(0), F(0)
            for prob, h in law:
                e, c = one_controller(rho, budget, r, x, h, d, method)
                loss += prob*e
                use += prob*c
            assert use <= s and v-loss >= d*d/24
            delta = min(delta, (v-loss)/(d*d))
            checks += 1
    return dict(exact_player_checks=checks, min_tested_gain_over_margin_squared=delta)


def anchor():
    """Three bits: randomized four-symbol code; one circuit for all late questions."""
    rho, budget, r = F(3, 4), F(1, 2), 2
    codes = [(a, b, a*b) for a, b in product([-1, 1], repeat=2)]
    rows = 0
    er, use = set(), set()
    for record in product([-1, 1], repeat=3):
        probs = [F(4+sum(u*v for u, v in zip(record, h)), 16) for h in codes]
        assert sum(probs) == 1 and min(probs) >= F(1, 16)
        for j in range(3):
            x = record[j]
            assert sum(p for p, h in zip(probs, codes) if h[j] == x) == F(5, 8)
            a = [one_controller(rho, budget, r, x, h[j], F(1, 4), "anchor") for h in codes]
            er.add(sum(p*v[0] for p, v in zip(probs, a)))
            use.add(sum(p*v[1] for p, v in zip(probs, a)))
            rows += 1
    assert er == {F(4105, 16384)} and use == {F(1, 2)}
    return dict(records_queries=rows, risk=next(iter(er)), read_probability=next(iter(use)),
                sensor_only=frontier(rho, budget, r), gain=F(151, 16384),
                private_encoder_bits=4, immutable_old_labels=4,
                second_stage_labels=2, adc_bins=8)


def moments(intervals, p):
    u, v = [F(0)]*p, [F(0)]*p
    for l, r, j in intervals:
        assert -1 <= l <= r <= 1
        u[j] += (r-l)/2
        v[j] += (r-l)*(r+l)/4
    assert sum(u) == 1 and sum(v) == 0
    return u, v


def split_gate(u, orders, weights):
    """Compile a convex combination of contiguous assignments to one deterministic gate."""
    p = len(u)
    assert len(orders) == len(weights) <= p and sum(weights) == 1 and sum(u) == 1
    gates, cuts = [], {F(-1), F(1)}
    for order in orders:
        x, gate = F(-1), []
        for j in order:
            y = x+2*u[j]
            gate.append((x, y, j))
            cuts.add(y)
            x = y
        gates.append(gate)
    cuts = sorted(cuts)
    compiled = []
    for l, h in zip(cuts, cuts[1:]):
        c, half = (l+h)/2, (h-l)/2
        inner = F(0)
        for gate, weight in zip(gates, weights):
            j = next(j for x, y, j in gate if x <= c < y)
            outer = inner+weight*half
            compiled.extend([(c-outer, c-inner, j), (c+inner, c+outer, j)])
            inner = outer
        assert inner == half
    compiled.sort()
    assert all(i[1] == j[0] for i, j in zip(compiled, compiled[1:]))
    ideal = [moments(gate, p) for gate in gates]
    v = [sum(w*mm[1][i] for w, mm in zip(weights, ideal)) for i in range(p)]
    assert moments(compiled, p) == (u, v)
    for k in range(p+1):
        for S in combinations(range(p), k):
            m = sum(u[i] for i in S)
            assert abs(sum(v[i] for i in S)) <= m*(1-m)
    return gates, weights, compiled, (u, v)


def active_tree():
    """Controlled three-read hidden-bit tree. No per-hidden-state gate choices."""
    orders = list(permutations(range(3)))
    ws = [F(2, 7), F(1, 7), F(4, 7)]
    rows = [split_gate([F(1, 6), F(1, 3), F(1, 2)],
                       [orders[(i+j)%6] for j in (0, 2, 3)], ws) for i in range(6)]
    rho = (F(1, 5), F(1, 2), F(4, 5))

    def rollout(mode, x, state, depth):
        if depth == 0:
            return {(): F(1)}
        gates, weights, compiled, (u, v) = rows[state]
        gain = rho[state%3]
        if mode == "compiled":
            branches = [(F(1), compiled)]
        elif mode == "coin":
            branches = zip(weights, gates)
        mass = [F(0)]*3
        if mode == "tensor":
            mass = [a+x*gain*b for a, b in zip(u, v)]
        else:
            for w, g in branches:
                for l, r, j in g:
                    mass[j] += w*dist(gain, x, l, r)
        out = {}
        for j in range(3):
            next_x = -x if j == 1 else x
            next_state = (3*(state%2)+j+1)%6
            for path, weight in rollout(mode, next_x, next_state, depth-1).items():
                out[(j,)+path] = mass[j]*weight
        assert sum(out.values()) == 1
        return out
    tested = 0
    for x, state in product([-1, 1], range(6)):
        expected = rollout("coin", x, state, 3)
        assert rollout("compiled", x, state, 3) == expected == rollout("tensor", x, state, 3)
        tested += len(expected)
    return dict(matched_conditional_paths=tested, ports=3, stages=3, gates=6)



def balanced_round(rows):
    """Finite overlap graph, one slot per cumulative unit, dummy final deficits."""
    n, p = len(rows), len(rows[0])
    pref, edges, mass = [[F(0)]*p], [], {}
    for row in rows:
        assert sum(row) == 1 and min(row) >= 0
        prev = pref[-1]
        curr = [a+b for a, b in zip(prev, row)]
        pref.append(curr)
        link = []
        for j, (a, b) in enumerate(zip(prev, curr)):
            for l in range(int(a), ceil(b)):
                overlap = min(b, l+1)-max(a, l)
                if overlap > 0:
                    slot = (j, l)
                    link.append(slot)
                    mass[slot] = mass.get(slot, F(0))+overlap
        edges.append(link)
    dummy = [s for s, v in mass.items() if v < 1]
    assert sum(mass.values()) == n and 0 < min(mass.values()) <= max(mass.values()) <= 1
    edges.extend([dummy]*(len(mass)-n))
    matched = {}

    def find(i, seen):
        for s in edges[i]:
            if s in seen:
                continue
            seen.add(s)
            if s not in matched or find(matched[s], seen):
                matched[s] = i
                return True
        return False
    for i in range(len(edges)):
        assert find(i, set())
    code = [None]*n
    for (j, l), i in matched.items():
        if i < n:
            assert code[i] is None
            code[i] = j
    count = [0]*p
    err = F(0)
    for i, j in enumerate(code):
        count[j] += 1
        err = max(err, max(abs(a-b) for a, b in zip(count, pref[i+1])))
    assert err < 1
    return code, err


def rounded():
    tested, worst, cost_tests = 0, F(0), 0
    for n, p, l in product((1, 2, 4, 8, 16, 32, 64), (2, 3, 4, 7, 13), range(13)):
        rows = []
        for i in range(n):
            a = [(i*i+l*j+2*i*j+1+j**3) % 11 for j in range(p)]
            if sum(a) == 0:
                a[0] = 1
            rows.append([F(s, sum(a)) for s in a])
        code, err = balanced_round(rows)
        for j in range(p):
            d = [F(code[i] == j)-rows[i][j] for i in range(n)]
            f = [F((i+1)*(j+1) % 11, 11) for i in range(n)]
            v = sum(abs(x-y) for x, y in zip(f, f[1:]))
            assert abs(sum(x*y for x, y in zip(d, f))) <= f[-1]+v
            cost_tests += 1
        tested += 1
        worst = max(err, worst)
    return dict(roundings=tested, variation_tests=cost_tests, max_prefix_discrepancy=worst)


def coarse_gap(rows, groups):
    n = len(rows[0])
    step = n//groups
    assert n % groups == 0
    a, b = rows
    l1 = sum(abs(x-y) for x, y in zip(a, b))
    collapsed = sum(abs(sum(a[i:i+step])-sum(b[i:i+step])) for i in range(0, n, step))
    full = sum(map(min, a, b))/2
    grouped = sum(min(sum(a[i:i+step]), sum(b[i:i+step])) for i in range(0, n, step))/2
    assert grouped-full == (l1-collapsed)/4
    return grouped-full


def cuts():
    rho = F(3, 4)
    n_tests, sharp = 0, []
    for D in [2, 4, 8]:
        zs = list(product([-1, 1], repeat=D))
        for M in [1, 2, 4, 8]:
            if M > D:
                continue
            n = D//M
            joint, best = F(0), F(0)
            for z in zs:
                distz = [1+rho*xi for xi in z]
                avgs = [sum(distz[i:i+n])/n for i in range(0, D, n)]
                joint += sum(abs(x-avgs[i//n]) for i, x in enumerate(distz))/(2*D*len(zs))
            best = rho*(1-F(1, n))/2
            assert joint == best
            # A selector guesses Z_j is positive; exact Bayes gain agrees with TV.
            selector = F(0)
            for i in range(0, D, n):
                possible = [sum((1+rho*sum(z[i:i+n])/n) for z in zs if z[j] > 0)/len(zs)
                            for j in range(D)]
                selector += max(possible)/M
            assert (1+rho)/2-selector == best
            sharp.append([D, M, joint])
            wave = [[(1+rho*x*(-1)**i)/D for i in range(D)] for x in [-1, 1]]
            assert coarse_gap(wave, M) == (rho/2 if M < D else F(0))
        # Every event for D=2; rich selected events for D=4,8.
        events = list(product([0, 1], repeat=len(zs))) if D == 2 else [
            [int(sum(z[t::2]) >= t-j) for z in zs] for t in range(D) for j in range(D+1)]
        for v in events:
            c = [F(sum(b*z[i] for b, z in zip(v, zs)), len(zs)) for i in range(D)]
            assert 4*sum(x*x for x in c) <= 1
            assert 4*sum(map(abs, c))**2 <= D
            n_tests += 1
    # Unsymmetric opposite mixtures: TV differs from the balanced signed score.
    # p+ = (1,0), p- = (1/2,1/2), best cue=(1/3,-1), minimizing alpha=1/3.
    alpha = F(1, 3)
    weighted = abs(alpha-(1-alpha)/2)+(1-alpha)/2
    fair = F(1, 2)
    cue = [F(1, 3), F(-1)]
    assert weighted == cue[0] == -sum(cue)/2 < fair
    return dict(bessel_checks=n_tests, joint_gaps=sharp, balanced=weighted, fair=fair)


def main():
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    print(json.dumps(dict(digital_witness=anchor(), adaptive_moment_rollout=active_tree(),
        frontier_checks=enumerate_adc(), weak_cue_sweep=tilt_sweep(),
        stratified_rounding=rounded(), cut_condition=cuts()),
        indent=2, sort_keys=True, default=str))


if __name__ == "__main__":
    main()
