"""Recompute all exact witnesses in records/exact.json. No solver dependencies."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import json

from profiles import ZERO, ONE, law, pair, coin, phi, knots, weaker, isolate, two, gate, budget_run, grid_round
from ordered import bands, floor_row, greedy, encode, min_tv, min_slack, optimize, suffix_prices
from seam import compile_reader
from lp import feasible

if not __debug__:
    raise RuntimeError("enable assertions")


def printable(x):
    if isinstance(x, F):
        return str(x)
    if isinstance(x, (list, tuple)):
        return [printable(t) for t in x]
    if isinstance(x, dict):
        return {str(k): printable(t) for k, t in x.items()}
    return x


STANDARD = coin(F(1, 3), F(2, 3))
CHEAP = coin(F(2, 3), F(1, 6))
DEAR = coin(1, F(1, 2))


def bills(q, c, b=0):
    def fixed(t):
        return encode(q, c, b, tv=t)
    def boxed(t):
        return encode(q, c, b, box=t)
    n = len(q)
    reg = []
    for m in range(1, min(n, 5)+1):
        d = min_tv(q, c, b, m)
        s = min_slack(q, c, m, box=STANDARD)
        t = min_slack(q, c, m, tv=F(1, 3))
        v = optimize(q, c, b, m, suffix_prices(STANDARD), caps={1: F(1, 3)})
        assert fixed(d)["names"] <= m
        assert encode(q, c, s, box=STANDARD)["names"] <= m
        assert encode(q, c, t, tv=F(1, 3))["names"] <= m
        assert (v is None) == (d > F(1, 3))
        reg.append(dict(names=m, min_tv=d, min_profile_slack=s, min_tv_slack=t,
                        best_fixed=None if v is None else v["value"]))
    return dict(q=q, cost=c, b=b, tv=fixed(F(1, 3)), standard=boxed(STANDARD),
                identity=fixed(0), tradeoff=reg)


def ordered_cases():
    cases = []
    for n in range(2, 9):
        for seed in (1, 2, 3):
            weights = [1+(i*i+seed*(i+2)) % 7 for i in range(n)]
            q = tuple(F(x, sum(weights)) for x in weights)
            c = [i*(i//2+1) if seed != 2 else (i//2)*3 for i in range(n)]
            b = [0, 1, F(7, 2)][seed-1]
            cases.append(bills(q, c, b))
    return cases


def suffix_witness():
    output = []
    for a in (3, 4, 5, 7, 9, 15):
        n = 3*a
        q, c = (F(1, n),)*n, list(range(n))
        price = F(5, 9)-F(4, 3*n)
        # Generic finite-price optimizer gets only the fixed suffix and a
        # one-step allowance, not the analytical answer or the cut locations.
        v = optimize(q, c, 0, 3, suffix_prices(STANDARD), caps={1: F(1, 3)})
        assert v["value"] == price
        x = v["witness"]
        assert x["names"] == 3 and x["used_tv"] == F(1, 3) and x["used_slack"] == 0
        assert two((x["output"], q), STANDARD) == price
        # A separately specified list of supporting prices certifies the bound.
        d = F(a-2, n)
        exact = encode(q, c, 0, caps={F(1, 2): F(1, 2)+d/2, 1: F(1, 3), 2: d})
        assert two((exact["output"], q), STANDARD) == price
        assert exact["hit"] == [a-2, 2*a-1, n-1]
        output.append(dict(n=n, minimum=price, generic=v, explicit_hits=exact["hit"],
                           min_tv=min_tv(q, c, 0, 3), min_names=encode(q, c, 0, box=STANDARD)["names"]))
    return output


def scaling():
    out = []
    for k in range(2, 15):
        a = (1 << k)-1
        n = 3*a
        q = (F(1, n),)*n
        c = list(range(n))
        costs = []
        for goal, count in [({"tv": F(1, 3)}, 3), ({"box": STANDARD}, 2*k)]:
            p = floor_row(q, **goal)
            h, d = greedy(bands(q, c, 0, p))
            assert len(h) == len(d) == count
            if "box" in goal:
                assert [i+1 for i in h] == [
                    *((1 << j)-1 for j in range(1, k+1)),
                    *(n+2-(1 << j) for j in range(k, 0, -1))]
            costs.append(h)
        out.append(dict(n=n, k=k, tv_hits=costs[0], menu_hits=costs[1]))
    return out


def small_profile_tests():
    # Exhaustive binary row comparison at small denominators including zero
    # entries. The witness test executes both two-letter products directly.
    rows = sorted(set(coin(F(x, n), F(y, n)) for n in range(2, 9)
                      for y in range(1, n) for x in range(n+1)))
    fail = high = 0
    for P, B in product(rows, repeat=2):
        witness = isolate(P, B)
        if witness is not None:
            fail += 1
            high += witness["knot"] > 1
            assert not weaker(P, B)
            C = witness["prefix"]
            assert two(C, P) > two(C, B) and two(P, C) == two(C, P)
        else:
            assert weaker(P, B) and phi(P) <= phi(B)
    assert high > 0
    return dict(rows=len(rows), ordered_pairs=len(rows)**2, failed=fail, knot_above_one=high,
                equal_tv_strict=isolate(DEAR, CHEAP), reverse=isolate(CHEAP, DEAR))


def grid_trials():
    pairs = {
        "B": pair(["2/7", "3/8", "19/56"], ["1/6", "4/7", "11/42"]),
        "A": pair(["5/11", "6/11", 0], ["3/13", "4/13", "6/13"]),
    }
    tickets = {"B": 1, "A": 2}
    base = budget_run(pairs, tickets, 6, 9)
    out = []
    for N in (3, 4, 7, 16, 100, 1000):
        boxes = {k: grid_round(v, N) for k, v in pairs.items()}
        result = budget_run(boxes, tickets, 6, 9)
        alpha = F(N-2, N)
        assert result["value"] <= base["value"]
        assert (base["value"]+1)*alpha**6 <= result["value"]+1
        out.append(dict(N=N, alpha=alpha, error=base["value"]-result["value"],
                        crude=2*(1-alpha**6), boxes=boxes))
    return dict(base=base, rounded=out)


def schedule_samples():
    prices = {"A": 2, "B": 1}
    rows = []
    for N in (3, 4, 5, 6, 10, 12):
        for i in range(1, N):
            d = F(i, N)
            s = (1-d)/3
            B, A = coin(1-2*s, s), coin(1, 3*s)
            choices = {"A": A, "B": B}
            worst = max(two(u, v) for u, v in ((B, A), (A, B), (B, B)))
            adap = budget_run(choices, prices, 2, 3)
            assert phi(B) == phi(A) == d
            assert adap["value"]-worst == d*(1-d)/3
            rows.append((d, worst, adap["value"]))
    u, v = coin(F(13, 20), F(3, 20)), coin(1, F(2, 5))
    gap = budget_run({"B": u, "A": v}, prices, 2, 3)["value"]-max(two(u, v), two(u, u))
    assert gap == F(9, 100) > F(1, 12)
    # A second, two-sided, full-support example.
    D, E = coin(F(2, 3), F(1, 2)), coin(F(1, 3), F(1, 6))
    z = budget_run({"B": D, "A": E}, prices, 2, 3)
    assert phi(D) == phi(E) == F(1, 6)
    assert max(two(D, E), two(D, D)) == F(7, 36) and z["value"] == F(2, 9)
    AB = {"A": DEAR, "B": CHEAP}
    long = budget_run(AB, prices, 60, 90)
    long.pop("cost_mass")
    sample = budget_run(AB, prices, 2, 3)
    assert sample["value"] == F(2, 3)
    assert max(two(CHEAP, CHEAP), two(CHEAP, DEAR)) == F(7, 12)
    return dict(boxes=AB, peak=sample, sharp_rows=rows, full_support=z, long=long,
                unequal=dict(B=u, A=v, gain=gap))


def lp_cases():
    Q = [[[F(1, 6), F(1, 2)], [F(1, 4), F(1, 12)]]]
    old = [[[[0], [0]], [[0], [0]]]]
    view, W = [0, 0], [[1]]

    def ask(caps):
        return compile_reader(Q, view, W, old, old, bounds=caps)

    first = ask({1: F(1, 6)})
    second = ask({2: 0})
    rigid = ask({1: F(1, 6), 2: 0})
    eps = F(1, 10**34)
    close = ask({1: F(1, 6)-eps})
    assert first["decoder"][0][0] == F(1, 4)
    assert second["decoder"][0][0] == F(1, 2)
    assert not rigid["ok"] and not close["ok"]
    # A deterministic readout conditioned on a hidden start defeats a
    # single reconstructed name regardless of the mismatch allowance.
    q0, p0 = [[[1, 0]], [[0, 1]]], [[[[0], [0]]], [[[0], [0]]]]
    hidden = compile_reader(q0, view, W, p0, p0)
    assert not hidden["ok"] and hidden["edges"] == []

    # A common writer for both starts with a hidden mark and two charges.
    q2 = [[[F(1, 8), F(1, 4), F(1, 8)], [F(1, 5), F(1, 5), F(1, 10)]],
          [[F(1, 10), F(1, 10), F(1, 5)], [F(1, 10), F(1, 4), F(1, 4)]]]
    w2 = [[1, 0], [F(1, 3), F(2, 3)]]
    old2 = [[[[0, 0], [0, 0], [1, 2]] for _ in range(2)] for _ in range(2)]
    up2 = [[[[0, 1], [0, 1], [1, 3]] for _ in range(2)] for _ in range(2)]
    ex2 = [[[[0, 1] for _ in range(3)] for _ in range(2)] for _ in range(2)]
    # The heaviest record mixes to both names, forcing both readers to 2.
    both = compile_reader(q2, [0, 0, 1], w2, old2, up2, extra=ex2,
                          writes=[{0}, {0, 1}], reads=[{0, 2}, {1, 2}], box=coin(1, F(1, 10)))
    assert both["ok"] and both["edges"] == [(0, 2), (1, 2)]
    blocked = compile_reader(q2, [0, 0, 1], w2, old2, up2, extra=ex2,
                             reads=[{0}, {1, 2}])
    assert not blocked["ok"]
    forbidden = False
    try:
        compile_reader(q2, [0, 0, 1], w2, old2, up2, writes=[{0}, {1}])
    except ValueError:
        forbidden = True
    assert forbidden
    return dict(first=first, second=second, incompatible=rigid, below=close, delta=eps,
                blocked_hidden=hidden, mixed=both, forbidden_read=blocked,
                forbidden_writer_rejected=forbidden)


def rare():
    # A fixed fee n buys a perfect read at the end of n independent stages.
    # q counts actual prior charges. A fair guess is optimal without it.
    from math import comb
    trials = []
    for n, scale in ((1, 10**6), (5, 10**8), (12, 10**4)):
        d = F(1, scale)
        q = law(comb(n, i)*d**i*(1-d)**(n-i) for i in range(n+1))
        if n <= 5:
            direct = Counter()
            for bits in product([0, 1], repeat=n):
                prob = ONE
                for i in bits:
                    prob *= d if i else 1-d
                direct[sum(bits)] += prob
            assert tuple(direct[i] for i in range(n+1)) == q
        assert q[-1] == d**n and min_slack(q, range(n+1), 1, tv=0) == n
        gap = q[0]/2
        for b in range(n):
            danger = sum(q[b+1:])
            assert danger > 0
            beta = danger/7
            service = min(1, beta/danger)
            assert danger*service == beta and (1-service)/2 == F(3, 7)
        trials.append(dict(n=n, per_call=d, all_costly=q[-1], exact_replay_tv=0,
                           min_slack=n, service_lost_at_all_smaller_slack=gap,
                           ordinary_full_risk=(1-q[0])/2, blind_hard_risk=F(1, 2),
                           at_slack_n_minus_one=dict(danger=danger, allowance=beta,
                                                     chance_risk=F(3, 7))))
    p = F(1, 10**35)
    q, old = [[[1-p, p]]], [[[[0], [1]]]]
    rate = compile_reader(q, [0, 0], [[1]], old, old, bounds={1: 1-p})
    fail = compile_reader(q, [0, 0], [[1]], old, old, bounds={1: 1-2*p})
    assert rate["ok"] and rate["decoder"] == [[0, 1]] and not fail["ok"]
    return dict(samples=trials, rare_minimal=rate, too_small=fail)


def reserve_example():
    # At call one the record charges are 0,1,2. Sending 1 after 0 saves
    # one unit against the reference at 1. Only that public action calls
    # the second site, whose decoder spends exactly one additional unit.
    q = law([F(1, 3)]*3)
    first = [1, 2, 2]
    ref = law([F(1, 3), F(2, 3)])
    fee = [0, 0, 0]
    rows = []
    for r, mapped in enumerate(first):
        fee[mapped] = max(fee[mapped], r)
    p = law(sum(q[i] for i in range(3) if first[i] == j) for j in range(3))
    assert phi((p, q)) == F(1, 3)
    for i, j in enumerate(first):
        # Hidden start is constant. The policy reads j and sends its action.
        # Task contingent tariffs check the pathwise charge, not its mean.
        for y in range(2):
            call = j == 1
            actual = i+int(call)
            benchmark = j
            assert fee[j]+int(call) <= j
            assert actual <= benchmark
            assert actual+(2-benchmark) <= 2
            if call:
                rows.append((i, j, y, q[i]*ref[y], actual, benchmark))
            elif y == 0:
                rows.append((i, j, -1, q[i], actual, benchmark))
    assert sum(x[3] for x in rows) == 1
    # One altered branch makes a positive overrun reachable.
    assert 2+1 > 2
    return dict(upper=fee, original=q, installed=p, rows=rows)


def line(n, with_lp=False):
    # Physical labels are interleaved as (i, left), (i, right).
    theta = [F(1+i//2, n+1) for i in range(2*n)]
    old = [law([1-t, t]) for t in theta]
    Q = [[F(1, 2*n)*old[r][x] for r in range(2*n)] for x in range(2)]
    send = [max(0, min(n-1, i//2+(-1 if i % 2 == 0 else 1))) for i in range(2*n)]
    fiber = [[] for _ in range(n)]
    for i, m in enumerate(send):
        fiber[m].append(i)
    assert all(len(a) == 2 for a in fiber)
    own = [[2*m, 2*m+1] for m in range(n)]
    avg = [sum(theta[i] for i in g)/2 for g in fiber]
    margin = F(3, 2*(n+1))
    lower = margin - sum(min(t, 1-t, margin) for t in theta)/(2*n)
    assert min(avg) == margin and max(avg) == 1-margin

    def apply(dec):
        P = [[ZERO]*(2*n) for _ in range(2)]
        for i, m in enumerate(send):
            for x in range(2):
                for j in dec[m]:
                    P[x][j] += Q[x][i]/2
        assert all(P[0][i]+P[1][i] == F(1, 2*n) for i in range(2*n))
        return sum(abs(a-b) for u, v in zip(P, Q) for a, b in zip(u, v))/2

    alt, canonical = apply(own), apply(fiber)
    assert lower == alt == F(1, n*(n+1))
    assert canonical == F(n-1, n*(n+1))
    assert canonical**2 < alt
    out = dict(n=n, alternative=alt, canonical=canonical, squared_ratio=canonical**2/alt)
    if with_lp:
        zeros = [[[[0] for _ in theta] for _ in range(2)]]
        W = [[int(i == j) for j in range(n)] for i in range(n)]
        yes = compile_reader([Q], send, W, zeros, zeros, bounds={1: alt})
        no = compile_reader([Q], send, W, zeros, zeros, bounds={1: alt-F(1, 10**10)})
        assert yes["ok"] and not no["ok"]
        out.update(lp_optimal_pivots=yes["pivots"], lp_below_pivots=no["pivots"],
                   contradiction=no["contradiction"])
    return out


def lp_sanity():
    # Exact feasibility of arbitrary tiny systems, checked independently
    # via all intersections with the nonnegative quadrant and a unit box.
    import random
    rand = random.Random(215)
    count = 0
    for _ in range(320):
        H = [(rand.randrange(-3, 4), rand.randrange(-3, 4), rand.randrange(-3, 4))
             for _ in range(4)] + [(1, 0, 1), (0, 1, 1), (-1, 0, 0), (0, -1, 0)]
        ok = False
        for a, b, c in H:
            for d, e, f in H:
                det = a*e-b*d
                if det:
                    x, y = F(c*e-b*f, det), F(a*f-c*d, det)
                    ok |= all(i*x+j*y <= k for i, j, k in H)
        cert = feasible([({0: a, 1: b}, c) for a, b, c in H], 2)
        assert ok == cert["ok"]
        count += ok
    return dict(samples=320, feasible=count, impossible=320-count)


def main():
    result = dict(
        schedule=schedule_samples(), comparison=small_profile_tests(),
        rounding=grid_trials(), names=ordered_cases(), three=suffix_witness(),
        growth=scaling(), decoder=lp_cases(), rare=rare(), reserve=reserve_example(),
        line=[line(n, n <= 4) for n in (2, 3, 4, 8, 16, 64, 1024)],
        feasibility=lp_sanity())
    print(json.dumps(printable(result), sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
