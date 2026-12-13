"""Independent physical audit. No package imports and no controller search.

Every subset of possible maximum input ranks is tried on small instances.
For each such set we send the earliest affordable report. This solves
the physical one-sided task by monotonicity, without constructing or using
the lower hull. Closed formulas are not used as the small-instance oracle.
"""
from fractions import Fraction as F
from functools import cache
from itertools import accumulate, product
from math import lcm
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("enable assertions")


def parse(v):
    if isinstance(v, list):
        return [parse(w) for w in v]
    if isinstance(v, dict):
        return {k: parse(w) for k, w in v.items()}
    if isinstance(v, str) and v[:1] in "-0123456789":
        return F(v)
    return v


def valid(x):
    assert len(x) and min(x) >= 0 and sum(x) == 1


def supported(C):
    p, q = C
    valid(p)
    valid(q)
    assert len(p) == len(q) and all(not a or b for a, b in zip(p, q))


def tv(A, B):
    return sum((abs(x*u-y*v) for x, y in zip(*A) for u, v in zip(*B)), F())/2


def post(C):
    # Rearrange mark labels only in the audit of binary upper tasks.
    supported(C)
    (a, u), (b, v) = C
    return ((a, u), (b, v)) if a >= b else ((u, a), (v, b))


def states(C):
    # Unnormalized joint probabilities on each flag BEFORE the final decision.
    new, full = post(C)
    paid = [min(a, b) for a, b in zip(new, full)]
    no, yes = [[p-b for p, b in zip(x, paid)] for x in (new, full)]
    assert 0 < sum(paid) and sum(paid)+sum(no) == sum(paid)+sum(yes) == 1
    # Enumerate each legal action on the two flags. Blind buying must fail.
    legal = [(i, j) for i, j in product((0, 1), repeat=2)
             if sum(paid)*(1+i > 1) == 0 and sum(no)*(j > 1) == 0]
    assert legal == [(0, 0), (0, 1)] and [i for i, j in legal if i == j] == [0]
    price = {}
    for bits in product((0, 1), repeat=2):
        if new != full and bits[0] < bits[1]:
            continue
        candidates = [sum(bits[z]*(paid[z]+[no, yes][j][z]) for z in range(2))
                      for i, j in legal]
        assert min(candidates) == candidates[1]
        price[bits] = candidates[0], min(candidates)
    return price


def check_losses(q, p, C, report):
    # Full task enumeration for archived codes. The full agent may report
    # any rank at least i, then choose optimally conditional on the flag.
    prices, n = states(C), len(q)
    found, best = False, F(-1)
    for h, k in product(range(n+1), repeat=2):
        if h > k and C[0] != C[1]:
            continue
        new, full = zip(*(prices[i >= h, i >= k] for i in range(n)))
        risk = sum(w*x for w, x in zip(p, new))
        base = sum(w*min(full[i:]) for i, w in enumerate(q))
        best = max(best, risk-base)
        if [h, k] == report["test"]:
            found = True
            assert risk == report["erased"] and base == report["informed"]
    assert found and best == report["regret"]


def table(q, c, s, code, challenges, rows, count=None, canonical=True):
    assert len(c) == len(q) and all(x < y for x, y in zip(c, c[1:]))
    n, m = len(q), code["names"]
    F0, G = code["writer"], code["decoder"]
    assert len(F0) == n and len(G) == m and set(F0) == set(range(m))
    assert code["hit"] == [max(i for i, t in enumerate(F0) if t == j) for j in range(m)]
    for g in G:
        valid(g)
        assert len(g) == n
    p, paths = [F()]*n, 0
    H = max(c)
    for i, j in product(range(n), repeat=2):
        r = q[i]*G[F0[i]][j]
        p[j] += r
        if r:
            paths += 1
            assert c[i]+H-c[j] <= H+s
    valid(p)
    assert p == code["output"] and (count is None or count == paths)
    assert len(rows) == len(challenges)
    for C, item in zip(challenges, rows):
        check_losses(q, p, C, item)
        if canonical:
            assert tv((p, q), C) == item["regret"]


def subsets(n):
    for mask in range(1 << (n-1)):
        yield [i for i in range(n-1) if mask >> i & 1]+[n-1]


def integer(a):
    unit = lcm(*(v.denominator for v in a))
    return [int(v*unit) for v in a], unit


def pure_output(weights, c, slack, kept):
    p = [0]*len(c)
    for i, w in enumerate(weights):
        h = min(k for k in kept if k >= i)
        j = min(t for t in range(len(c)) if c[i] <= c[h] <= c[t]+slack)
        p[j] += w
    return [0, *accumulate(p)]


def raw_score(T, Q, a, b, unit):
    # Q,T: integer cumulative masses starting at zero, same total.
    # a,b: integer masses for the skip-favoured letter with denominator unit.
    # This is an ordered cutoff maximization. The full flag policy and
    # earliest report proof were checked directly above.
    s, left, best = Q[-1], 0, 0
    assert T[-1] == s and a >= b
    for t, q in zip(T, Q):
        left = max(left, a*(s-t)-b*(s-q))
        best = max(best, left+(unit-a)*(s-t)-(unit-b)*(s-q))
    # Equal rows allow independent choices; the same cutoff maximizes both.
    return F(best, s*unit)


def score(T, Q, C):
    (x, _), (y, _) = post(C)
    (a, b), u = integer([x, y])
    return raw_score(T, Q, a, b, u)


def dual_test(B, d, T, Q):
    # Use the interval of admissible right allowances. For the ordered
    # threshold class the worst upper-tail gap is read off CDF endpoints.
    lo, hi = F(), d
    for x, y in zip(*B):
        if not y:
            continue
        z = x/y
        ref = (1-z+sum(abs(u-z*v) for u, v in zip(*B)))/2
        challenge = max((Q[-1]-u-z*(Q[-1]-v))/Q[-1] for u, v in zip(T, Q))
        excess = challenge-ref-d
        if z < 1:
            hi = min(hi, excess/(z-1))
        elif z > 1:
            lo = max(lo, excess/(z-1))
        elif excess > 0:
            return False
    return lo <= hi


def menus(rows):
    tested = 0
    for item in rows:
        q, B, d, H = item["q"], item["B"], item["d"], item["challenges"]
        valid(q)
        supported(B)
        Z = {F()} | {a/b for a, b in zip(*B) if b}
        assert 0 < len(H) <= item["bound"] == len(Z)*(len(Z)+1)
        weights, total = integer(q)
        Q = [0, *accumulate(weights)]
        limits = [tv(B, C)+d for C in H]
        tau = tv(B, ((1,), (1,)))+d
        assert tau == item["tau"]
        if tau:
            assert item["rates"] == [tau/v for v in limits]
            assert all(0 < v <= 1 for v in item["rates"])
        else:
            assert item["rates"] is None
        for record in item["cases"]:
            c, s, code = record["c"], record["slack"], record["code"]
            table(q, c, s, code, H, record["losses"], record["paths"])
            best = len(q)+1
            for kept in subsets(len(q)):
                tested += 1
                T = pure_output(weights, c, s, kept)
                values = [score(T, Q, C) for C in H]
                ok = all(g <= u for g, u in zip(values, limits))
                assert ok == dual_test(B, d, T, Q)
                if tau:
                    assert ok == (max(g*w for g, w in zip(values, item["rates"])) <= tau)
                if ok:
                    best = min(best, len(kept))
                if kept == code["hit"]:
                    assert ok and values == [r["regret"] for r in record["losses"]]
            assert best == code["names"] and sum(weights) == total
    return tested


def graph(Q, first, last):
    # Shortest path across consecutive retained ranks. Only used for
    # the two prescribed distributions at their specially integral target.
    # Every edge checks *all* intervening prefixes.
    n = len(Q)-1
    labels = [0]+[n+1]*n
    for i in range(n):
        for j in range(i+1, n+1):
            if all(Q[k]-2*Q[i] <= first and 2*Q[k]-Q[i]-Q[-1] <= last
                   for k in range(i, j)):
                labels[j] = min(labels[j], labels[i]+1)
    return labels[n]


def offers(rows):
    tested = 0
    H = [[(F(2, 3), F(1, 3)), (F(1, 3), F(2, 3))],
         [(F(1), F(0)), (F(1, 2), F(1, 2))]]
    for t in rows:
        n, k, d = t["n"], t["k"], t["d"]
        weights = [1 << i if t["kind"] == "geo" else 1 for i in range(n)]
        c, Q = list(range(1, n+1)), [0, *accumulate(weights)]
        q = [F(v, Q[-1]) for v in weights]
        assert d == F(1, 3*Q[-1]) and t["tau"] == F(1, 3)+d
        assert t["rate"] == t["tau"]/(F(1, 2)+d)
        # The two excesses measured in common integer units sum to at
        # most one. Adding the second challenge forces the first to zero.
        narrow = graph(Q, 0, 1)
        simple = min(narrow, graph(Q, 1, 0))
        assert (simple, narrow) == ((k, 2*k) if t["kind"] == "geo" else (2*k, 2*k+1))
        if n <= 12:
            a = b = n+1
            for kept in subsets(n):
                tested += 1
                T = pure_output(weights, c, 0, kept)
                if score(T, Q, H[0]) <= t["tau"]:
                    a = min(a, len(kept))
                    if score(T, Q, H[1])*t["rate"] <= t["tau"]:
                        b = min(b, len(kept))
            assert (a, b) == (simple, narrow)
        for key, optimum in (("first", simple), ("both", narrow)):
            v = t[key]
            table(q, c, 0, v["code"], H, v["losses"], v["paths"])
            assert v["code"]["names"] == optimum
            p, z = [y["regret"] for y in v["losses"]]
            assert p <= t["tau"] and (z*t["rate"] <= t["tau"]) == (key == "both")
    return tested


@cache
def geometric(n):
    weights = [1 << i for i in range(n)]
    Q = [0, *accumulate(weights)]
    c = range(n)
    return Q, [(kept, pure_output(weights, c, 0, kept)) for kept in subsets(n)]


def kernel(x):
    # Build the experiment by the TWO flag branches of the physical world.
    assert 0 <= x < F(1, 3)
    # Paid mass 2/3; conditional high probability 1/2 + 3x/2.
    paid = F(2, 3)*(F(1, 2)+3*x/2)
    a, b = paid+F(1, 3), paid
    return ((a, 1-a), (b, 1-b))


def shift_price(T, Q, x):
    unit = 3*x.denominator
    b = x.denominator+3*x.numerator
    return raw_score(T, Q, b+x.denominator, b, unit)


def shifts(rows):
    count, sets, matches = 0, 0, 0
    for t in rows:
        n, x, costs = t["n"], t["x"], t["frontier"]
        Q, samples = geometric(n)
        assert 2 <= n <= 12 and len(costs) == n
        exact = [F(2)]*n
        for kept, T in samples:
            sets += 1
            j = len(kept)-1
            exact[j] = min(exact[j], shift_price(T, Q, x))
        for j in range(1, n):
            exact[j] = min(exact[j], exact[j-1])
        assert costs == exact
        assert t["at_target"] == next(j+1 for j, v in enumerate(costs)
                                      if v <= F(1, 3)+F(1, 3*Q[-1]))
        assert len(t["splits"]) == n
        for m, (s, price) in enumerate(t["splits"], 1):
            count += 1
            assert price == exact.index(exact[m-1])+1
            r = n-m
            chosen = list(range(r-s, r+s, 2))+list(range(r+s, n))
            T = next(T for kept, T in samples if kept == chosen)
            assert len(chosen) == m
            assert max(shift_price(T, Q, a) for a in (F(), x/2, x)) == exact[m-1]
        q = [F(1 << i, Q[-1]) for i in range(n)]
        for v in t["winners"]:
            r = v["r"]
            chosen = [i for i in range(n) if i not in range(0, 2*r, 2)]
            T = next(T for kept, T in samples if kept == chosen)
            assert r*2 <= n and x*4**(r-1) <= F(2, 3)
            assert v["regret"] == costs[n-r-1] == F(1, 3)+(F(1, 3)+x*4**(r-1))/Q[-1]
            matches += 1
            tasks = (F(), x/2, x)
            assert [j["regret"] for j in v["losses"]] == [shift_price(T, Q, z) for z in tasks]
            if "code" in v:
                table(q, list(range(1, n+1)), 0, v["code"], [kernel(z) for z in tasks],
                      v["losses"], v["paths"])
    return count, sets, matches


def shared_case(n, tasks, v, profits):
    Q, samples = geometric(n)
    small = [n+1]*len(tasks)
    together = n+1
    for kept, T in samples:
        excess = [shift_price(T, Q, x) for x, _ in tasks]
        if kept == v["hit"]:
            assert excess == profits and len(kept) == v["names"]
        passed = [value/(1+3*d) <= F(1, 3) for value, (x, d) in zip(excess, tasks)]
        if all(passed):
            together = min(together, len(kept))
        for j, ok in enumerate(passed):
            if ok:
                small[j] = min(small[j], len(kept))
    assert small == v["individual"] and together == v["names"]
    assert max(small) <= together and 2*together < 3*max(small)
    return len(samples)


def shared(data):
    tested = 0
    for r in data["families"]:
        tested += shared_case(r["n"], r["tasks"], r["plan"], r["scores"])
    for item in data["sharp"]:
        k, v = item["k"], item["plan"]
        n, Q = 2*k, (1 << (2*k))-1
        tasks = [(F(), F(1, 3*Q)), (F(1, 4), F(1 << k, 3*Q))]
        assert v["individual"] == [k, k] and v["names"] == (3*k-1)//2
        if n <= 12:
            tested += shared_case(n, tasks, v, item["scores"])
        # For larger n avoid exponential enumeration. Compute the number
        # of names independently, via maximal legal intervals scanned
        # from left to right with exact integer inequalities.
        for group, width in (([0], k), ([1], k), ([0, 1], v["names"])):
            h, steps = 0, 0
            while h < n:
                i = h+1
                while i < n:
                    # A maximal report block may cross i iff each
                    # challenge passes the high-letter test at that cut.
                    if (0 in group and (1 << i)-2*(1 << h) > 0) or (
                            1 in group and 7*((1 << i)-1)-11*((1 << h)-1) > 4*(1 << k)):
                        break
                    i += 1
                steps += 1
                h = i
            assert steps == width
    return tested


if __name__ == "__main__":
    data = parse(json.loads((Path(__file__).parent/"records"/"market.json").read_text()))
    t = data["reopt"]
    q = t["q"]
    table(q, list(range(4)), 0, t["fixed"], [t["C"]], [t["costs"]], canonical=False)
    table(q, list(range(4)), 0, t["revised"], [t["C"]], t["losses"], t["paths"])
    assert tv((t["fixed"]["output"], q), t["C"]) == t["bound"] == F(1, 2)
    assert t["costs"]["regret"] == t["losses"][0]["regret"] == F(7, 20)
    packets = menus(data["menus"])
    pair_tests = offers(data["offers"])
    count, sets, matches = shifts(data["shifts"])
    joint = shared(data["shared"])
    print(f"Independent physical audit passed: {packets} finite-menu sets, "
          f"{pair_tests} two-offer sets, {count} shift widths ({sets} sets, "
          f"{matches} small-shift equalities), {joint} joint sets, "
          f"{len(data['shared']['sharp'])} sharp common widths.")
