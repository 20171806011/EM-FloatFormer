"""A finite menu of physical tests for ordered all-context compression.

Pairs are probabilities for skip (left) and buying whenever possible
(right). Cutoffs and pulse strengths are part of the hidden task, not
a message available to either encoder. All numbers are exact.
"""
from itertools import product

from profiles import ZERO, ONE, exact, law, pair, knots, phi, two, coin
from ordered import cumulative
from margin import ticks


def challenges(q, B, d):
    """Return distinct binary challenges. No bills, slack or width needed."""
    q, B, d = law(q), pair(*B), exact(d)
    if min(q) <= 0 or d < 0:
        raise ValueError("positive source masses and nonnegative allowance required")
    Z, Q = knots(B), cumulative(q)
    H = {coin(1, 1)}
    for x in Z:
        if 0 < x <= 1:
            H.add(coin(1, x))
        elif x > 1:
            need = phi(B, x)+d*x
            nxt = min((u for u in ticks(Q, x) if u > need), default=None)
            if nxt is not None:
                eta = (nxt-need)/(2*(1+d))
                a = 1/(x+eta)
                H.add(coin(a, a*x))
    for x, y in product(Z, repeat=2):
        if 0 < x < 1 < y:
            a = (y-1)/(y-x)
            H.add(coin(a, a*x))
    assert len(H) <= len(Z)*(1+len(Z))
    return sorted(H)


def severity(B, C, d):
    """Scale scores to compare to one absolute regret allowance."""
    d, B, C = exact(d), pair(*B), pair(*C)
    if d < 0 or phi(B)+d <= 0:
        raise ValueError("use unscaled separate limits at the zero endpoint")
    rate = (phi(B)+d)/(two(B, C)+d)
    assert 0 < rate <= 1
    return rate


def events(p, q, C):
    """Actual erased and optimal informed loss, for every binary upper test.

    The two letter names are rearranged internally so high is the skip-
    favoured letter. When rows coincide, no order is imposed on cutoffs.
    A cutoff counts the number of initial ranks receiving zero loss.
    """
    p, q = pair(p, q)
    U, V = pair(*C)
    if len(U) != 2 or not all(q):
        raise ValueError("binary experiment and full source required")
    if U[0] < V[0]:
        U, V = U[::-1], V[::-1]
    n = len(q)
    paid = tuple(min(u, v) for u, v in zip(U, V))
    free = tuple(tuple(r-w for r, w in zip(row, paid)) for row in (U, V))
    assert 0 < sum(paid) <= 1
    assert sum(free[0]) == sum(free[1]) == 1-sum(paid)
    # Blind buying has the positive forbidden branch (paid and buy)
    # whenever it has positive probability on a reachable report.
    assert all(y == 0 or y*sum(paid) > 0 for y in p)
    # The only undominated informed rule buys on free atoms.
    def costs(weights, buy):
        out = []
        for h in range(2):
            w = paid[h]+free[buy][h]
            tails = [ZERO]
            for t in reversed(weights):
                tails.append(tails[-1]+w*t)
            out.append(tails[::-1])
        return out
    new, old = costs(p, 0), costs(q, 1)
    for i, j in product(range(n+1), repeat=2):
        if U != V and i > j:
            continue
        yield (i, j), new[0][i]+new[1][j], old[0][i]+old[1][j]


def evaluate(p, q, C):
    value, test, R, V = max((r-v, h, r, v) for h, r, v in events(p, q, C))
    assert value <= two((p, q), C)
    return dict(regret=value, test=test, erased=R, informed=V)


def verify_code(q, c, slack, code):
    """Independently read the installed positive paths. No rounding."""
    q, c, s = law(q), tuple(map(exact, c)), exact(slack)
    assert len(q) == len(c) and min(q) > 0 and min(c) >= 0 and s >= 0
    assert all(x < y for x, y in zip(c, c[1:]))
    n = len(q)
    G, F = [law(row) for row in code["decoder"]], tuple(code["writer"])
    assert len(F) == n and len(G) == code["names"] and all(len(r) == n for r in G)
    assert all(0 <= m < len(G) for m in F)
    total, paths, H = [ZERO]*n, 0, c[-1]
    for i, m in enumerate(F):
        for j, v in enumerate(G[m]):
            if v:
                assert c[i]+(H-c[j]) <= H+s
                paths += 1
                total[j] += q[i]*v
    assert law(total) == tuple(code["output"])
    return paths


def shifted(x):
    x = exact(x)
    if not 0 <= x < ONE/3:
        raise ValueError("use 0 <= x < 1/3")
    return coin(2*ONE/3+x, ONE/3+x)


def _input(n, x):
    x = exact(x)
    if type(n) is not int or n < 1 or not 0 <= x < ONE/3:
        raise ValueError("positive length and shift in [0,1/3) required")
    return x


def _thresholds(n, r, s):
    if not r:
        return list(range(n))
    assert 0 <= s < min(r, n-r)
    return list(range(r-s, r+s, 2))+list(range(r+s, n))


def best_price(n, m, x, *, construct=True):
    """Exact worst physical regret at width m, also for any hidden
    subfamily of [0,x] containing x. The table uses deterministic reports.
    """
    x = _input(n, x)
    if type(m) is not int or m <= 0:
        raise ValueError("positive width required")
    r = max(0, n-m)
    if r == 0:
        price, s = ZERO, 0
    else:
        def costs(j):
            return ((ONE/3+x)*(2**(r-j)-1), ONE/3+x*2**(r+j-1))
        # First decreasing quantity <= increasing quantity; inspect its neighbours.
        lo, hi = -1, min(m, r)
        while hi-lo > 1:
            h = (lo+hi)//2
            a, b = costs(h)
            if a <= b:
                hi = h
            else:
                lo = h
        price, s = min((max(costs(j)), j) for j in (lo, hi) if 0 <= j < min(m, r))
        price /= 2**n-1
    out = dict(regret=ONE/3+price, isolated=s)
    if construct:
        out.update(hit=_thresholds(n, r, s))
    return out


def affordable(n, x, d):
    """Largest block and last singleton affordable under extra budget d."""
    x, d = _input(n, x), exact(d)
    if d < 0:
        raise ValueError("nonnegative allowance required")
    cost = d*(2**n-1)

    def last(f):
        yes, no = 0, n
        while yes+1 < no:
            i = (yes+no)//2
            if f(i) <= cost:
                yes = i
            else:
                no = i
        return yes
    a = last(lambda i: (ONE/3+x)*(2**i-1))
    b = last(lambda i: ONE/3+x*2**(i-1))
    assert a <= b < n and (a == 0) == (b == 0)
    return a, b


def joint_width(n, tasks, *, construct=True):
    """Optimize one common code for (shift, extra allowance) pairs."""
    cuts = [affordable(n, x, d) for x, d in tasks]
    if not cuts:
        raise ValueError("at least one task required")
    individual = [n-(u+v)//2 for u, v in cuts]
    a, b = map(min, zip(*cuts))
    r = (a+b)//2
    s = max(0, r-a)
    m = n-r
    assert 1 <= max(individual) <= m and 2*m < 3*max(individual)
    out = dict(names=m, individual=individual, cuts=cuts, common=(a, b), isolated=s)
    if construct:
        out.update(hit=_thresholds(n, r, s))
    return out
