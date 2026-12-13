"""All-word finite controller checks using only integers and exact fractions."""
from bisect import bisect_left
from collections import Counter, deque
from fractions import Fraction as Q
from itertools import product
import json

if not __debug__:
    raise RuntimeError("Checks require Python assertions.")


def z_image(z, eta):
    """z=x^p. Alphabet: neutral 1, neutral 1+eta, lower load, upper load."""
    return z/(1+z), z/(1+(1+eta)*z), z/2+Q(1, 4), z/2+Q(1, 2)


def stationary(p, J, eta):
    tau = Q(1, 2**J)
    grid = {Q(1)}
    for j in range(J):
        left = Q(1, 2**(j+1))
        n = 2*p*2**(J+(p-1)*(j+1))
        grid.update(left*(1+Q(i, n)) for i in range(n))
    grid = sorted(grid)
    assert grid[0] == tau and grid[-1] == 1
    U = [u**p for u in grid]
    L = [(u-tau)**p for u in grid]
    arcs = []
    for i in range(len(grid)):
        image = z_image(U[i], eta)
        targets = [bisect_left(U, z) for z in image]
        # Universal invariant over the entire input interval of each label.
        for y, z, k in zip(z_image(L[i], eta), image, targets):
            assert L[k] <= y <= z <= U[k]
        arcs.append(targets)
    found, pending = {len(grid)-1}, [len(grid)-1]
    for i in pending:
        for j in arcs[i]:
            if j not in found:
                found.add(j)
                pending.append(j)
    return dict(p=p, eta=eta, delta=tau, names=len(grid), reachable=len(found),
                checked_arcs=4*len(grid), loss_budget=tau*tau/32)


# Public comparator for p=2. Right endpoints of aligned calendar cells use
# 1/TICKS time units. For tested dyadic speeds the check below is exact.
TICKS = 1024
DEN = 2**20


def construct_calendar(e, r):
    """Tolerance delta=8/e, threshold N=e^2; eta=1/r, with 0 denoting zero."""
    N = e*e
    period_ticks = N*TICKS
    extra = TICKS//r if r else 0
    assert not r or r*extra == TICKS
    young = extra*e > TICKS
    K = Q(extra*extra*N, TICKS)
    assert K.denominator == 1
    K = int(K)

    def safe(s, width):
        # (width/TICKS)^2 <= (s/TICKS)^3/e^2
        return s > 0 and width**2*period_ticks <= s**3

    def promote(t, capped, s, width):
        # State = (public phase, lane, age of right endpoint, cell width).
        assert safe(s, width) and (t*TICKS-s) % width == 0
        assert s <= period_ticks + 2*TICKS
        while not capped or 2*width <= extra:
            parent_s = s-(t*TICKS-s) % (2*width)
            if not safe(parent_s, 2*width):
                break
            s, width = parent_s, 2*width
        assert width <= period_ticks
        if capped and s >= K:
            return promote(t, False, s, width)
        if s >= period_ticks:
            return t, 0, 0, 0
        return t, 2 if capped else 1, s, width

    def birth(t, num, den):
        # New anchor z=num/den, so its true inverse age is den/num.
        return promote(t, young, TICKS*den//num, 1)

    def representative(q):
        _, mode, s, _ = q
        # Return the rational square of the output center.
        return (TICKS, max(s, TICKS)) if mode else (1, N)

    def children(q):
        t, mode, s, width = q
        t = (t+1) % N
        if mode:
            a = promote(t, mode == 2, s+TICKS, width)
            b = promote(t, mode == 2, s+TICKS+(extra if mode == 2 else 0), width)
        else:
            a = b = (t, 0, 0, 0)
        u, v = representative(q)
        c = birth(t, 2*u+v, 4*v)
        d = birth(t, u+v, 2*v)
        return a, b, c, d

    root = birth(0, 1, 1)
    order, index, edges = [root], {root: 0}, []
    for state in order:
        row = []
        for nxt in children(state):
            if nxt not in index:
                index[nxt] = len(order)
                order.append(nxt)
            row.append(index[nxt])
        edges.append(row)
    return order, edges, [representative(q) for q in order]


def check_calendar(e, r):
    """Verify the compiled transducer by an independent interval invariant.
    No reference to timestamp-cell error estimates or ghost ages is needed.
    """
    states, rows, upper = construct_calendar(e, r)
    N = e**2
    eta = Q(1, r) if r else Q(0)
    h, d = (1+eta).as_integer_ratio()
    B = DEN
    # Generate safe lower endpoints for z by monotone propagation and
    # downward rounding on a separate grid. Overflow can start at zero.
    low = [B+1]*len(rows)
    low[0] = B
    queue = deque([0])
    while queue:
        i = queue.popleft()
        a = low[i]
        floor_z = (a*B//(B+a), d*a*B//(d*B+h*a), (2*a+B)//4, (a+B)//2)
        for j, b in zip(rows[i], floor_z):
            if states[j][1] == 0:
                b = 0
            if b < low[j]:
                low[j] = b
                queue.append(j)

    # Check every edge afresh without floor operations. All four maps
    # preserve order, so endpoint inequalities certify whole intervals.
    assert low[0] <= B and upper[0][0] == upper[0][1]
    for i, row in enumerate(rows):
        u, v = upper[i]
        a = low[i]
        assert 0 <= a <= B and a*v <= u*B and 0 < u <= v
        # sqrt(u/v)-sqrt(a/B) <= 8/e by squaring only nonnegative sides.
        diff = max(0, u*B*N+a*v*N-64*v*B)
        assert diff**2 <= 4*u*a*v*B*N*N
        bottom = ((a, B+a), (d*a, d*B+h*a), (2*a+B, 4*B), (a+B, 2*B))
        top = ((u, v+u), (d*u, d*v+h*u), (2*u+v, 4*v), (u+v, 2*v))
        for j, (lo, ld), (hi, hd) in zip(row, bottom, top):
            assert states[j][0] == (states[i][0]+1) % N
            assert low[j]*ld <= lo*B
            a2, b2 = upper[j]
            assert hi*b2 <= a2*hd
    widths = Counter(t for t, _, _, _ in states)
    assert len(widths) == N
    return dict(p=2, eta=eta, delta=Q(8, e), period=N, dated_names=len(states),
                occupied_by_lane=dict(sorted(Counter(mode for _, mode, _, _ in states).items())),
                peak_names=max(widths.values()), checked_arcs=4*len(rows),
                loss_budget=Q(2, e**2))


def V(x):
    return (4-x*x)/(4+x*x), 4*x/(4+x*x)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def raw_loss(x, action, ans):
    total = Q(0)
    for truth in product((-1, 1), repeat=2):
        corr = dot((Q(3, 5), Q(4, 5)), truth)
        for sign in (-1, 1):
            prob = (1+sign*dot(action, V(x))*corr/4)/2
            assert 0 < prob < 1
            for q in [0, 1]:
                total += prob*(truth[q]-ans[sign][q])**2/8
    return total


def signal_check():
    count = 0
    for x, y in product((Q(i, 16) for i in range(17)), repeat=2):
        action = V(y)
        assert dot(action, action) == 1
        signed = {s: (s*Q(3, 20), s*Q(1, 5)) for s in (-1, 1)}
        chord = sum((a-b)**2 for a, b in zip(V(x), V(y)))
        assert 16*(x-y)**2 <= 25*chord and chord <= (x-y)**2
        assert 32*raw_loss(x, action, signed) == 31+chord
        # Include genuinely nonodd answers and a constant reply.
        for answers in (signed, {-1: (Q(1, 7), Q(-1, 9)), 1: (Q(3, 4), Q(0))},
                        {-1: (Q(0), Q(0)), 1: (Q(0), Q(0))}):
            c = 2*sum(s*dot((Q(3, 5), Q(4, 5)), answers[s]) for s in (-1, 1))
            energy = 8*sum(dot(b, b) for b in answers.values())
            excess = 32*raw_loss(x, action, answers)-31
            assert excess == 1+energy-2*c*dot(action, V(x))
            assert excess >= sum((a-c*b)**2 for a, b in zip(V(x), action))
            count += 1
    return count


def main():
    autos = [stationary(p, j, a) for p, j in [(2, 3), (2, 4), (3, 2), (5, 2)]
             for a in (Q(0), Q(1, 7), Q(1))]
    clocks = [check_calendar(e, r) for e, r in
              [(16, 0), (16, 8), (16, 2), (16, 1), (32, 0), (32, 8)]]
    out = dict(physical_cases=signal_check(), stationary=autos, calendar=clocks,
               stationary_arcs=sum(c["checked_arcs"] for c in autos),
               calendar_arcs=sum(c["checked_arcs"] for c in clocks),
               dated_names=sum(c["dated_names"] for c in clocks))
    print(json.dumps(out, sort_keys=True, indent=2, default=str))


if __name__ == "__main__":
    main()
