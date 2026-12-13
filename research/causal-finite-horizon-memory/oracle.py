"""Finite independent oracle. Integer and exact rational arithmetic only."""
import json
from itertools import product
from fractions import Fraction as Q
from math import factorial

if not __debug__:
    raise RuntimeError("Use the standard interpreter with checks enabled.")


def action(A, v):
    return [sum(a*x for a, x in zip(row, v)) for row in A]


def hit_chains():
    # Each row has m live destinations and one outside destination.
    # Multiply probabilities at time t by 2^t throughout this test.
    result = []
    for m in (1, 2, 3):
        rows = [v for v in product(range(3), repeat=m+1) if sum(v) == 2]
        windows = [(m+13, 1), (m+24, 2), (m+39, 4)]
        H = max(L+W for L, W in windows)
        best = [0]*len(windows)
        paths = closed = identities = 0
        for matrix in product(rows, repeat=m):
            A = [row[:-1] for row in matrix]
            leave = [row[-1] for row in matrix]
            # First-hit columns from Q^(n-1) times the exit vector.
            exits = [[0]*m, leave]
            for n in range(2, H+1):
                exits.append(action(A, exits[-1]))
            for i in range(m):
                # Independently remove i and compute first-return and
                # no-return exit weights by a smaller matrix. Taboo rows
                # are not renormalized, including if some never exit.
                other = [j for j in range(m) if j != i]
                tab = [[A[j][k] for k in other] for j in other]
                launch = [A[i][j] for j in other]
                returning = [A[j][i] for j in other]
                escaping = [leave[j] for j in other]
                r, e = [0, A[i][i]], [0, leave[i]]
                for n in range(2, H+1):
                    r.append(action([launch], returning)[0])
                    e.append(action([launch], escaping)[0])
                    returning, escaping = action(tab, returning), action(tab, escaping)
                assert sum((r[n]+e[n]) << (H-n) for n in range(H+1)) <= 1 << H
                closed += int(sum(r[n] << (H-n) for n in range(H+1)) == 1 << H)
                for n in range(1, H+1):
                    assert exits[n][i] == e[n]+sum(r[l]*exits[n-l][i] for l in range(1, n))
                    identities += 1
                for j, (L, W) in enumerate(windows):
                    U = L+W
                    good = sum(exits[n][i] << (U-n) for n in range(L, U+1))
                    E = Q(6*W, L-m)
                    assert Q(good, 1 << U) <= 1-(1-E*E)**m/16
                    best[j] = max(best[j], good)
                paths += 1
        result.append(dict(m=m, kernels=len(rows)**m, marked_starts=paths,
                           all_mass_in_taboo_return=closed, renewal_identities=identities,
                           windows=[dict(L=L, W=W, maximum=Q(n, 1 << (L+W)))
                                    for (L, W), n in zip(windows, best)]))
    return result


def dress(pay, jumps, stop):
    # Explicit enumeration by number of loops via truncated polynomial
    # powers, not solving the backward equations of the Lean proof.
    H = len(pay)-1
    coeff = [stop]+[Q(0)]*H
    layer = {0: stop}
    for _ in range(H):
        new = {}
        for t, weight in layer.items():
            for length, p in jumps.items():
                if t+length <= H and p:
                    new[t+length] = new.get(t+length, Q(0))+weight*p
        for t, p in new.items():
            coeff[t] += p
        layer = new
        if not layer:
            break
    return [sum(coeff[n]*pay[t+n] for n in range(H-t+1)) for t in range(H+1)]


def profiles():
    # Includes singular rows (no terminal mass), coarse-only jumps and
    # mixtures of jumps both shorter and longer than the window.
    L, W, m = 27, 2, 3
    H, E = L+W, Q(6*W, L-m)
    rows = [dict(zip((1, 2, 5), (Q(v, 4) for v in r)))
            for r in product(range(5), repeat=3) if sum(r) <= 4]
    nprofiles = nterms = npairs = 0
    for j in range(len(rows)):
        f = s = r = [Q(int(t >= L)) for t in range(H+1)]
        for depth, index in enumerate((j, (j+11) % len(rows), (2*j+3) % len(rows)), 1):
            row = rows[index]
            B = sum(row.values())
            f = dress(f, row, 1-B)
            s = dress(s, {l: v for l, v in row.items() if l <= W}, 1-B)
            r = dress(r, {l: (1-E)*v/(1-B*E) for l, v in row.items()}, (1-B)/(1-B*E))
            nprofiles += 1
            for t in range(H+1):
                assert 0 <= r[t] <= 1 and 0 <= s[t] <= f[t] <= 1
                assert 2*f[t] <= 1+s[t]
                assert (1-E*E)**depth*(1-r[t])**2 <= 1-f[t]
                if t <= m:
                    assert 1-f[t] >= (1-E*E)**m/16
                nterms += 1
                for u in range(t+1):
                    d = t-u
                    rim = Q(0) if d > W else Q(4*W-2*d)/(2*W+E*max(0, L-t))
                    assert s[t]+r[u] <= 1+rim
                    assert d <= W or f[u]+f[t] <= 1
                    npairs += 1
    return dict(L=L, W=W, e=E, rows=len(rows), profiles=nprofiles,
                time_tests=nterms, paired_time_tests=npairs)


def tiny():
    # Exact noisy sign-plan loss, with no sampled physical truth.  z=x^2.
    # 16(x-c)^2 <= .09 (4+x^2)(4+c^2) iff the following check passes.
    def good(z, c):
        t = 16*(z+c*c)-Q(9, 100)*(4+z)*(4+c*c)
        return t <= 0 or t*t <= 1024*c*c*z

    H = 10
    # R17 writer: both loads set high, A keeps a high name with prob 2/3.
    # Multiplicities count the two distinct letters that both act as A.
    # At length t, masses still alive are integer numerators over 3^t.
    worst = [None]*(H+1)
    tested, counted = [0]*(H+1), [0]*(H+1)
    assert good(Q(1), Q(3, 4))

    def walk(z, high, low, word, multiplicity):
        t = len(word)
        tested[t] += 1
        counted[t] += multiplicity
        alive = high+low
        if worst[t] is None or alive < worst[t][0]:
            worst[t] = (alive, word)
        if t == H:
            return
        for letter, state, h, l, copies in (
                ("A", z/(1+z), 2*high, high+3*low, 2),
                ("L", z/2+Q(1, 4), 3*alive, 0, 1),
                ("B", z/2+Q(1, 2), 3*alive, 0, 1)):
            if h and not good(state, Q(3, 4)):
                h = 0
            if l and not good(state, Q(1, 4)):
                l = 0
            walk(state, h, l, word+letter, copies*multiplicity)
    walk(Q(1), 1, 0, "", 1)
    assert all((tested[t], counted[t]) == (3**t, 4**t) for t in range(H+1))
    assert all(Q(worst[t][0], 3**t) <= Q(2, 3)**((t+1)//2) for t in range(H+1))
    return dict(p=2, delta=Q(3, 10), actual_words=sum(counted), reduced_words=sum(tested),
                worst=[dict(horizon=t, minimum_pass=Q(alive, 3**t), witness=w)
                       for t, (alive, w) in enumerate(worst)])


def interior():
    # An arithmetic certificate, not an attempt to allocate the label set.
    p = 4
    delta, tau, a = Q(1, 2**128), Q(1, 2**132), Q(1, 2**44)
    N, H, alpha = 2**176, 2**200, Q(1, 2**20)
    assert a**(p+2) == tau*tau and N*a**p == 1 and tau <= delta <= a
    gain = delta**2/tau**2
    assert gain == 256
    assert 1/delta < N < H < 1/delta**p
    # e^32 is between the degree-64 sum and that sum plus a geometric
    # bound on the omitted terms, whose successive ratios are <= 32/66.
    lower = sum(Q(32**k, factorial(k)) for k in range(65))
    upper = lower+Q(32**65, factorial(65))/(1-Q(32, 66))
    assert 0 < lower < upper
    failure = Q(2*H, N-4)/lower
    cap = (69+512*p)*N
    assert failure < alpha and cap < 2**188
    expense = 64*(256*p)**p
    m = N//expense
    n = H//(128*m)
    assert m == 2**130 and n == 2**63
    # (1-q)^n <= 1/(1+n*q), q=e^-32/16.
    survival_cap = 1/(1+n/(16*upper))
    assert survival_cap < Q(1, 1000)
    # Deterministic comparison on a single unary prefix of length H.
    d = H//16
    early = Q(1, 2**49)
    late = early*Q(3, 4)
    assert d*early**p == 1 and H//2*late**p > 1
    assert d+H//2 <= H and early-late > 3*delta
    assert d == 2**196
    return dict(p=p, delta=delta, design_tolerance=tau, threshold=a, gain=gain,
                N=N, H=H, alpha=alpha, small_width=m, blocks=n,
                small_width_pass_below="1/1000", small_width_pass_bound=survival_cap,
                width_cap=cap, writer_bits_at_most=188, writer_bits_at_least=131,
                failure_bound=failure, deterministic_bits_at_least=197)


if __name__ == "__main__":
    print(json.dumps(dict(first_hits=hit_chains(), geometric_profiles=profiles(),
                          all_prefix_tiny=tiny(), interior=interior()),
                     indent=2, sort_keys=True, default=str))
