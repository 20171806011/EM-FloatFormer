"""Exact finite audits for the private-randomness deficit problem. Python 3.10+."""
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import comb, prod
import json

from exact_game import solve

B = (0, 1)
H = tuple(product((-1, 1), repeat=2))


def check(ok, *note):
    if not ok:
        raise ArithmeticError(note)


def digest(x):
    return sha256(json.dumps(x, separators=(",", ":"), sort_keys=True).encode()).hexdigest()


def stopping_tables():
    """Count DP for the minimum stopping charge, NOT a claim to solve the game."""
    max_n = 512
    rows = [[0]*(max_n+1)]
    probes = 0
    for t in range(1, 25):
        prev = rows[-1]
        row = []
        for n in range(max_n+1):
            c = min(max(n-2*a, prev[a]+prev[n-a]) for a in range(n//2+1))
            check((c == 0) == (n % (1 << t) == 0), t, n)
            check(n > t or c == n)
            if n:
                for v in (2, 4, 8, 16):
                    # u = 1/v. The stopped-mass collision bound, in integers.
                    check(max(0, n-v*c)**2 * 2**t * (v*v)**t
                          <= n**3 * (v*v+1)**t, n, t, c)
                    probes += 1
            row.append(c)
        rows.append(row)
    games = []
    for t in range(1, 5):
        for n in range(1, 9 if t < 4 else 5):
            d = solve(t, n)
            q = F(rows[t][n], n)
            check(q/4 <= d <= q, t, n, d, q)
            check((d == 0) == (n % (1 << t) == 0))
            if n == 1:
                check(d == F(1, 2))
            if not n % 2 and 2 <= n <= t:
                check(d == F(1, 4))
            games.append([t, n, str(q), str(d)])
    return {"counts": 24*max_n, "clipping_inequalities": probes,
            "stopping_table_sha256": digest(rows), "minimax_games": len(games),
            "columns": ["T", "uniform_atoms", "minimum_normalized_charge", "optimal_hit_deficit"],
            "game_values": games}


def fixed_plans():
    """Score the same deterministic controller under four fixed worlds.
    The two stopping selectors use one common all-zero-question reference law.
    All scores at depth t are multiplied by 2**t for the signs, without dividing
    by the initial source mass. No logs or numerical entropy approximations.
    """
    summaries = []
    nodes = 0
    for horizon, weights, key in product(range(1, 7),
                 [(1, 1, 1, 1), (1, 1, 2, 4), (1, 1, 2, 2, 2), (1, 2, 3, 5, 8)], range(8)):
        def action(path, q, i):
            # An arithmetic family indexed by the entire public transcript.
            v = (path*0x1e35a7bd + key*0x7901 + q*0x85a31 + i*0x9e3779b1) & 0xffffffff
            v = ((v ^ (v >> 13))*0x27d4eb2d) & 0xffffffff
            return (v ^ (v >> 11)) & 1

        def walk(t, indices, path):
            nonlocal nodes
            nodes += 1
            mass = sum(weights[i] for i in indices)
            if t == 0 or not indices:
                return ((0,)*4, 0, 0, 0, 0, mass)
            branches = []
            scale = 1 << t
            for q in B:
                sets = tuple(tuple(i for i in indices if action(path, q, i) == a) for a in B)
                b = 2*sum(weights[i] for i in sets[1])-mass
                ch = [walk(t-1, sets[a], 8*path+4*q+2*a+z) for a, z in product(B, repeat=2)]
                branches.append(tuple(h[q]*b*scale + sum(u[0][j] for u in ch)
                                      for j, h in enumerate(H)))
                if q == 0:
                    cont = sum(u[1] for u in ch)
                    jump = b*scale
                    cost = max(abs(jump), cont)
                    if abs(jump) >= cont:
                        high, low = max(jump, 0), min(jump, 0)
                    else:
                        high = jump+sum(u[2] for u in ch)
                        low = jump+sum(u[3] for u in ch)
                    variation = abs(jump)+sum(u[4] for u in ch)
                    light = sum(u[5] for u in ch) if 2*abs(b) <= mass else 0
            pay = tuple(map(min, *branches))
            check(high-low == cost and cost <= -2*min(pay))
            check(variation <= t*cost and mass*scale-light <= 2*cost)
            check(light**2 * 4**t <= scale*len(indices)*mass**2*5**t)
            return pay, cost, high, low, variation, light

        pay, cost, high, low, variation, light = walk(horizon, tuple(range(len(weights))), 1)
        m, s = sum(weights), 1 << horizon
        # (T*m-variation/scale)*ln 2 <= m ln m - sum_i w_i ln w_i.
        check(2**(horizon*m*s-variation)*prod(w**(w*s) for w in weights) <= m**(m*s))
        summaries.append((horizon, weights, key, pay, cost, high, low, variation, light))
    return {"plans": len(summaries), "recursive_nodes_including_empty": nodes,
            "plan_results_sha256": digest(summaries)}


@lru_cache(None)
def count(t, j):
    """Direct binomial sum, rather than the recursive counts used in Lean."""
    return sum(comb(t, k) for k in range(j, t+1))


def hard_policy(T, r):
    """Evaluate one implementable integer scheme against optimal public selectors.

    Use the complete Hamming tail plus extra copies of all ones. Alternate
    by coordinate; in even horizons use the previous public sign to orient
    a newly odd coordinate on the final round. Returned edges have scale 2
    times the seed count. Signs earlier than the last useful one do not
    change this controller; the two optimal continuation values coincide.
    """
    K = 1 << r
    j = next(i for i in range(T+1) if count(T, i) <= K)
    R = K - count(T, j)
    A = comb(T-1, j-1) if j else 0
    check((A+R)**2*T <= 36*(T-r)*K*K)

    @lru_cache(None)
    def node(t, boundary, extra, mask):
        if not extra and boundary > t:
            return (0,)*4
        one = count(t-1, max(boundary-1, 0)) + extra
        zero = count(t-1, boundary)
        bias = one-zero
        check(one+zero == count(t, boundary)+extra and bias >= 0)
        if t == 1:
            def last(h, z, q):
                orient = -1 if (1 << q) & mask else (z if T % 2 == 0 else 1)
                return orient*h[q]*bias
            # z is visible to the selector, hence the minimum is INSIDE its average.
            return tuple(sum(min(last(h, z, q) for q in B) for z in (-1, 1)) for h in H)
        rows = []
        for q in B:
            nxt = mask ^ (1 << q)
            u = node(t-1, boundary, 0, nxt)
            v = node(t-1, max(boundary-1, 0), extra, nxt)
            shift = (-2 if mask & (1 << q) else 2)*bias
            rows.append(tuple(h[q]*shift+u[i]+v[i] for i, h in enumerate(H)))
        return tuple(map(min, *rows))

    vector = node(T, j, R, 0)
    loss = F(-min(vector), 4*K)
    check(loss == F(A+R, 2*K), T, r, j, R, vector)
    check(F(T-r, T) <= 2304*loss**2)
    states = node.cache_info().currsize
    node.cache_clear()
    return [T, r, j, str(R), str(loss), states]


def hard_grid():
    cases = [(t, r) for t in range(1, 17) for r in range(t)]
    cases += [(t, r) for t in (31, 32, 63, 64, 127, 128)
              for r in (1, t//2, t-3, t-1)]
    rows = [hard_policy(*cell) for cell in cases]
    return {"cases": len(rows), "dynamic_states": sum(row[-1] for row in rows),
            "results_sha256": digest(rows),
            "sample_columns": ["T", "r", "threshold", "padding", "policy_hit_deficit", "states"],
            "samples": [row for row in rows if row[0] >= 31 and row[1] == row[0]-1]}


@lru_cache(None)
def alternate(t, h, o, mask):
    if not t:
        return 0
    # Orientation and both past signs may be known to the selector.
    return min(h[q]*o[q]*(-1 if mask & (1 << q) else 1)
               + alternate(t-1, h, o, mask ^ (1 << q)) for q in B)


def parity_tests():
    rows = []
    for t in range(1, 129):
        empty, one = [], []
        for h in H:
            signed = [alternate(t, h, o, 0) for o in H]
            check(sum(signed) == -2, t, h, signed)
            # With no seed: fix the first action, choose the other orientation
            # from the first raw sign. With one seed bit: expose the two labels.
            empty.append(min(F(sum(h[q]+alternate(t-1, h, (1,z) if q == 0 else (z,1),
                                                1 << q) for z in (-1, 1)), 2)
                             for q in B))
            one.append(min(F(sum(h[q]*a+alternate(t-1, h, (a,z), 0)
                                 for a, z in H), 4) for q in B))
        check(min(empty) == -1)
        check(min(one) == (0 if t == 1 else F(-1, 2)))
        rows.append([t, list(map(str, empty)), list(map(str, one))])
    return {"horizons": len(rows), "orientation_world_pairs": 16*len(rows),
            "values_sha256": digest(rows)}


def gate_grid():
    # Walk an exact prefix tree. First two public signs are retained; all
    # later signs can lead to independently minimized copies of the same state.
    records = []
    for tail in range(1, 13):
        @lru_cache(None)
        def walk(h, m, L, orient):
            if m == 0:
                return (F(alternate(tail, h, orient, 0)), F(0)) if L else (F(0), F(tail))
            signs = (-1, 1) if len(orient) < 2 else (None,)
            branches = []
            for a in (-1, 1):
                # Ascending prefix order, zero side first. Only cardinality matters.
                count_low = min(1 << (m-1), L)
                num = count_low if a == -1 else L-count_low
                for z in signs:
                    v, c = walk(h, m-1, num, orient+(z,) if z is not None else orient)
                    branches.append((a, v, c))
            total = len(branches)
            edge = min(sum(h[q]*a+v for a, v, _ in branches)/total for q in B)
            return edge, 1+sum(c for _, _, c in branches)/total
        for M in range(2, 8):
            for L in range(2**M+1):
                for h in H:
                    value, draws = walk(h, M, L, ())
                    alpha = F(L, 2**M)
                    check(value == -alpha/2 and draws == tail+M-tail*alpha)
                    records.append([tail, M, L, h, str(value), str(draws)])
        walk.cache_clear()
    return {"fixed_world_gate_runs": len(records), "results_sha256": digest(records)}


def schedules():
    rows = []
    for T in (*range(1, 258), 512, 1024, 4096, 65536, 1048576):
        M = max(2, (T*T-1).bit_length())
        budgets = range(T+1) if T <= 257 else sorted({0, 1, M-1, M, T//2, T-1, T})
        for r in budgets:
            k = T-r
            if r == 0:
                used, loss = F(0), F(1, 2)
            elif k == 0:
                used, loss = F(T), F(0)
            elif r < M:
                used, loss = F(1), F(1, 4)
            else:
                t = T-M
                num = ((1 << M)*k+t-1)//t
                alpha = F(num, 1 << M)
                check(F(k, t) <= alpha <= 1 and alpha < F(k, t) + F(1, 1 << M))
                used, loss = T-t*alpha, alpha/4
            check(used <= r and 4*T*loss >= k)
            if 0 < r < T and M < T:
                check(loss <= F(k, 4*(T-M)) + F(1, 4*T*T))
            rows.append([T, r, M, str(used), str(loss)])
    key = next(row for row in rows if row[:2] == [65536, 65535])
    check(21*F(key[-1]) < F(1, 12288))
    return {"budgets": len(rows), "results_sha256": digest(rows),
            "sample_columns": ["T", "r", "candidate_prefix", "expected_bits", "hit_deficit"],
            "samples": [row for row in rows if row[0] >= 512 and row[0]-row[1] == 1]}


if __name__ == "__main__":
    obj = {"support": stopping_tables(), "stopping": fixed_plans(),
           "integer_tape": hard_grid(), "orientations": parity_tests(),
           "sampler": gate_grid(), "schedules": schedules()}
    print(json.dumps(obj, indent=2, sort_keys=True))
