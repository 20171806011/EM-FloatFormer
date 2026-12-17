"""Independent exact finite checks for the world-memory identifiability lane.
Use CPython, no dependencies, no ambient data or network.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product, count
from heapq import heappush, heappop
from math import prod, comb
import json

HALF = Q(1, 2)
ETA = Q(1, 2)
PGOOD = Q(1, 4)
PBAD = Q(1, 3)
P_TASK = Q(1, 5)
ATT = {"g": 1 - 2*PGOOD, "b": 1 - 2*PBAD}
LETTERS = (("i", 0), ("g", -1), ("g", 1), ("b", -1), ("b", 1))
ACTIONS = ("i", "g", "b")


def addto(d, i, p):
    if p:
        d[i] = d.get(i, Q(0))+p


class World:
    """Positive-tilt parity blocks with stationary uniform phase."""
    def __init__(self, L, eta=ETA):
        self.L = L
        self.eta = eta
        states = [(0, 1)]+[(j, x) for j in range(1, L) for x in (-1, 1)]
        index = {s: i for i, s in enumerate(states)}
        self.n = len(states)
        self.pi = (Q(1, L),)+(Q(1, 2*L),)*(2*(L-1))
        self.m = {a: [None]*self.n for a in LETTERS}
        for row, (j, accum) in enumerate(states):
            coeff = {a: {} for a in LETTERS}
            for x in (-1, 1):
                end = j+1 == L
                px = (1+eta*accum*x)/2 if end else HALF
                nxt = index[(0, 1) if end else (j+1, accum*x)]
                for a in LETTERS:
                    probe, y = a
                    po = (1+ATT[probe]*x*y)/2 if probe != "i" else 1
                    addto(coeff[a], nxt, px*po)
            for a in LETTERS:
                self.m[a][row] = tuple(sorted(coeff[a].items()))
        v = self.forward(self.pi, ("i", 0))
        assert v == self.pi and sum(v) == 1
        for a in ACTIONS:
            action_letters = [x for x in LETTERS if x[0] == a]
            for i in range(self.n):
                assert sum(p for w in action_letters for _, p in self.m[w][i]) == 1

    def backward(self, z, a):
        return tuple(sum((p*z[j] for j, p in rr), Q(0)) for rr in self.m[a])

    def forward(self, row, a):
        z = [Q(0)]*self.n
        for i, v in enumerate(row):
            if v:
                for j, p in self.m[a][i]:
                    z[j] += v*p
        return tuple(z)

    def prob(self, word):
        row = self.pi
        for a in word:
            row = self.forward(row, a)
        return sum(row)


def fresh(word):
    return HALF**sum(a != "i" for a, _ in word)


def critical(word, L, eta=ETA):
    """Likelihood ratio P/F in the <= L probe region."""
    obs = [(j, a, y) for j, (a, y) in enumerate(word) if a != "i"]
    assert len(obs) <= L
    if len(obs) != L or obs[-1][0]-obs[0][0] != L-1:
        return Q(1)
    return 1+eta*prod(ATT[a]*y for _, a, y in obs)/L


def rank_certificate(world, charged):
    """BFS on actual word columns, skipping dependent directions only."""
    def backward(v, a):
        return (v[0]*(1 if a[0] == "i" else HALF),)+world.backward(v[1:], a)

    def contrast(v):
        return sum(x*z for x, z in zip(world.pi, v[1:]))-v[0]

    pivots = {}
    pending = []
    ids = count()
    profile = {}
    witness = None
    tried = 0

    def vector_basis_insert(v):
        a = list(v)
        for k, p in sorted(pivots.items()):
            coeff = a[k]
            if coeff:
                a = [x-coeff*y for x, y in zip(a, p)]
        k = next((j for j, x in enumerate(a) if x), None)
        if k is not None:
            val = a[k]
            pivots[k] = tuple(x/val for x in a)
            return True
        return False

    heappush(pending, (0, 0, next(ids), (Q(1),)*(world.n+1), ()))
    while pending:
        cost, horizon, _, v, w = heappop(pending)
        tried += 1
        if witness is None and contrast(v):
            witness = (w, contrast(v), cost)
        if vector_basis_insert(v):
            profile[cost] = len(pivots)
            for a in LETTERS:
                heappush(pending, (cost+(a[0] != "i" or not charged), horizon+1,
                                   next(ids), backward(v, a), (a,)+w))
    assert tried == 1+len(pivots)*len(LETTERS)
    if charged:
        assert profile == {**{k: k+1 for k in range(world.L)}, world.L: 2*world.L}
    else:
        assert profile == {k: k+1 for k in range(2*world.L)}
    assert witness is not None
    w, d, cost = witness
    assert cost == world.L
    assert cost <= len(pivots)-profile[0]
    assert len(w) == world.L and world.prob(w)-fresh(w) == d
    assert len(w) <= len(pivots)-1 <= world.n
    # Independent rank solver check: each basis original word is a real word;
    # each image left-reduces to zero once the BFS is complete.
    for p in pivots.values():
        assert p[next(i for i, v in enumerate(p) if v)] == 1
        for a in LETTERS:
            z = list(backward(p, a))
            for k, row in sorted(pivots.items()):
                c = z[k]
                if c:
                    z = [x-c*y for x, y in zip(z, row)]
            assert all(x == 0 for x in z)
    return {"dimension": world.n+1, "rank": len(pivots), "tries": tried,
            "length": len(w), "charged": charged, "witness_cost": cost,
            "rank_after_basis_insertions_at_cost": profile,
            "word": w, "persistent_minus_fresh": str(d)}


def direct_blocks(start_phase, L, word, eta=ETA):
    """Independent shifted-factor route. It integrates hidden signs in each
    touched block, including possible pre-window/missing coordinates.
    """
    by_block = {}
    for t, (a, y) in enumerate(word):
        b, j = divmod(t+start_phase, L)
        if a != "i":
            by_block.setdefault(b, {})[j] = ATT[a]*y
    return fresh(word)*prod(
        (1+eta*prod(obs.values()) if len(obs) == L else 1)
        for obs in by_block.values()
    )


def dp_tv(world, H, budget):
    """All adaptive policies, finite publicly known envelope for this check.
    Masses stay unnormalized from root so the objective adds over branches.
    """
    @lru_cache(None)
    def go(h, b, f, m):
        stop = abs(f-sum(m))
        if h == 0 or b == 0:
            return stop
        vals = []
        for a in ACTIONS:
            outs = (0,) if a == "i" else (-1, 1)
            vals.append(sum(go(h-1, b-(a != "i"), f/len(outs),
                               world.forward(m, (a, z))) for z in outs))
        return max(stop, *vals)

    value = go(H, budget, Q(1), world.pi)/2
    return value, go.cache_info().currsize


def minimize_bayes_and_minimax(delta):
    """Endpoint receiver with a final noisy sign measurement."""
    bayes = HALF-delta/4
    assert (HALF+(1-delta)/2)/2 == bayes
    minimax = 1/(2+delta)
    u, v = 2*minimax, Q(0)
    assert u/2 == 1-(1+delta)*u/2 == minimax and v == 0
    assert u == 1 if not delta else 0 < v+u < 1
    task = lambda e: P_TASK+(1-2*P_TASK)*e
    return {"delta": str(delta), "model_bayes": str(bayes),
            "model_minimax": str(minimax), "task_bayes": str(task(bayes)),
            "task_minimax": str(task(minimax))}


def controller_checks(L):
    signatures = set()
    answers = 0
    for z in product((-1, 1), repeat=L):
        count, sign, state = 0, 1, 0
        signatures.add(state)
        for y in z:
            count += 1
            sign *= y
            state = 2*count-(sign == -1)
            assert (state+1)//2 == count
            assert ((state & 1) == 1) == (sign == -1)
            signatures.add(state)
        inferred_P = sign == 1
        for receipt in (-1, 1):
            out = -receipt if inferred_P else receipt
            assert ((out != receipt) == inferred_P)
            answers += 1
    assert signatures == set(range(2*L+1))
    # Exact acceptance distinguishes count/phase by grafting a common suffix.
    conflicts = 0
    for a, b in product(signatures, repeat=2):
        if a == b:
            continue
        da, db = (a+1)//2, (b+1)//2
        pa, pb = a % 2, b % 2
        suffix_count = L-da
        assert da+suffix_count == L
        assert da != db and db+suffix_count != L or da == db and pa != pb
        conflicts += 1
    return {"states": len(signatures), "terminal_answer_checks": answers,
            "ordered_splice_conflicts": conflicts}


def upper_route(L, n, eta, p):
    """One pass through L timed phases, n consecutive blocks each,
    one idle tick between phase groups. Reuses the same score counter.
    """
    xi = eta*(1-2*p)**L
    threshold = n*(HALF+xi/4)
    k = -(-threshold.numerator//threshold.denominator)
    starts = [tuple(j*(n*L+1)+i*L for i in range(n)) for j in range(L)]
    assert all({t % L for t in ts} == {j} for j, ts in enumerate(starts))
    assert max(ts[-1]+L for ts in starts) == n*L*L+L-1

    def cdf(lo, hi, chance):
        return sum((comb(n, i)*chance**i*(1-chance)**(n-i)
                    for i in range(lo, hi)), Q(0))

    fp_phase = cdf(k, n+1, HALF)
    fn_correct = cdf(0, k, (1+xi)/2)
    worst_model_err = max(min(Q(1), L*fp_phase), fn_correct)
    return {"L": L, "per_phase_blocks": n, "aligned_parity_bias": str(xi),
            "threshold_plus_count": k, "probes_hard": n*L*L+1,
            "clock_ticks_calibration_hard": n*L*L+L-1,
            "controller_labels_upper": L**2*n*(n+1)+L+2,
            "fresh_error_union_fraction": str(min(Q(1), L*fp_phase)),
            "persistent_error_upper_fraction": str(fn_correct),
            "model_worst_error_lt_1_4": worst_model_err < Q(1, 4),
            "task_worst_error_lt_7_20": P_TASK+(1-2*P_TASK)*worst_model_err < Q(7, 20)}


def main():
    assert __debug__
    out = {"all_integer_rational": True, "rank": {}, "likelihood": {}, "dp": []}
    for L in range(2, 8):
        m = World(L)
        assert m.prob((("i", 0),)) == 1
        out["rank"][str(L)] = {"clock": rank_certificate(m, False),
                                 "charged": rank_certificate(m, True)}
        out["likelihood"][str(L)] = {}
        rows = 0
        cooldown_rows = 0
        for k in range(0, (L+2 if L <= 4 else 4)+1):
            for w in product(LETTERS, repeat=k):
                closed = sum((direct_blocks(o, L, w) for o in range(L)), Q(0))/L
                actual = m.prob(w)
                assert closed == actual
                if sum(a != "i" for a, _ in w) <= L:
                    assert actual == fresh(w)*critical(w, L)
                rows += 1
                if all(a[0] == "i" or b[0] == "i" for a, b in zip(w, w[1:])):
                    assert actual == fresh(w)
                    cooldown_rows += 1
        for start in range(3):
            w = (("i", 0),)*start+(("g", 1),)*L
            ratio = m.prob(w)/fresh(w)
            assert ratio == 1+ETA*ATT["g"]**L/L
        d = ETA*ATT["g"]**L/L
        out["likelihood"][str(L)] = {"row_checks": rows, "cooldown_row_checks": cooldown_rows,
                                    **minimize_bayes_and_minimax(d),
                                    **controller_checks(L)}
        if L <= 4:
            for H, B in {(L, L-1), (L-1, L), (L, L), (L+1, L)}:
                tv, count = dp_tv(m, H, B)
                assert tv == (d/2 if min(H, B) >= L else 0)
                out["dp"].append([L, H, B, str(tv), count])
    out["dp"].sort()
    out["larger_budget"] = upper_route(2, 96, Q(3, 4), Q(1, 10))
    assert out["larger_budget"]["model_worst_error_lt_1_4"]
    assert out["larger_budget"]["task_worst_error_lt_7_20"]
    print(json.dumps(out, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
