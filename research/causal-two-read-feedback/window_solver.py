"""Exact primal and dual certificates for the last-label constraint.

The system uses normalized amplitudes in [-1,1]. Each interior contact
is represented once, with the combined weight of its two equal rows.
Every accepted iterate uses rational arithmetic. The optional Newton
proposal can never certify success on its own.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from math import lcm


def dot(x, y):
    return sum((a*b for a, b in zip(x, y)), Q())


class NonPositive(ArithmeticError):
    pass


def integers(rows):
    d = lcm(*(x.denominator for row in rows for x in row))
    return d, [[x.numerator*(d//x.denominator) for x in row] for row in rows]


def linear_solve(A, columns):
    """Rational solve with exact integer divisions (Bareiss elimination)."""
    n = len(A)
    den, M = integers(A)
    denom, rhs = integers(columns)
    B = [row+list(u) for row, u in zip(M, zip(*rhs))]
    m = len(columns)
    prev = 1
    for j in range(n):
        pivot = B[j][j]
        if pivot <= 0:
            raise NonPositive("Non-positive pivot")
        for i in range(j+1, n):
            a = B[i][j]
            for t in range(j+1, n+m):
                B[i][t], remainder = divmod(pivot*B[i][t]-a*B[j][t], prev)
                if remainder:
                    raise ArithmeticError("Inexact elimination")
        prev = pivot
    out = []
    for t in range(n, n+m):
        nums = [0]*n
        for i in reversed(range(n)):
            u = prev*B[i][t]-sum(B[i][j]*nums[j] for j in range(i+1, n))
            nums[i], remainder = divmod(u, B[i][i])
            if remainder:
                raise ArithmeticError("Inexact back substitution")
        out.append(tuple(Q(num*den, prev*denom) for num in nums))
    return tuple(out)


@lru_cache(maxsize=64)
def residuals(L):
    """The four affine residuals of each distinct fee, as (coeffs, bias)."""
    if L < 4:
        raise ValueError("At least four final labels are needed.")
    slots = []
    for j in range(L-2):
        rows = []
        i = max(j-1, 0)
        for l in range(i, i+4):
            a = [Q()] * L
            a[l] = Q(1)
            c = Q(0)
            if not j:
                c = Q(1)
            elif j == L-3:
                c = Q(-1)
            else:
                a[j-1] -= Q(1, 2)
                a[j+3] -= Q(1, 2)
            rows.append((tuple((m, x) for m, x in enumerate(a) if x), c))
        slots.append(tuple(rows))
    return tuple(slots)


@dataclass(frozen=True)
class Certificate:
    weights: tuple
    vector: tuple
    lower: Q
    maximum: Q
    steps: int
    safe_steps: int

    @property
    def palette(self):
        return tuple(sorted(min(Q(1), max(Q(-1), v)) for v in self.vector))


@dataclass(frozen=True)
class Fit:
    weights: tuple
    V: tuple
    fees: tuple
    minimum: Q
    H: list
    gradient: list

    def certificate(self, j, safe_steps):
        return Certificate(self.weights, self.V, self.minimum, max(self.fees), j, safe_steps)


def fit(weights):
    """Unconstrained weighted least squares, solved over the rationals."""
    assert sum(weights) == 1 and min(weights) >= 0
    L = len(weights)+2
    H = [[Q() for _ in range(L)] for _ in range(L)]
    rhs = [Q()] * L
    rows = residuals(L)
    for w, pane in zip(weights, rows):
        for a, c in pane:
            for i, x in a:
                rhs[i] -= w*x*c
                for j, y in a:
                    H[i][j] += w*x*y
    (V,) = linear_solve(H, [rhs])
    fees, G = [], []
    for pane in rows:
        fee = Q()
        g = [Q()] * L
        for a, c in pane:
            res = sum((x*V[i] for i, x in a), c)
            fee += res*res/4
            for i, x in a:
                g[i] += res*x
        fees.append(fee)
        G.append(g)
    assert all(dot(weights, g) == 0 for g in zip(*G))
    return Fit(weights, V, tuple(fees), dot(weights, fees), H, G)


def simplex_proposal(current, bits):
    """A regularized Newton suggestion on the probability simplex.

    Follow feasible segments to the first zero weight and re-open
    a face if a missing coordinate has positive reduced gradient.
    No convergence property of this suggestion is used in verification.
    """
    w, G = current.weights, current.gradient
    delta = linear_solve(current.H, G)
    den, GG = integers(G)
    denom, DD = integers(delta)
    # Quantize the suggestion's Hessian before the active-face solves.
    # Entry errors below 1/scale cost at most len(w)/scale in norm.
    scale = 1 << bits
    B = [[(scale*sum(x*y for x, y in zip(g, d)))//(2*den*denom) for d in DD] for g in GG]
    for i in range(len(w)):
        B[i][i] += len(w)+1
    rhs = [(f*scale+dot(c, w))//1 for c, f in zip(B, current.fees)]
    face = list(range(len(w)))
    curr = list(w)
    for _ in range(4*len(w)**2):
        last, J = face[-1], face[:-1]
        b = [rhs[i]-rhs[last]-B[i][last]+B[last][last] for i in J]
        A = [[B[i][j]-B[i][last]-B[last][j]+B[last][last] for j in J] for i in J]
        v = [Q()] * len(w)
        if J:
            (solution,) = linear_solve(A, [b])
            for i, vi in zip(J, solution):
                v[i] = vi
        v[last] = 1-sum(v)
        limits = [(curr[i]/(curr[i]-v[i]), i) for i in face if v[i] < 0]
        if limits:
            step, bad = min(limits)
            curr = [a+step*(b-a) for a, b in zip(curr, v)]
            face.remove(bad)
            continue
        gradient = [y-dot(c, v) for y, c in zip(rhs, B)]
        enter = max(range(len(w)), key=gradient.__getitem__)
        if gradient[enter] <= gradient[last]:
            return tuple(v)
        assert enter not in face
        curr = v
        face.append(enter)
    return tuple(curr)


def rounded_mass(v, bits):
    scale = 1 << bits
    scaled = [x * scale for x in v]
    numer = [int(x) for x in scaled]
    order = sorted(range(len(v)), key=lambda i: numer[i]-scaled[i])
    for i in order[:scale-sum(numer)]:
        numer[i] += 1
    return tuple(Q(x, scale) for x in numer)


def proposals(current, bits):
    r = max(range(len(current.fees)), key=current.fees.__getitem__)
    vertex = tuple(Q(i == r) for i in range(len(current.fees)))
    for target, backtracks in [(simplex_proposal(current, bits), 12), (vertex, bits)]:
        for i in range(backtracks):
            jump = [a+(b-a)/(1 << i) for a, b in zip(current.weights, target)]
            w = rounded_mass(jump, bits)
            if w == current.weights:
                continue
            try:
                candidate = fit(w)
            except NonPositive:
                continue
            yield candidate


def solve(L, depth=8, *, accelerate=True):
    """Bracket the normalized value to within 2^(-depth-2)."""
    if L < 4 or depth < 0:
        raise ValueError("Require L >= 4 and depth >= 0")
    denom = 2*(L-3)
    initial = tuple(Q(2 if 0 < j < L-3 else 1, denom) for j in range(L-2))
    current = fit(initial)
    tolerance = Q(1, 1 << (depth+2))
    step = tolerance/(4096*L**5)
    gain = step*tolerance/2
    safe_steps = 0
    for j in range(1 + int(1/gain)):
        gap = max(current.fees)-current.minimum
        if gap <= tolerance:
            return current.certificate(j, safe_steps)
        nxt = None
        if accelerate:
            for candidate in proposals(current, depth+18+L.bit_length()):
                if max(candidate.fees)-candidate.minimum <= tolerance:
                    return candidate.certificate(j+1, safe_steps)
                if candidate.minimum >= current.minimum+gain:
                    nxt = candidate
                    break
        if nxt is None:
            r = max(range(len(current.fees)), key=current.fees.__getitem__)
            new_weight = tuple((1-step)*w+step*int(i == r)
                               for i, w in enumerate(current.weights))
            nxt = fit(new_weight)
            safe_steps += 1
        if nxt.minimum < current.minimum+gain or nxt.minimum > 1:
            raise ArithmeticError("The certified lower bound failed to advance")
        current = nxt
    raise ArithmeticError("The finite iteration bound was exceeded")
