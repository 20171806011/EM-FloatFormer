"""Exact finite checks for terminal versus shared initialization kernels."""
from fractions import Fraction as F
from collections import defaultdict
import json

NOISE = F(1, 8)
TARGET = F(3, 16)


def step(x, mod, dim):
    carry = x & (1 << (dim-1))
    return (x << 1) ^ (mod if carry else 0)


def primitive(dim):
    m = 1 << dim
    for mod in range(m+1, 2*m, 2):
        x, seen = 1, set()
        while x not in seen:
            seen.add(x)
            x = step(x, mod, dim)
        if x == 1 and len(seen) == m-1:
            return mod
    raise AssertionError(dim)


def masks(dim, mod):
    m = 1 << dim
    images = [1 << j for j in range(dim)]
    rows = []
    for _ in range(m-1):
        rows.append(sum(((x & 1) << j) for j, x in enumerate(images)))
        images = [step(x, mod, dim) for x in images]
    assert rows[0] == 1 and set(rows) == set(range(1, m))
    assert len(rows) == len(set(rows))
    assert images == [1 << j for j in range(dim)]
    return rows


def char(x, u):
    return 1-2*((x & u).bit_count() & 1)


def prefix_trace(dim, mod, rows):
    m, L = 1 << dim, len(rows)
    # Direct stationary finite transition matrix and positive old kernel.
    eps = F(1, 8*m)
    mix = (1-NOISE)
    step_table = [step(x, mod, dim) for x in range(m)]
    assert set(step_table) == set(range(m))
    kernel = [[(1-eps)*int(step_table[x] == z) + eps/m for z in range(m)]
              for x in range(m)]
    assert all(sum(row) == 1 for row in kernel)
    assert all(sum(col) == 1 for col in zip(*kernel))
    assert min(map(min, kernel)) > 0
    posterior_checks = risks = oracle_states = 0
    for y in range(m):
        dist = [mix*int(y == x) + NOISE/m for x in range(m)]
        state, rho = y, mix
        for u in rows:
            assert sum(dist) == 1 and min(dist) > 0
            assert dist == [rho*int(x == state) + (1-rho)/m for x in range(m)]
            s = sum(p*char(x, 1) for x, p in enumerate(dist))
            assert s == rho*char(y, u)
            guess_known_horizon = char(y, u)
            guess_autonomous = char(state, 1)
            assert guess_known_horizon == guess_autonomous
            error = sum(p for x, p in enumerate(dist) if char(x,1) != guess_autonomous)
            assert error == (1-rho)/2 <= TARGET
            risks += 1
            oracle_states += 1
            for x in range(m):
                assert dist[x] >= (1-rho)/m
                posterior_checks += 1
            dist = [sum(dist[x]*kernel[x][z] for x in range(m)) for z in range(m)]
            rho *= 1-eps
            state = step_table[state]
        assert state == y
    return dict(posterior_cells=posterior_checks, conditional_oracle_checks=risks,
                one_controller_state_checks=oracle_states)


def partitions(n):
    """One per unlabeled partition of the n possible old beacons."""
    def rec(cells, i):
        if i == n:
            yield tuple(cells)
            return
        for j in range(len(cells)):
            cells[j] ^= 1 << i
            yield from rec(cells, i+1)
            cells[j] ^= 1 << i
        cells.append(1 << i)
        yield from rec(cells, i+1)
        cells.pop()
    yield from rec([], 0)


def envelope_over_relaxed_decoders():
    # At time t decoder may know t for free. Optimize average risk over
    # arbitrary common initial labeling. Convexity extends the enumeration
    # to stochastic encoders: each is a mixture of deterministic encodings.
    d = 3
    m, L = 1 << d, (1 << d)-1
    rows = masks(d, primitive(d))
    r = [(1-NOISE)*(1-F(1, 8*m))**t for t in range(L)]
    scores = [[sum(((cube >> y) & 1)*char(y, u) for y in range(m)) for u in rows]
              for cube in range(1 << m)]
    counts = defaultdict(int)
    high = defaultdict(lambda: F(-1))
    max_weighted = defaultdict(lambda: F(-1))
    tests = 0
    for cells in partitions(m):
        M = len(cells)
        coeffs = [sum(abs(scores[c][j]) for c in cells) for j in range(L)]
        score = F(sum(coeffs), m*L)
        raw = sum(r[j]*coeffs[j] for j in range(L))/(m*L)
        assert score**2 <= F(M-1, L)
        assert raw**2 <= (1-NOISE)**2 * F(M-1, L)
        energy = sum(v*v for c in cells for v in scores[c])
        assert F(energy, m*m) <= 1 - F(1, M)
        assert energy == m*m - sum(c.bit_count()**2 for c in cells)
        counts[M] += 1
        high[M] = max(high[M], score)
        max_weighted[M] = max(max_weighted[M], raw)
        tests += 1
    assert tests == 4140  # Bell(8)
    out = []
    for M in range(1, m+1):
        risk = (1-max_weighted[M])/2
        if M <= m//2:
            assert risk > TARGET
        if M == m:
            assert risk == (1-sum(r)/L)/2 <= TARGET
        out.append(dict(labels=M, partitions=counts[M], best_relaxed_avg_gain=str(high[M]),
                        best_relaxed_noisy_stop_error=str(risk)))
    return out, tests


def large_constants():
    out = []
    for d in range(2, 13):
        m, L = 2**d, 2**d-1
        mod = primitive(d)
        rows = masks(d, mod)
        assert all(sum(char(x,t) for x in range(m)) == 0
                   for t in rows[:min(6,L)])
        # 49/64 <= rho_t, t in the entire horizon set.
        alpha = 1-F(1,8*m)
        rho_floor = 49*F(1,64)
        assert (1-NOISE)*alpha**(L-1) >= rho_floor
        assert (1-rho_floor)/2 == F(15,128) < TARGET
        threshold = 1+F(25*L,49)
        labels_floor = -(-threshold.numerator//threshold.denominator)
        assert labels_floor > m//2
        assert (labels_floor-1).bit_length() == d
        out.append(dict(d=d, mod=hex(mod), dual_cycle=L, announced_bits=1,
                        uniform_bits=d, surprise_stop_bits=d,
                        labels_floor=labels_floor, labels_construction=m))
    return out


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without optimization.")
    finite = {d: prefix_trace(d, primitive(d), masks(d, primitive(d))) for d in (2,3,4)}
    env, n = envelope_over_relaxed_decoders()
    print(json.dumps(dict(target=str(TARGET), old_contamination=str(NOISE),
                          exact_uniform_cycle=large_constants(), finite_law=finite,
                          relaxed_d3_partition_count=n, relaxed_d3=env), indent=2, sort_keys=True))
