"""Exact CPU checks for the clean-bridge and high-price results of M6."""
from fractions import Fraction as F
from math import isqrt
from critical import verify as check_critical
from bridge import feasible_clock, histogram, levels_for, moves, replay


def enumerate_levels(n):
    """Exhaust simple paths and test the two combinatorial bounds in the lock theorem."""
    target = 1 << (n - 1)
    seen, counts = {0}, [0] * n
    direct = [1] + [2] * (n - 1)
    paths = shortest = 0
    # Independent directed rational enclosures for sqrt(n + h + 1/2).
    scale = 10**8
    lo = [isqrt((2*n + 2*h + 1) * scale**2 // 2) for h in range(n)]
    direct_upper = sum(c*(v+1) for c, v in zip(direct, lo))

    def visit(s):
        nonlocal paths, shortest
        if s == target:
            paths += 1
            length = sum(counts)
            q, rem = divmod(length - (2*n - 1), 2)
            assert q >= 0 and rem == 0
            peak = max(i + 1 for i, count in enumerate(counts) if count)
            assert peak >= n - q
            assert all(c >= full for c, full in zip(counts[:peak], direct))
            if q == 0:
                shortest += 1
                assert counts == direct
            else:
                assert sum(c*v for c, v in zip(counts, lo)) > direct_upper
            return
        for i in range(n):
            if i and not s & (1 << (i-1)):
                continue
            t = s ^ (1 << i)
            if t in seen:
                continue
            h = min(s.bit_count(), t.bit_count())
            counts[h] += 1
            seen.add(t)
            visit(t)
            seen.remove(t)
            counts[h] -= 1

    visit(0)
    assert shortest == 1
    return paths


def verify():
    cases = operations = 0
    for b in (2, 3, 4, 7):
        for n in range(1, 81):
            k = levels_for(n, b)
            counts = histogram(n, b, k)
            assert replay(n, moves(n, b, k)) == counts
            assert sum(counts) <= min(2**k*n, (2*b-1)**k)
            assert len(counts) <= 1+k*(b-1)
            cases += 1
            operations += sum(counts)
        # Polynomial coefficient pattern and first moment of full blocks.
        coeffs = [1]
        for k in range(6):
            counts = histogram(b**k, b, k)
            assert counts == tuple(coeffs)
            length = (2*b-1)**k
            assert sum(counts) == length
            assert len(counts) == 1+k*(b-1)
            assert F(sum(j*c for j, c in enumerate(counts)), length) == F(k*b*(b-1), 2*b-1)
            nxt = [0]*(len(coeffs)+b-1)
            for i, value in enumerate(coeffs):
                for j in range(b):
                    nxt[i+j] += value*(1 if j == 0 else 2)
            coeffs = nxt
    assert feasible_clock((1, 2), F(1)) == {"time": "1", "energy": "61/6"}
    assert feasible_clock((1,), F(2)) == {"time": "1 / sqrt(1/2)", "energy": "2 * sqrt(1/2)"}
    simple = [enumerate_levels(n) for n in range(1, 6)]
    assert simple == [1, 1, 2, 16, 6280]
    print(f"M6 OK: {cases} constructed paths, {operations} legal toggles; "
          f"24 full-block histograms; n=1..5 simple path counts {simple}")
    check_critical()
    for n, b in [(64, 2), (64, 4), (64, 8), (64, 64)]:
        counts = histogram(n, b, levels_for(n,b))
        print(f"  N={n}, b={b}, L={sum(counts)}, peak={len(counts)}, "
              f"uniform D=12 energy={feasible_clock(counts, F(12))['energy']}")


if __name__ == "__main__":
    verify()
