"""Public model only. Exact integer elimination and unrestricted finite encoder/action scan."""
from collections import Counter
from fractions import Fraction as F
from itertools import product

BIT = (0, 1)
AGES = (0, 1, 2, 3, 6, 20)
MODES = ('N1', 'FRESH', 'REPLAY', 'DONOR', 'ZERO')
G, L = F(49, 512), F(11, 64)


def partitions(prefix=(0,)):
    # A canonical labelling for every partition of H,P. No label permutations.
    if len(prefix) == 4:
        yield prefix
    else:
        for j in range(max(prefix) + 2):
            yield from partitions(prefix + (j,))


def atoms(t):
    # Integer mass from the forward random experiment, not a Bayes shortcut.
    # Sum marginalizes the 2^t possible transition sequences by parity.
    even, odd = 1, 0
    for _ in range(t):
        even, odd = 7 * even + odd, 7 * odd + even
    assert even + odd == 8**t
    dist = Counter()
    for x, r0, z, d in product(BIT, repeat=4):
        for e0, ex, et, ez, ed in product(BIT, repeat=5):
            base = 15 ** (5 - sum((e0, ex, et, ez, ed)))
            for flip, mass in enumerate((even, odd)):
                if not mass:
                    continue
                r = r0 ^ flip
                h, p, pilot = r0 ^ e0, x ^ ex, r ^ et
                v = (z ^ ez, d ^ ed)
                dist[2*h+p, pilot, v[r], v[1-r], x, z] += base * mass
    assert sum(dist.values()) == 2**4 * 16**5 * 8**t
    return dist


def exposure(mode, m, pilot):
    # REPLAY emits a known function of the register (under P retention, P).
    # Neither a perfect register replay nor an erased symbol is an oracle for H.
    if mode == 'FRESH':
        return (pilot,)
    if mode == 'DONOR':
        return BIT
    if mode == 'REPLAY':
        return (m % 2,)
    return (0,)


def scan(dist, mode):
    # For each port policy sum BOTH terminal Bayes losses over observations,
    # independent of chosen decoder. Duplicated label/receipt states are allowed.
    # This relaxes intermediate/terminal storage, so attainment needs a witness.
    best, fixed, cnt = {}, {}, 0
    u = 1 if mode == 'N1' else 2
    denom = 2 * sum(dist.values()) * (2 if mode == 'DONOR' else 1)
    for partition in partitions():
        k = max(partition) + 1
        cells = [[[[0]*4 for _ in BIT] for _ in BIT] for _ in range(k*u)]
        for (old, pilot, v0, v1, x, z), w in dist.items():
            m = partition[old]
            for p in exposure(mode, m, pilot):
                for a, v in enumerate((v0, v1)):
                    row = cells[m*u+p][a][v]
                    row[x] += w
                    row[2+z] += w
        costs = [[sum(min(r[:2]) + min(r[2:]) for r in arm)
                  for arm in cell] for cell in cells]
        for action in product(BIT, repeat=k*u):
            cnt += 1
            e = sum(c[a] for c, a in zip(costs, action))
            best[k] = min(best.get(k, denom), e)
            if min(action) == max(action):
                fixed[k] = min(fixed.get(k, denom), e)
    assert cnt == (94 if mode == 'N1' else 756)
    return [F(min(d[j] for j in range(1,k+1)), denom)
            for d in (best, fixed) for k in range(1,5)], cnt


def attainable(dist, mode, k):
    # Legal candidate including posterior selection. Registers after control
    # and after data have exactly two bits apiece, not unconstrained traces.
    err = total = 0
    for (old, pilot, v0, v1, x, z), w in dist.items():
        m = {1: 0, 2: old % 2, 3: (0,1,0,2)[old], 4: old}[k]
        for b in exposure(mode, m, pilot):
            xhat = {1:0, 2:m, 3:int(m!=0), 4:m%2}[k]
            aold = {1:0, 2:0, 3:int(m==2), 4:m//2}[k]
            reg = 2*xhat + (b if mode == 'FRESH' else aold)
            end = 2*(reg//2) + (v0,v1)[reg%2]
            assert 0 <= reg < 4 and 0 <= end < 4
            err += w * ((end//2 != x)+(end%2 != z))
            total += w
    return F(err, 2*total)


def main():
    assert len(list(partitions())) == 15
    count = 0
    print('Exact forward law | all 15 label partitions | K=1,2,3,4 | risk, not success.')
    for t in AGES:
        d = atoms(t)
        c = G*F(3,4)**t
        no = [F(25,64), L, L-c/2, L-c]
        pilot = [F(25,64)-G, L-G, L-G, L-G]
        fixed = [F(25,64), L, L, L]
        for mode in MODES:
            ans, n = scan(d, mode)
            count += n
            ideal = pilot if mode == 'FRESH' else no
            assert ans == ideal + fixed, (t, mode, ans)
            assert ans[:4] == [attainable(d, mode, k) for k in range(1,5)]
        assert (no[3] <= F(1,8)) == (t <= 2)
        assert (no[2] <= F(1,8)) == (t == 0)
        print(f't={t:2d}','N1=REPLAY=DONOR=ZERO:', *no)
        print('    ', 'FRESH:', *pilot, 'fixed, all modes:', *fixed)
    print('PASS | %d partition/action cases (mode/age counted), %d attaining cells.'
          % (count, len(AGES)*len(MODES)*4))
    print('Rational forward enumeration; arbitrary terminal decisions relaxed, explicit four-state attainment.')


if __name__ == '__main__':
    main()
