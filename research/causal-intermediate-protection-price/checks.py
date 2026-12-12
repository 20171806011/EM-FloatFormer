"""Integer state checks; no external solver and no Lean output used."""
from collections import Counter
from functools import cache
from itertools import combinations, product
from math import comb
import json

if not __debug__:
    raise RuntimeError("Python assertions disabled")


def bit(i):
    return 1 << i


def dist(x, y):
    return (x ^ y).bit_count()


def harm(q, y):
    return (q & ~y).bit_count()


def one_hot(labels):
    return sum(bit(2*i + a) for i, a in enumerate(labels))


def end_word(s, key):
    return one_hot([int(i == key) for i in range(4) for _ in range(s)])


def witnesses(e, z):
    for k in range(e+1):
        for bad in combinations(range(2*e+1), k):
            w = tuple(z ^ (t in bad) for t in range(2*e+1))
            assert (sum(w) > e) == z
            yield w


def finite_cut():
    # Two independent necessary cuts for s=3, e=2.
    centers = [end_word(3, k) for k in range(4)]
    worst = [100]*13
    count = 0
    for w in range(5):
        for marked in combinations(range(24), w):
            q = sum(bit(i) for i in marked)
            allowance = max(harm(q, y) for y in centers)
            cost = 4 + max(dist(q, y) for y in centers)
            for h in range(allowance, 13):
                worst[h] = min(worst[h], cost)
            count += 1
    assert count == sum(comb(24, k) for k in range(5))
    assert worst[0] == 16 and all(x == 14 for x in worst[1:])
    # Every pair of distinct targets has 12 disagreeing physical bits.
    # The remaining bits coincide, so choosing them differently cannot help.
    residual = []
    pairs = list(combinations(centers, 2))
    tested = 0
    for y, z in pairs:
        where = [i for i in range(24) if (y ^ z) & bit(i)]
        assert len(where) == 12
        minimum = 100
        for bits in range(1 << len(where)):
            q = (y & z) | sum(bit(i) for j, i in enumerate(where) if bits & bit(j))
            minimum = min(minimum, max(dist(q, y), dist(q, z)))
            tested += 1
        residual.append(minimum)
    assert residual == [6] * 6
    return dict(early_boards=count, early_bounds=[worst[0], worst[1]],
                late_pairs=len(pairs), late_boards=tested, late_bound=9+min(residual))


def shortest(a, b, budget):
    # One physical bit flip per tick; give clears priority.
    out = [a]
    for work in (a & ~b, b & ~a):
        while work:
            q = work & -work
            out.append(out[-1] ^ q)
            work ^= q
    assert out[-1] == b and len(out)-1 <= budget
    out += [b]*(budget+1-len(out))
    return out


def path(s, e, h, inferred):
    x = inferred >> 1
    L = 2*e+1
    r = min(s, h, e//2)
    provisional = sum(bit(2*(i*s+j)) for i in range(4) for j in range(r))
    partial = provisional
    for i in range(4):
        if i >> 1 == x:
            continue
        for j in range(r, min(s, r+e+(i & 1))):
            partial |= bit(2*(i*s+j))
    dest = end_word(s, inferred)
    return (shortest(0, provisional, L-1) + shortest(provisional, partial, L)[1:] +
            shortest(partial, dest, dist(partial, dest))[1:])


def replay(s, e, h, key, w):
    L = 2*e+1
    inferred = 2*(sum(w[:L]) > e) + (sum(w[L:]) > e)
    trajectory = path(s, e, h, inferred)
    target = end_word(s, key)
    assert inferred == key
    assert trajectory[0] == 0 and trajectory[-1] == target
    assert all(dist(u, v) <= 1 for u, v in zip(trajectory, trajectory[1:]))
    assert all(harm(u, target) <= h for u in trajectory)
    assert all(u.bit_length() <= 8*s for u in trajectory)
    predicted = max(4*s+2*e-2*min(h, e//2), 2*s+4*e+1)
    assert len(trajectory) == predicted+1
    return trajectory


def noisy():
    out = {}
    for h in (0, 1):
        # Quotes of unseen tapes can never change a deployed prefix.
        policy = {}
        races = checks = 0
        for z in range(4):
            for a, b in product(witnesses(2, z >> 1), witnesses(2, z & 1)):
                w = a+b
                run = replay(3, 2, h, z, w)
                for t, q in enumerate(run):
                    visible = t, w[:t]
                    assert policy.setdefault(visible, q) == q
                    checks += 1
                races += 1
        assert races == 1024
        y = end_word(3, 0)
        example = path(3, 2, h, 0)
        if h:
            assert max(harm(x, y) for x in example) == 1
            assert example[9] & bit(0) and not example[10] & bit(0)
            assert not example[10] & bit(1) and example[11] & bit(1)
        out[h] = dict(tapes=races, checked_ages=checks,
                      distinct_observed_prefixes=len(policy), ticks=len(example)-1,
                      example_key00=[f"{v:06x}" for v in example])
    return out


def families():
    count = ticks = 0
    for e in range(9):
        for s in range(1, 13):
            for h in range(4*s+1):
                runs = []
                for z in range(4):
                    w = tuple(([1]*e+[0]*e+[z>>1])+([1]*e+[0]*e+[z&1]))
                    runs.append(replay(s, e, h, z, w))
                    ticks += len(runs[-1])
                # Same provisional paths and same paths after just the first block.
                for r in runs[1:]:
                    assert r[:2*e+1] == runs[0][:2*e+1]
                for i in (0, 2):
                    assert runs[i][:4*e+2] == runs[i+1][:4*e+2]
                count += 1
    return dict(parameter_triples=count, trajectories=4*count, prefix_tests=ticks)


def unrestricted_game(e, targets, allowance):
    """Independent minimax recursion for two raw bits and two rules."""
    width = 4
    moves = [[q] + [q ^ bit(i) for i in range(width)] for q in range(bit(width))]
    impossible = 10**4

    @cache
    def feasible(hist):
        return tuple(x for x in range(4) if all(
            hist[i][1-((x >> i) & 1)] <= e for i in (0, 1)))

    @cache
    def value(hist, q):
        worlds = feasible(hist)
        assert worlds
        if any(harm(q, targets[x]) > allowance for x in worlds):
            return impossible
        distinct = {targets[x] for x in worlds}
        if len(distinct) == 1:
            # Subsequent clears then additions can touch one bit per tick.
            return dist(q, targets[worlds[0]])
        answer = impossible
        for i in (0, 1):
            if max(hist[i]) > e:
                continue
            worst = 0
            for response in (0, 1):
                n = list(hist[i])
                n[response] += 1
                nxt = hist[:i] + (tuple(n),) + hist[i+1:]
                assert feasible(nxt)
                worst = max(worst, min(value(nxt, v) for v in moves[q]))
            # Skipping a read cannot beat reading an unresolved address
            # and being allowed to ignore its response.
            answer = min(answer, 1 + worst)
        return answer

    result = value(((0, 0), (0, 0)), 0)
    visits = value.cache_info().currsize
    assert result < impossible
    feasible.cache_clear()
    value.cache_clear()
    return result, visits


def affine_checks():
    cases = states = 0
    duration = Counter()
    for intercept, first, second in product(range(4), repeat=3):
        # Every map from two bits to two bits with an affine offset.
        matrix = [intercept ^ (first if x & 1 else 0) ^ (second if x & 2 else 0)
                  for x in range(4)]
        targets = [one_hot([(m >> j) & 1 for j in (0, 1)]) for m in matrix]
        for e in (0, 1, 2):
            strict, a = unrestricted_game(e, targets, 0)
            endpoint, b = unrestricted_game(e, targets, 2)
            assert strict == endpoint
            cases += 1
            states += a + b
            duration[strict] += 1
    return dict(map_noise_pairs=cases, minimax_states=states, counts_by_ticks=dict(duration))


if __name__ == "__main__":
    print(json.dumps(dict(cuts=finite_cut(), twelve=noisy(), broader=families(),
                          affine=affine_checks()), sort_keys=True, indent=2))
