"""Exact physical-mask checks. Standard library only; no Lean output as input."""
from functools import cache
from itertools import combinations, product
from math import comb
import json


def choose_volume(H, s, q):
    n = min(q, H)
    return sum(comb(n, j) for j in range(max(0, n - H + s), min(n, s) + 1))


def reader(H):
    """State bit B means physical pattern B is still possible."""
    full = (1 << H) - 1
    yes = [sum(1 << B for B in range(1 << H) if B >> j & 1) for j in range(H)]

    @cache
    def best(state, q):
        if not state:
            return 0
        if not q or state.bit_count() == 1:
            return 1
        answer = 1
        for column in yes:
            A = state & column
            if A and A != state:
                answer = max(answer, best(A, q - 1) + best(state ^ A, q - 1))
        return answer

    def fixed(boards):
        levels = [0] * (H + 1)
        for mask in range(full + 1):
            n = mask.bit_count()
            levels[n] = max(levels[n], len({B & mask for B in boards}))
        return levels

    return best, fixed


def audit_gate(H, x, j, cut, recomputed, s):
    assert j == x and cut.bit_count() == s
    for b in range(2):
        report = b if j == x else 0
        assert report == b
        cleanup = ((1 << H) - 1) ^ recomputed[j]
        assert not cut & cleanup and cleanup.bit_count() == H - s
        assert cut | cleanup == (1 << H) - 1


def slices():
    params = states = fixed_masks = names = candidates = 0
    for H in range(10):
        best, fixed = reader(H)
        for s in range(H + 1):
            boards = [B for B in range(1 << H) if B.bit_count() == s]
            state = sum(1 << B for B in boards)
            levels = fixed(boards)
            fixed_masks += 1 << H
            for q in range(H + 2):
                params += 1
                cap = choose_volume(H, s, q)
                n = min(q, H)
                assert best(state, q) == cap == max(levels[:n + 1])
                # Build on the first n lamps; fill only the suffix.
                padded = []
                for answer in range(1 << n):
                    need = s - answer.bit_count()
                    if 0 <= need <= H - n:
                        padded.append(answer | (((1 << need) - 1) << n))
                assert len(padded) == cap
                for M in (1, 2, 3):
                    decoder = {}
                    recomputed = {}
                    for m, B in product(range(M), padded):
                        i = len(recomputed)
                        recomputed[i] = B
                        key = (m, B & ((1 << n) - 1))
                        assert key not in decoder
                        decoder[key] = i
                    assert len(decoder) == M * cap
                    for i, B in recomputed.items():
                        m = i // cap
                        j = decoder[m, B & ((1 << n) - 1)]
                        audit_gate(H, i, j, B, recomputed, s)
                        names += 1
                    candidates += 1
        states += best.cache_info().currsize
    return dict(H_max=9, parameters=params, distinct_recursive_states=states,
                coordinate_subsets=fixed_masks, label_cases=candidates,
                packed_names=names, full_worlds=2 * names)


def serial_search(H):
    """Enumerate all possible *unlabelled* board families up to depth three.

    No persistent private state. Every parent has two fresh, different children.
    An action pair is common to all parents at its leaf. Unordered pairs suffice:
    either child order merely relabels future prefixes. Repeated/constant probes
    can be suppressed, since there is no cost feedback or mandatory read.
    """
    full = (1 << H) - 1
    best, fixed = reader(H)

    @cache
    def transitions(boards, depth):
        out = set()
        spare = full
        for B in boards:
            spare &= ~B
        for a, b in combinations((1 << j for j in range(H) if spare >> j & 1), 2):
            child = frozenset(B | m for B in boards for m in (a, b))
            if len(child) == 2 * len(boards):
                out.add(child)
        if depth:
            for j in range(H):
                yes = frozenset(B for B in boards if B >> j & 1)
                if not yes or yes == boards:
                    continue
                for A in transitions(yes, depth - 1):
                    for B in transitions(boards - yes, depth - 1):
                        if A.isdisjoint(B):
                            out.add(A | B)
        return out

    @cache
    def reachable(k, W):
        if k == 0:
            return {frozenset({0})}
        out = set()
        for d in range(W + 1):
            for prior in reachable(k - 1, W - d):
                out.update(transitions(prior, d))
        return out

    @cache
    def depths(boards):
        n = len(boards)
        state = sum(1 << B for B in boards)
        adaptive = next(q for q in range(H + 1) if best(state, q) == n)
        preselected = fixed(boards).index(n)
        return adaptive, preselected

    rows = []
    inspected = 0
    for k in range(min(H, 3) + 1):
        for W in range(3):
            # For total W<=2 this covers even nonuniform path costs:
            # each nonleaf tick costs >=1 on EVERY path, so either one
            # active root of depth <=2, or two of depth exactly one.
            terminal = reachable(k, W)
            opt = [min((depths(S)[i] for S in terminal), default=None) for i in (0, 1)]
            expected = k if H >= 2 * k else 4 if (H, k, W) == (5, 3, 2) else None
            assert opt == [expected] * 2, (H, k, W, opt)
            assert all(len(S) == 2 ** k and all(B.bit_count() == k for B in S) for S in terminal)
            inspected += len(terminal)
            rows.append(dict(H=H, k=k, W=W, reachable_families=len(terminal),
                             adaptive_q=opt[0], fixed_q=opt[1]))
    return rows, inspected, transitions.cache_info().currsize, depths.cache_info().currsize


def serial():
    params = families = cells = terminal = 0
    sample = []
    for H in range(6):
        rows, count, n, m = serial_search(H)
        sample.extend(r for r in rows if r["k"] == 3)
        params += len(rows)
        families += count
        cells += n
        terminal += m
    return dict(H_max=5, k_max=3, W_max=2, parameters=params,
                family_occurrences=families, distinct_terminal_families=terminal,
                transition_states=cells, k3_rows=sample)


# A causal implementation, independent of the enumeration above.
def control(t, groups, peek, receive):
    if t >= 3 * groups:
        return 5 * groups + 2 * (t - 3 * groups) + receive()
    group, slot = divmod(t, 3)
    origin = group * 5
    if slot < 2:
        return origin + slot * 2 + receive()
    a = peek(origin + 1)
    b = peek(origin + 3)
    c = receive()
    return origin + ((1, 2, 3, 0)[a * 2 + b] if c else 4)


def route(groups, pairs, peek):
    result = 0
    for g in range(groups):
        a, b, c, d = (peek(5 * g + j) for j in range(4))
        # Logic instead of a list of generated addresses.
        digit0 = int(not a or (b and d))
        digit1 = int(d and (a or not c))
        digit2 = (a + b + c + d) - 2
        assert digit2 in (0, 1)
        result = (result << 3) | (digit0 << 2) | (digit1 << 1) | digit2
    for i in range(pairs):
        result = (result << 1) | peek(5 * groups + 2 * i + 1)
    return result


def block_runs(cases):
    summary = []
    for groups, pairs in cases:
        H, k = 5 * groups + 2 * pairs, 3 * groups + pairs
        cuts = {}
        for x in range(1 << k):
            B, used = 0, []
            for t in range(k):
                reads = []
                def peek(j):
                    assert 0 <= j < H and not reads
                    used.append((t, j))
                    return B >> j & 1
                def receive():
                    assert not reads
                    reads.append(t)
                    return x >> (k - 1 - t) & 1
                lamp = control(t, groups, peek, receive)
                assert reads == [t] and 0 <= lamp < H and not B >> lamp & 1
                B |= 1 << lamp
            assert used == [(3 * g + 2, 5 * g + a) for g in range(groups) for a in (1, 3)]
            cuts[x] = B
        assert len(set(cuts.values())) == 1 << k
        for x, B in cuts.items():
            probes = []
            def query(j):
                probes.append(j)
                return B >> j & 1
            j = route(groups, pairs, query)
            assert probes == ([5 * g + a for g in range(groups) for a in range(4)]
                              + [5 * groups + 2 * i + 1 for i in range(pairs)])
            audit_gate(H, x, j, B, cuts, k)
        item = dict(k=k, H=H, W=groups * 2, q=groups * 4 + pairs, names=len(cuts),
                    full_worlds=2 * len(cuts))
        if groups == 1 and not pairs:
            item["cuts"] = {format(x, '03b'): [j for j in range(H) if B >> j & 1]
                            for x, B in cuts.items()}
        summary.append(item)
    return summary


def shadow():
    k, H = 13, 18
    slots = [sum(1 << j for j in C) for C in combinations(range(H), k)]
    assert len(slots) == 8568
    codes = dict(enumerate(slots[:1 << k]))
    decoder = {B: x for x, B in codes.items()}
    for x, B in codes.items():
        audit_gate(H, x, decoder[B], B, codes, k)
    possible = [sum(bool(B & (1 << i | 1 << j)) for B in slots)
                for i in range(H) for j in range(i, H)]
    assert max(possible) == 8008 < len(codes)
    first = []
    for n in range(1, 101):
        m = next(h for h in range(n, 2 * n + 1) if comb(h, n) >= 1 << n)
        if comb(m, n) - comb(m - 2, n) < 1 << n:
            first.append([n, m])
    assert first[0] == [k, H]
    return dict(H=H, k=k, full_names=len(codes), full_worlds=2 * len(codes),
                full_layer=len(slots), first_pairs_tested=len(possible),
                largest_serial_outer_bound=max(possible),
                excluded_at_minimum_H_for_k_1_through_100=first)


def main():
    if not __debug__:
        raise RuntimeError('Assertions disabled.')
    print(json.dumps(dict(slice=slices(), serial=serial(),
                          blocks=block_runs((g, 0) for g in range(1, 6)),
                          one_short=block_runs((1, m) for m in range(1, 13)),
                          shadow=shadow()), indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
