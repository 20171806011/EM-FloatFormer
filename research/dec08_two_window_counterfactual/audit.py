"""Synthetic input-intervention audit, standard library only."""
import itertools
import json
import random

BITS = tuple(itertools.product((0, 1), repeat=2))
IQ = ((1, 0), (0, 1), (-1, 0), (0, -1))


def tone(length, sign, phase, gain):
    return tuple(tuple(gain * c for c in IQ[(phase + sign * n) % 4])
                 for n in range(length))


def signed_score(x):
    return sum(a * d - b * c for (a, b), (c, d) in zip(x, x[1:]))


def magnitude(x):
    return tuple(a * a + b * b for a, b in x)


def build(seed):
    rng = random.Random(seed)
    starts = (rng.randrange(3, 23), rng.randrange(79, 99))
    pos = tuple((a, a + 16) for a in starts)
    phases = [rng.randrange(4) for _ in pos]
    gains = [rng.randrange(1, 13) for _ in pos]
    base = tuple(rng.choice(IQ) for _ in range(128))
    metadata = rng.choice(BITS)  # Deliberately leak both original answers.
    sham_range = (55, 63)

    def render(y, sham=False):
        x = list(base)
        for k, (a, b) in enumerate(pos):
            x[a:b] = tone(b - a, 2 * y[k] - 1,
                          phases[k] + (1 if sham else 0), gains[k])
        if sham:
            x[55:63] = [(-q, i) for i, q in x[55:63]]
        return tuple(x)

    return pos, metadata, sham_range, render


def audit(n):
    totals = {name: dict(factual=0, joint=0, strict_edges=0, scoped_edges=0,
                        sham_stable=0, sham_correct=0)
              for name in ('physical', 'proxy', 'first_only')}
    for seed in range(n):
        pos, meta, sham_range, render = build(seed)
        waves = {y: render(y) for y in BITS}
        shams = {y: render(y, True) for y in BITS}
        assert all(magnitude(x) == magnitude(waves[meta])
                   for x in (*waves.values(), *shams.values()))
        for y in BITS:
            for k, (a, b) in enumerate(pos):
                z = tuple((1 - y[i]) if i == k else y[i] for i in range(2))
                changed = {j for j, (p, q) in enumerate(zip(waves[y], waves[z]))
                           if p != q}
                assert changed and changed <= set(range(a, b))
            permitted = {j for a, b in (*pos, sham_range) for j in range(a, b)}
            assert all(j in permitted for j, (p, q) in
                       enumerate(zip(waves[y], shams[y])) if p != q)
        for name, row in totals.items():
            def reader(x):
                bit = tuple(int(signed_score(x[a:b]) > 0) for a, b in pos)
                if name == 'proxy':
                    return meta
                if name == 'first_only':
                    return (bit[0], meta[1])
                return bit

            outcomes = {y: reader(x) for y, x in waves.items()}
            row['factual'] += outcomes[meta] == meta
            for y, before in outcomes.items():
                sh = reader(shams[y])
                row['joint'] += before == y
                row['sham_stable'] += before == sh
                row['sham_correct'] += before == y == sh
                for k in range(2):
                    z = tuple((1 - y[i]) if i == k else y[i] for i in range(2))
                    after = outcomes[z]
                    row['strict_edges'] += before == y and after == z
                    row['scoped_edges'] += before[k] != after[k] and before[1-k] == after[1-k]
    return dict(blocks=n, worlds=4*n, directed_edges=8*n, readers=totals)


if __name__ == '__main__':
    print(json.dumps(audit(64), indent=2, sort_keys=True))
