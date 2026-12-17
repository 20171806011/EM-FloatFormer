#!/usr/bin/env python3
"""Independent exact-grid replay of every full-subcube prefix charge on small profiles."""
from itertools import combinations_with_replacement, product


def replay(n, eta, B):
    T = eta + B
    profiles = drops = compatible_words = 0
    # Include all integer amplitudes 0..T+1, including the first strict threshold.
    for k in range(1, n + 1):
        for a in combinations_with_replacement(range(T + 2), k):
            q = max([0] + [j for j in range(1, k + 1)
                if a[j-1] <= T and (j == 1 or a[j-2] + a[j-1] <= 2*eta)])
            r = k - q
            if r:
                assert sum(a) > r*T
                drops += 1
            for s in product([-1, 1], repeat=q):
                z = -s[-1]*max(0, a[q-1]-eta) if q else 0
                assert abs(z) <= B and abs(z) <= eta
                assert all(abs(sa*aa+z) <= eta for sa, aa in zip(s, a[:q]))
                compatible_words += 1
            profiles += 1
    return profiles, drops, compatible_words


if __name__ == "__main__":
    print("n\teta\tB\tprofiles\tnonzero_drops\tcompatible_words")
    for n in range(1, 7):
        for eta in range(1, 6):
            for B in range(eta+1):
                if (n-1)*B <= eta:
                    print(n, eta, B, *replay(n, eta, B), sep="\t")

