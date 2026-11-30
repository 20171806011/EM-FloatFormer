"""Exact small-panel controls with full query access (NumPy, Python 3.10+)."""
from itertools import product

import numpy as np


def route(x, word):
    basis = np.eye(2 * len(x))
    state = np.zeros(len(basis))
    for j, value in enumerate(x):
        key = (basis[2*j] - 2*basis[2*j+1]) / np.sqrt(5)
        state = state + (np.sqrt(5)*value - state @ key)*key
    for j, code in enumerate(word):
        a, c = basis[2*j+1], basis[2*j]
        b = (c - a) / np.sqrt(2)
        for key in {1: (a, b), -1: (b, a), 0: (a, c)}[code]:
            state -= (state @ key)*key
    return 2 * state[::2].sum()


def best_decoder(x, message):
    # For each address, the optimal terminal sign is its cell majority.
    correct = 0
    for bit in (0, 1):
        cell = x[message == bit]
        positive = (cell > 0).sum(axis=0)
        correct += int(np.maximum(positive, len(cell)-positive).sum())
    return correct


def width_panel():
    x = np.array(list(product((-1, 1), repeat=3)))
    words = list(product((-1, 0, 1), repeat=3))
    err = max(abs(route(row, w) - row @ w) for row in x for w in words)
    opt = max(best_decoder(x, np.array(code))
              for code in product((0, 1), repeat=len(x)))
    assert err < 1e-12 and opt == best_decoder(x, x.sum(axis=1) > 0) == 18
    print(f"Full query: 216 signed sums, max error {err:.4g}; "
          f"singleton scores: streaming 24/24, optimal one-bit {opt}/24, full cache 24/24")


def depth_panel(n):
    # Directly apply the four key-dependent factors per question bit.
    # Each row of state represents an independent word on the full query grid.
    a = 2**(-1/(2*n))
    cosine = np.sqrt(2*a)/(1+a)
    sine = np.sqrt(1-cosine**2)
    e, f = np.eye(2)
    j, p = np.array([cosine, sine]), np.array([-sine, cosine])
    words = np.array(list(product((0, 1), repeat=n)), dtype=int)
    state = np.zeros((len(words), 2))
    state[:, 0] = 1
    packed = np.zeros(len(words))
    for bits in words.T:
        packed = (packed + bits)/2
        for key0, key1 in zip((e, f, j, p), (e, j, e, j)):
            keys = np.where(bits[:, None] == 0, key0, key1)
            state -= (1+a)*np.sum(state*keys, axis=1)[:, None]*keys
    target = 1 - 2*(words.sum(axis=1) % 2)
    error = float(np.max(abs(state[:, 0] - 0.5*target)))
    sorted_target = target[np.argsort(packed)]
    assert error < 1e-12 and len(np.unique(packed)) == 2**n
    assert np.all(sorted_target[::2] == -sorted_target[1::2])
    print(f"Packed full query: n={n}, all {len(words)} words, "
          f"max logit error {error:.4g}, forced disjoint sign changes {2**(n-1)}")


if __name__ == "__main__":
    width_panel()
    for n in (3, 8, 14):
        depth_panel(n)
