"""Exhaust the minimal finite alphabet channel code. Requires NumPy."""
import argparse
import json
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path

import numpy as np

from verify_physics import circular_propagate


N_BINS = 8
ACTIVE = 2
ALPHABET = np.array([1, -1, 1j, -1j], dtype=complex)
SUPPORTS = tuple(combinations(range(N_BINS), ACTIVE))
N_SYMBOLS = len(ALPHABET)
N_STATES = len(SUPPORTS) * N_SYMBOLS**ACTIVE
N_BITS = (N_STATES - 1).bit_length()


def write_index(p, y):
    """Noiseless full-band public pilot, with known discrete coefficient family."""
    estimate = np.fft.fft(y) / np.fft.fft(p)
    support = tuple(sorted(np.argsort(np.abs(estimate))[-ACTIVE:].tolist()))
    digits = np.argmin(abs(estimate[list(support), None] - ALPHABET), axis=1)
    index = SUPPORTS.index(support)
    for digit in digits:
        index = index * N_SYMBOLS + int(digit)
    return index.to_bytes((N_BITS + 7) // 8, byteorder="big")


def read_weights(blob):
    index = int.from_bytes(blob, byteorder="big")
    if index >= N_STATES or len(blob) != (N_BITS + 7) // 8:
        raise ValueError("Invalid codeword")
    digits = [0] * ACTIVE
    for k in reversed(range(ACTIVE)):
        index, digits[k] = divmod(index, N_SYMBOLS)
    weights = np.zeros(N_BINS, dtype=complex)
    weights[list(SUPPORTS[index])] = ALPHABET[digits]
    return weights


def scalar_minimax_check():
    # Check extrema of the finite write cells in exact rational arithmetic.
    # For a<1, the two endpoint cells also cover the saturated exterior.
    checked = 0
    for bits in (0, 1, 3, 8):
        messages = 2**bits
        for width in (Fraction(0), Fraction(1, 8), Fraction(1, 2), Fraction(7, 8)):
            left, right = -1 + width, 1 - width
            step = (right - left) / messages
            radius = width + (1 - width) / messages
            worst = Fraction(0)
            for cell in range(messages):
                lo, hi = left + cell * step, left + (cell + 1) * step
                center = (lo + hi) / 2
                worst = max(worst, center - (lo - width), (hi + width) - center)
                checked += 1
            assert worst == radius
            assert messages * (radius - width) == 1 - width
    return {"rational_cell_extrema_checked": checked,
            "three_bits_noise_one_eighth_exact_radius": str(Fraction(1, 8) + Fraction(7, 64))}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    rng = np.random.default_rng(815)
    pilot = np.fft.ifft(np.exp(2j * np.pi * rng.random(N_BINS)))
    dense = rng.normal(size=(16, N_BINS)) + 1j * rng.normal(size=(16, N_BINS))
    probes = np.vstack((np.eye(N_BINS), dense / np.linalg.norm(dense, axis=1)[:, None]))
    probe_iq = np.fft.ifft(probes, axis=1)
    words = set()
    max_error = 0.0
    for support in SUPPORTS:
        for values in product(ALPHABET, repeat=ACTIVE):
            physical = np.zeros(N_BINS, dtype=complex)
            physical[list(support)] = values
            impulse = np.fft.ifft(physical)
            received = circular_propagate(impulse, pilot)
            word = write_index(pilot, received)
            assert word not in words
            words.add(word)
            predicted = read_weights(word) * probes
            target = np.fft.fft(circular_propagate(impulse, probe_iq), axis=1)
            max_error = max(max_error, float(np.linalg.norm(predicted - target, axis=1).max()))
    assert len(words) == N_STATES == 448 and N_BITS == 9
    assert max_error < 1e-12
    result = {"bins": N_BINS, "active": ACTIVE, "nonzero_symbols": N_SYMBOLS,
              "distinct_messages": len(words), "logical_bits": N_BITS,
              "byte_aligned_bytes": len(word), "queries_per_state": len(probes),
              "cases": len(words) * len(probes), "max_spectral_l2_error": max_error,
              "scalar_minimax": scalar_minimax_check()}
    output = json.dumps(result, indent=2, allow_nan=False)
    if args.output:
        args.output.write_text(output + "\n", encoding="utf-8")
    print(output)


if __name__ == "__main__":
    main()
