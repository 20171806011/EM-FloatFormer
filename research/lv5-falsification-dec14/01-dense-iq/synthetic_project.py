"""Public synthetic RAW64 proxy, not G2, not a 116-slot production encoder.

Only the two literal byte interfaces are shared with the proposed real test.
No fitted state. Do not import this module in either query reader.
"""
import math
import sys

import numpy as np

BLOCK, N, K, W, TOTAL = 128, 8192, 769, 2560, 116
# Distinct normalized columns from a 2560-point DCT-II. Generated analytically.
_order = (13 + 811 * np.arange(307)) % W
assert len(set(map(int, _order))) == 307
_QT = np.cos((_order[:, None] * math.pi / W) * (np.arange(W)[None, :] + .5))
_QT *= np.sqrt(np.where(_order == 0, 1.0, 2.0) / W)[:, None]


def _read(data, size):
    if len(data) != 8 * size:
        raise ValueError("BAD_IQ_LENGTH")
    x = np.frombuffer(data, dtype="<c8").astype(np.complex128)
    if not np.isfinite(x).all():
        raise ValueError("NONFINITE_IQ")
    return x


def _psi(x, low, high, n):
    u = np.clip((x[:, None] - low) * n / (high - low) - np.arange(n), 0., 1.)
    return np.stack((np.sqrt(1 - u), np.sqrt(u)), axis=-1).reshape(len(x), 2*n) / math.sqrt(n)


def _bit(x):
    return np.stack((~x, x), axis=-1).astype(np.float64)


def _features(rows):
    """Float64 analogue of iq_frontend.py: full 128-sample rows, no clip_threshold."""
    mag = np.abs(rows)
    peak = mag.max(axis=1)
    a = np.where(peak > 0, peak, 1.)[:, None]
    u = (rows / np.where(mag > 0, mag, 1.)) * (np.arcsinh(32*mag/a) / math.asinh(32))
    v = np.concatenate((u.real, u.imag), axis=1) / 16
    lift = np.sqrt(np.maximum(0., 1. - (v*v).sum(axis=1, keepdims=True)))
    loga = np.where(peak > 0., np.log10(np.maximum(peak, 1e-30)), -12.)
    oob = (peak > 0.) & ((loga < -12.) | (loga > 6.))
    clip = ((mag >= .999999 * a) & (mag > 0)).sum(axis=1) >= 3
    f = np.concatenate((
        math.sqrt(.80) * np.concatenate((v, lift), axis=1),
        math.sqrt(.14) * _psi(loga, -12., 6., 18),
        math.sqrt(.02) * _bit(peak > 0),
        math.sqrt(.02) * _psi(np.ones(len(peak)), 0., 1., 4),
        math.sqrt(.01) * _bit(oob),
        math.sqrt(.01) * _bit(clip)), axis=1)
    if f.shape != (len(rows), 307) or np.max(np.abs((f*f).sum(axis=1) - 1)) > 1e-12:
        raise ValueError("RAW_FEATURE_NORM")
    return f


def _bf16(a):
    # Float64 -> float32 -> bf16 round-to-nearest ties-to-even, little endian.
    w = np.asarray(a, dtype="<f4").view("<u4")
    return ((w + 0x7fff + ((w >> 16) & 1)) >> 16).astype("<u2").tobytes()


def project_main(data: bytes) -> bytes:
    x = _read(data, N).reshape(-1, BLOCK)
    rows = _bf16(_features(x) @ _QT)
    return rows + bytes((TOTAL - 64)*2*W)  # deliberately inert, not computed full116!


def project_reference(data: bytes) -> bytes:
    x = _read(data, K)
    if x[0] == 0 or not np.array_equal(x[BLOCK:], x[:-BLOCK]):
        raise ValueError("REFERENCE_NOT_PERIODIC")
    # Exact gauge within the admitted BPSK family (no phase/scale fit).
    if not ((x == x[0]) | (x == -x[0])).all():
        raise ValueError("REFERENCE_NOT_GAUGE_BPSK")
    b = np.where(x[:BLOCK] == x[0], 1., -1.)
    shifts = np.arange(BLOCK)
    plus = b[(shifts[None, :] + shifts[:, None]) % BLOCK].astype(np.complex128)
    return _bf16(_features(np.concatenate((plus, -plus), axis=0)) @ _QT)


def main():
    if len(sys.argv) != 2 or sys.argv[1] not in ("main", "reference"):
        return 2
    n, func = (N, project_main) if sys.argv[1] == "main" else (K, project_reference)
    try:
        out = func(sys.stdin.buffer.read(8*n + 1))
        sys.stdout.buffer.write(out)
        sys.stdout.buffer.flush()
        return 0
    except ValueError:
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
