"""Blind-facing public arithmetic reader. No encoder state or capture I/Q.

Wire: one literal little-endian BF16[116,2560] packet, then READY/LF.
Up to 12 late literal BF16[256,2560] banks -> one compact JSON/LF per bank.
Run through sealed.py for OS-level capability restrictions; not a sandbox alone.
"""
import json
import sys

import numpy as np

N, B, P, W = 8192, 128, 769, 2560
PACKET_B, BANK_B = 116*W*2, 256*W*2
_START = np.arange(N - P + 1)
_SHIFT = (-_START) % B
# One at most adjacent row on each side. Zero-pad outside the capture.
_INDEX = (_START // B)[:, None] + np.arange(-1, 8)[None, :]
_TARGET = np.clip(np.minimum((_INDEX+1)*B, (_START+P)[:, None])
                  - np.maximum(_INDEX*B, _START[:, None]), 0, B) / B
_TARGET_NORM = (_TARGET*_TARGET).sum(axis=1)


class Reject(ValueError):
    pass


def _read(data, n, keep):
    if len(data) != n:
        raise Reject("BAD_WIRE_LENGTH")
    w = np.frombuffer(data, dtype="<u2")
    if ((w & 0x7f80) == 0x7f80).any():
        raise Reject("NONFINITE_BF16")
    return (w[:W*keep].astype("<u4") << 16).view("<f4").reshape(keep, W).astype(np.float64)


def decode_scene(data):
    return _read(data, PACKET_B, 64)


def _estimate_stop(z, s):
    # Independent of the 769 formula *after* the main start/phase/sign is fixed.
    # Minimize row-wise least squares over every integer end in (s,N].
    j = np.arange(64)
    f = np.clip((j+1)*B - s, 0, B) / B
    prefix = np.empty(65)
    prefix[0] = 0.
    np.cumsum(2*z*f-f*f, out=prefix[1:])
    end = np.arange(s+1, N+1)
    last = (end-1)//B
    a = (end - np.maximum(last*B, s)) / B
    gain = prefix[last] + 2*z[last]*a - a*a
    return int(end[np.argmax(gain)])


def decode_ref(data, scene):
    b = _read(data, BANK_B, 256)
    diff = b[:128] - b[128:]
    n2 = (diff*diff).sum(axis=1)
    if not (n2 > 0).all():
        raise Reject("EMPTY_SIGN_CONTRAST")
    # A signed projection, not raw recovery. Absolute gain and orthogonal
    # position-independent mixing cancel for an exact shared isometry.
    contrast = (diff @ scene.T) * (2/n2)[:, None]
    pad = np.zeros((128, 66))
    pad[:, 1:65] = contrast
    y = pad[_SHIFT[:, None], _INDEX + 1]
    dot = (y*_TARGET).sum(axis=1)
    denom = (y*y).sum(axis=1) + _TARGET_NORM
    loss = np.maximum(0., 2 - 4*np.abs(dot)/denom)
    s = int(np.argmin(loss))
    err = float(loss[s])
    delta = np.abs(_START-s)
    other = float(loss[delta >= P].min()) - err
    phase = float(loss[(delta > 0) & (delta < P)].min()) - err
    if err > .20 or other < .25:
        return dict(status="UNKNOWN", reason="EVENT_MATCH_MARGIN")
    if phase < .10:
        return dict(status="UNKNOWN", reason="SHIFT_MATCH_MARGIN")
    z = contrast[_SHIFT[s]] * (1. if dot[s] >= 0 else -1.)
    stop = _estimate_stop(z, s)
    e = s + P
    return dict(status="ANSWERED", sample=[s,e], grid=[B*(s//B),B*((e+B-1)//B)],
                score=err, event_gap=other, shift_gap=phase, measured_stop=stop)


def main():
    try:
        scene = decode_scene(sys.stdin.buffer.read(PACKET_B))
        print("READY", flush=True)
        seen = 0
        while True:
            bank = sys.stdin.buffer.read(BANK_B)
            if not bank:
                return 0
            if seen >= 12:
                raise Reject("TOO_MANY_REFERENCES")
            print(json.dumps(decode_ref(bank, scene), sort_keys=True,
                             separators=(",", ":"), allow_nan=False), flush=True)
            seen += 1
    except (ValueError, OverflowError, TypeError) as exc:
        why = str(exc) if type(exc) is Reject else "WIRE_ERROR"
        print(json.dumps(dict(status="REJECTED",reason=why), sort_keys=True,
                         separators=(",", ":")), flush=True)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
