"""Public synthetic fixture producer; no data/model dependencies."""
import hashlib
import itertools
import json
import sys
from pathlib import Path

SIGNS = (-1, 1)
U = (1, 1, -1, -1)
W = (1, -1, 1, -1)
SCHEDULES = (
    ((1, 0), (2, 1), (1, 1), (2, 0)),
    ((2, 0), (1, 1), (2, 1), (1, 0)),
)

def dump(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":")) + "\n"

def write(p, obj):
    p.write_text(dump(obj), encoding="utf-8")

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def waveform(coef, amp):
    # Deterministic IQ with a quadrature real term plus orthogonal nuisance.
    return [[2 * w + 3 * amp * u, 4 * coef * u + w] for u, w in zip(U, W)]

def raw_old(a, b, ia, ib):
    taps = (a if ia == 0 else 0, a if ia == 1 else 0,
            b if ib == 0 else 0, b if ib == 1 else 0)
    return [waveform(t, abs(t)) for t in taps]

def encode(old):
    values, offsets = [], []
    for side in range(2):
        projections = [sum(q * u for (_, q), u in zip(old[2 * side + j], U))
                       for j in (0, 1)]
        (j,) = (j for j in (0, 1) if projections[j])
        values.append(int(projections[j] > 0))
        offsets.append(j)
    return sum(bit << i for i, bit in enumerate(values + offsets))

def future_frame(lo, hi):
    # Separate target channel, eight samples, two orthogonal basis projections.
    return [[7 + j % 2, 6 * lo * U[j % 4] + 2 * hi * W[j % 4]]
            for j in range(8)]

def receipt(v, side, raw):
    x = sum(q * u for (_, q), u in zip(raw, U))
    assert x in (-16, 16)
    return (v, side, 1 if x > 0 else -1)

def main(out):
    out.mkdir()
    cases, old_records, wires = [], [], []
    for a, b, ia, ib in itertools.product(SIGNS, SIGNS, range(2), range(2)):
        frame = raw_old(a, b, ia, ib)
        cases.append((a, b))
        old_records.append(frame)
        wires.append(encode(frame))
    assert len(set(wires)) == len(wires) == 16
    write(out / "old.json", old_records)
    write(out / "wire.json", wires)
    frozen_old = digest(out / "wire.json")
    delivery, truth = [], []
    for old, (a, b) in enumerate(cases):
        for vals in itertools.product(SIGNS, repeat=4):
            ref_frames = [waveform(x, 1) for x in vals]
            futures = [future_frame(a * vals[2*k], b * vals[2*k+1]) for k in range(2)]
            for schedule in SCHEDULES:
                packets = [receipt(v, s, ref_frames[2*(v-1)+s]) for v, s in schedule]
                delivery.append([old, packets])
                truth.append([ref_frames, futures])
    assert len(delivery) == 512 and frozen_old == digest(out / "wire.json")
    write(out / "delivery.json", delivery)
    write(out / "sealed_truth.json", truth)
    write(out / "frozen.json", {x: digest(out / x) for x in
                                ("old.json", "wire.json", "delivery.json", "sealed_truth.json")})

if __name__ == "__main__":
    main(Path(sys.argv[1]))
