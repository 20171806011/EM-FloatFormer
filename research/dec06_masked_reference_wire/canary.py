"""Controlled late ordering on measured CSI; outputs aggregate results only."""
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import struct
import sys
import numpy as np
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "dec06_hallway_cache_holdout"))
from hallway import FILES, fr

CODEC = struct.Struct("<8fBB")
MODES = ("complete", "reference_only", "coordinates_only", "all_erased",
         "swap_coordinates", "wrong_reference")


def cases(root):
    paths, anchors, data, xy = [], [], [], []
    manifest = {
        line.split()[1].lstrip("*"): line.split()[0] for line in
        (HERE.parent / "dec06_hallway_cache_holdout" / "inputs.sha256").read_text().splitlines()
    }
    for f, t in product(FILES, range(1, 13)):
        file = f"{f}-{t:02}.bin"
        rows, h = fr.records(root / file)
        assert h == manifest[file], (file, h)
        if rows:
            anchors.append(len(data)+len(rows)//2)
        data.extend(x["csi"].transpose(0, 2, 1) for x in rows)
        xy.extend(x["pos-tachy"][:2] for x in rows)
        paths.extend([f]*len(rows))
    paths, xy, data = np.array(paths), np.array(xy), np.stack(data)
    rng = np.random.default_rng(202612061802)
    trials = []
    for anchor in anchors:
        dist = np.linalg.norm(xy-xy[anchor], axis=1)
        for f in FILES:
            if f == paths[anchor]:
                continue
            near = np.flatnonzero((paths == f) & (dist <= .6))
            far = np.flatnonzero((paths == f) & (dist >= .75) & (dist <= 1.5))
            if not len(near) or not len(far):
                continue
            j, k = rng.choice(near), rng.choice(far)
            if {paths[anchor], f} == {"dc31", "dc32"}:
                continue  # RNG draws remain exactly aligned with the original protocol
            h = data[anchor]
            p = abs(np.sum(h.conj()*data[j], axis=-1))
            q = abs(np.sum(h.conj()*data[k], axis=-1))
            delta = (p-q).reshape(2,4,16).sum(axis=2).reshape(8)
            trials.append((int(anchor), delta))
    assert len(trials) == 56 and len({a for a,_ in trials}) == 32
    return trials


def packet(d, order, pol, mode):
    coord_present = mode not in ("reference_only", "all_erased")
    ref_present = mode not in ("coordinates_only", "all_erased")
    knob = -1 if mode == "swap_coordinates" else 1
    wave = np.float32(d * order * pol * knob) if coord_present else np.zeros(8,np.float32)
    decoded_pol = -pol if mode == "wrong_reference" else pol
    ref = int(decoded_pol > 0) if ref_present else 0
    flags = int(coord_present) + 2*int(ref_present)
    return CODEC.pack(*wave, ref, flags)


def replay(root):
    cases_ = cases(root)
    counters = {m: Counter() for m in MODES}
    paired = {m: hashlib_windows() for m in MODES}
    for _,d in cases_:
        base = bool(d.sum() > 0)
        assert d.sum() != 0
        rows = {m: {} for m in MODES}
        for order, pol in product((1, -1), repeat=2):
            target = base if order == 1 else not base
            geometric = order == 1
            for m in MODES:
                wire = packet(d, order, pol, m)
                coords = CODEC.unpack(wire)
                x, ref, flags = coords[:8], *coords[8:]
                z = sum(x) * (1 if ref else -1)
                abstain = flags != 3 or z == 0
                prediction = (z > 0) if not abstain else True  # fixed first null control
                c = counters[m]
                c.update(dict(rows=1, forced_score_match=int(prediction==target),
                              forced_physical_correct=int(prediction==geometric),
                              strict_answered=int(not abstain),
                              strict_score_match=int(not abstain and prediction==target),
                              strict_physical_correct=int(not abstain and prediction==geometric)))
                rows[m][order,pol] = (wire,target)
                paired[m].update(wire)
        # Exact equality of observable bytes, opposite answer, not a fitted baseline.
        for order, pol in product((1, -1), repeat=2):
            for m, pol_t in (("coordinates_only",-pol),("reference_only",pol),
                             ("all_erased",pol)):
                w1,t1 = rows[m][order,pol]
                w2,t2 = rows[m][-order,pol_t]
                assert w1 == w2 and t1 != t2
    assert CODEC.size==34
    return dict(records_bytes=CODEC.size, trials=len(cases_),
                unique_anchors=len({a for a,_ in cases_}),
                modes={k:dict(wire_sha256=paired[k].hexdigest(),**v)
                       for k,v in counters.items()})


def hashlib_windows():
    return sha256()


if __name__ == "__main__":
    print(json.dumps(replay(Path(sys.argv[1])), indent=2, sort_keys=True))
