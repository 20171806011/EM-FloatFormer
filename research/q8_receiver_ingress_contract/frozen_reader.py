"""Read-only adapter around the specific predecessor, not a patched or retrained reader."""
from hashlib import sha256
import importlib.util
from pathlib import Path
import numpy as np
from guard import ANCHORS

FILES = ("replay.py", "MODEL.json")
HASHES = (
    "d546da3781d444e4e8a26a1c6fd0e59a8322d03f39fdec578c46b26740f74715",
    "046d20437ac73c6d2d29e22f5ee833db21daa1bd420915a0dd7ad490a0dfa821",
)


def frozen(base):
    reader, model = (Path(base) / f for f in FILES)
    if tuple(sha256(p.read_bytes()).hexdigest() for p in (reader, model)) != HASHES:
        raise ValueError("unrecognized Grid reader or model")
    spec = importlib.util.spec_from_file_location("upstream_grid_reader", reader)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    loaded = mod.load_model(model)
    if tuple(loaded["selected_anchors"]) != ANCHORS or loaded["fixed_arm"] != 0:
        raise ValueError("wrong model actions")
    return mod, loaded


def adapter(base, policy):
    mod, w = frozen(base)
    if policy not in ("grid_forecast_diagnostic", "fixed_A"):
        raise ValueError("not a frozen policy; Q9 is not certified")
    # Callbacks close over the pinned model only; neither receives the other arm.
    def choose(v):
        if policy == "fixed_A":
            return ANCHORS[0]
        f = np.stack([mod.feat(v) @ np.array(s) for s in w["forecast"]])
        gain = f.sum(axis=1)
        return ANCHORS[int(gain[1] > gain[0])]

    def readout(a, v, cur):
        return tuple(float(x) for x in mod.outputs(ANCHORS.index(a), v, cur, w))

    return choose, readout
