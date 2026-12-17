"""Generate separate evaluation inputs and sealed labels; do not pass IDs
or serialization order to the model. Run each trial in a fresh context."""
import argparse
import hashlib
from pathlib import Path
import json
import random
from itertools import product
from canary import MODES, CODEC, cases, packet


def export(root, out):
    trials = cases(root)
    inputs, labels = [], []
    for j, (_,d) in enumerate(trials):
        base = bool(d.sum() > 0)
        for mode, order, ref in product(MODES, (1,-1), (1,-1)):
            i = hashlib.sha256(f"emff-masked-v1:{mode}:{j}:{order}:{ref}".encode()).hexdigest()
            wire = packet(d,order,ref,mode)
            assert len(wire) == CODEC.size
            inputs.append({"id": i, "record_hex": wire.hex()})
            labels.append({"id": i, "arm": mode, "group": j,
                           "oracle_first": base if order == 1 else not base,
                           "physical_first": order == 1})
    random.Random(20601206).shuffle(inputs)
    random.Random(20601207).shuffle(labels)
    assert len({x["id"] for x in inputs}) == len(inputs)
    out.mkdir(exist_ok=False)
    for name, rows in (("inputs.jsonl", inputs), ("sealed_labels.jsonl",labels)):
        with (out/name).open("x") as f:
            for r in rows:
                print(json.dumps(r,separators=(",",":")),file=f)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("recorded_ranges", type=Path)
    p.add_argument("new_output_directory", type=Path)
    a = p.parse_args()
    export(a.recorded_ranges,a.new_output_directory)
