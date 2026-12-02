"""Replay a public Intel 5300 sample from measured CSI, with one late reference."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from urllib.request import urlopen

import numpy as np


COMMIT = "08ea7cc082c2eb903c0a6fecb0af92d545734673"
SOURCE = ("https://raw.githubusercontent.com/dhalperi/linux-80211n-csitool-supplementary/"
          + COMMIT + "/matlab/sample_data/log.all_csi.6.7.6")
EXPECTED = "a0f9b73e7532d10a87113f2d276572925ef6070da200742d2a9c61355ccd0e88"
ANCHOR = 15
BINS = 30


def records(data):
    """Read the first TX stream on physical receive antenna A for each frame."""
    frames = []
    pos = 0
    while pos < len(data):
        size = int.from_bytes(data[pos:pos + 2], "big")
        assert size >= 1 and pos + 2 + size <= len(data)
        body = data[pos + 2:pos + 2 + size]
        pos += size + 2
        if body[0] != 0xbb:
            continue
        header, payload = body[1:21], body[21:]
        nr, nt = header[8:10]
        physical = [(header[15] >> (2*i)) & 3 for i in range(nr)]
        assert sorted(physical) == list(range(nr))
        antenna_a = physical.index(0)
        assert len(payload) == int.from_bytes(header[16:18], "little")
        # 3 metadata bits then interleaved signed 8-bit I,Q per RX/TX pair.
        assert len(payload) == (BINS*(3 + 16*nr*nt) + 7)//8
        words = int.from_bytes(payload, "little")
        csi = []
        for b in range(BINS):
            shift = b*(3 + 16*nr*nt) + 3 + 16*antenna_a*nt
            iq = (words >> shift) & 0xffff
            real, imag = iq & 255, iq >> 8
            csi.append(complex((real ^ 128) - 128, (imag ^ 128) - 128))
        sequence = int.from_bytes(header[4:6], "little")
        frames.append((sequence, nt, np.array(csi)))
    return frames


def run(data):
    assert sha256(data).hexdigest() == EXPECTED
    frames = records(data)
    assert [row[0] for row in frames] == list(range(72,101))
    assert [row[1] for row in frames] == [1]*10 + [2]*9 + [3]*10
    keep = np.arange(BINS) != ANCHOR
    metrics = {}
    results = []
    for mode in (1, 2, 3):
        rows = [r for r in frames if r[1] == mode]
        first, _, weights = rows[0]
        assert weights[ANCHOR] != 0
        for counter, _, target in rows[1:]:
            # Only this single component of the later packet is visible at read time.
            ref = target[ANCHOR]
            updated = weights * (ref / weights[ANCHOR])
            flat = np.full(BINS, ref)
            rolled = np.roll(weights, BINS//2)
            assert rolled[ANCHOR] != 0
            wrong_shape = rolled * (ref / rolled[ANCHOR])
            arms = {"old_weights": weights, "late_one_bin": updated,
                    "flat_from_late": flat, "halfband_rotated_plus_late": wrong_shape,
                    "erased": np.zeros(BINS)}
            energy = float(np.sum(abs(target[keep])**2))
            errors = {key:float(np.sum(abs(pred[keep] - target[keep])**2))
                      for key, pred in arms.items()}
            results.append({"mode_ntx":mode, "old_packet": first, "test_packet": counter,
                            "target_energy":energy, "squared_errors":errors})
    for group in [results]+[[entry for entry in results if entry["mode_ntx"]==m] for m in (1,2,3)]:
        name = "all" if group is results else str(group[0]["mode_ntx"])
        total = sum(row["target_energy"] for row in group)
        metrics[name] = {key:float(np.sqrt(sum(row["squared_errors"][key] for row in group)/total))
                         for key in results[0]["squared_errors"]}
    assert len(results) == 26
    return {"source_commit":COMMIT,"source_sha256":EXPECTED,"data_bytes":len(data),
            "received_packets":len(frames),"write_packets":[72,82,91],
            "test_packets":len(results),"held_out_bin_values":len(results)*int(keep.sum()),
            "late_bin_zero_based":ANCHOR,"units":"Intel internal complex CSI",
            "relative_complex_l2":metrics,"cases":results}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, help="path to original sample; default downloads pinned file")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.data:
        data = args.data.read_bytes()
    else:
        with urlopen(SOURCE,timeout=30) as response:
            data = response.read()
    result = run(data)
    if args.output:
        args.output.write_text(json.dumps(result,indent=2,allow_nan=False)+"\n")
    print(json.dumps({k:v for k,v in result.items() if k!="cases"},indent=2))
