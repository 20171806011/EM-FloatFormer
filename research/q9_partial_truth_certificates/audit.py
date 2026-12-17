"""Paired transition audit of the published one-reference Intel 5300 replay."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from urllib.request import urlopen
import numpy as np

CAPTURE = "08ea7cc082c2eb903c0a6fecb0af92d545734673"
URL = ("https://raw.githubusercontent.com/dhalperi/linux-80211n-csitool-supplementary/"
       + CAPTURE + "/matlab/sample_data/log.all_csi.6.7.6")
DIGEST = "a0f9b73e7532d10a87113f2d276572925ef6070da200742d2a9c61355ccd0e88"
ORDER = [19,5,2,28,20,29,24,18,8,14,27,12,25,3,16,23,17,26,6,22,10,4,7,11,13,1,0,21,9]
ANCHOR = 15


def records(data):
    """Decode first TX and physical antenna A from the pinned sample."""
    pos = 0
    while pos < len(data):
        size = int.from_bytes(data[pos:pos+2], "big")
        assert size and pos + 2 + size <= len(data)
        body = data[pos+2:pos+2+size]
        pos += size + 2
        if body[0] != 0xbb:
            continue
        h, payload = body[1:21], body[21:]
        nr, nt = h[8:10]
        perm = [(h[15] >> (2*i)) & 3 for i in range(nr)]
        assert sorted(perm) == list(range(nr))
        rx = perm.index(0)
        assert len(payload) == int.from_bytes(h[16:18], "little")
        assert len(payload) == (30*(3 + 16*nr*nt) + 7)//8
        packed = int.from_bytes(payload, "little")
        out = []
        for k in range(30):
            offset = k * (3 + 16*nr*nt) + 3 + 16*rx*nt
            i = (packed >> offset) & 255
            q = (packed >> (offset + 8)) & 255
            out.append(complex((i ^ 128)-128, (q ^ 128)-128))
        yield int.from_bytes(h[4:6], "little"), nt, np.array(out)


def table(old, new):
    return dict(stay_wrong=int((~old & ~new).sum()),
                help=int((~old & new).sum()),
                harm=int((old & ~new).sum()),
                stay_right=int((old & new).sum()))


def run(data):
    assert sha256(data).hexdigest() == DIGEST
    frames = list(records(data))
    assert [s for s, _, _ in frames] == list(range(72, 101))
    assert [m for _, m, _ in frames] == [1]*10 + [2]*9 + [3]*10
    keep = np.delete(np.arange(30), ANCHOR)
    assert ORDER == np.random.default_rng(62048).permutation(keep).tolist()
    idx = np.stack([np.roll(ORDER, -i)[:6] for i in range(29)])
    assert np.all(np.bincount(idx.ravel(), minlength=30)[keep] == 6)
    per_packet, row_sets, witness = [], [], None
    for mode in (1,2,3):
        group = [r for r in frames if r[1] == mode]
        _, _, old = group[0]
        thresholds = np.quantile(np.abs(old[keep]), [1/3, 2/3], method="linear")
        def cls(v):
            return np.searchsorted(thresholds, np.abs(v), side="right")
        a = cls(old)
        for seq, _, future in group[1:]:
            assert old[ANCHOR] != 0
            gain = future[ANCHOR] / old[ANCHOR]
            b = cls(old * gain)
            y = cls(future)
            ao, bo = a[keep] == y[keep], b[keep] == y[keep]
            ga = np.all(np.sort(a[idx], axis=1) == np.sort(y[idx], axis=1), axis=1)
            gb = np.all(np.sort(b[idx], axis=1) == np.sort(y[idx], axis=1), axis=1)
            delta = (b[idx] == y[idx]).sum(axis=1) - (a[idx] == y[idx]).sum(axis=1)
            changed = np.any(a[idx] != b[idx], axis=1)
            assert (b >= a).all() or (b <= a).all()
            assert np.array_equal(changed, np.any(np.sort(a[idx], axis=1)!=np.sort(b[idx], axis=1),axis=1))
            assert not np.any(ga & gb & changed)
            assert np.array_equal((ga != gb), changed & (ga | gb))
            mixed = (delta > 0) & ga & ~gb
            old_cancellation = ga & ~np.all(a[idx] == y[idx], axis=1)
            harm = ga & ~gb
            if witness is None and mixed.any():
                j = int(np.flatnonzero(mixed)[0])
                witness = {"packet":seq,"mode":mode,"panel_index":j,
                           "frequency_groups":idx[j].tolist(), "gain_magnitude":float(abs(gain)),
                           "old":a[idx[j]].tolist(),"updated":b[idx[j]].tolist(),"truth":y[idx[j]].tolist()}
            packet = dict(packet=seq, mode=mode, bin_transitions=table(ao,bo),
                          panel_transitions=table(ga,gb), unchanged_panel=int((~changed).sum()),
                          mixed_panel=int(mixed.sum()), harmed_panels_old_binwise_wrong=int((harm & old_cancellation).sum()))
            per_packet.append(packet)
            row_sets.append((ao,bo,ga,gb))
    ao,bo,ga,gb = (np.concatenate(xs) for xs in zip(*row_sets))
    assert [len(ga),len(ao),int(ao.sum()),int(bo.sum()),int(ga.sum()),int(gb.sum())] == [754,754,418,474,174,142]
    summary = {k:sum(row[k] for row in per_packet) for k in
               ("unchanged_panel","mixed_panel","harmed_panels_old_binwise_wrong")}
    # Observable marginals alone: exact feasible harm range.
    summary["harm_from_panel_marginals_alone"] = [max(0,int(ga.sum())-int(gb.sum())),
                                                 min(int(ga.sum()),len(ga)-int(gb.sum()))]
    return {"capture_commit":CAPTURE, "capture_sha256":DIGEST, "panels":len(ga),
            "unique_bin_targets":len(ao), "bin_transitions":table(ao,bo),
            "panel_transitions":table(ga,gb), "summary":summary,
            "counterexample":witness, "packets":per_packet}


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--data", type=Path)
    ap.add_argument("--output", type=Path)
    args = ap.parse_args()
    if args.data:
        data = args.data.read_bytes()
    else:
        with urlopen(URL, timeout=30) as resp:
            data = resp.read()
    out = json.dumps(run(data), ensure_ascii=False, indent=2, allow_nan=False) + "\n"
    if args.output:
        args.output.write_text(out, encoding="utf-8")
    else:
        print(out, end="")
