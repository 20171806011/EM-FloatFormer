"""CPU acquisition and payload decisions on unframed SDR samples."""
import argparse
import hashlib
import json
from pathlib import Path
from time import perf_counter

import numpy as np
from scipy.io import loadmat
from scipy.signal import find_peaks


HERE = Path(__file__).resolve().parent
FS = 2_000_000
MARK = 350_000
PERIOD = 500_000
PLUTO_HEADER = np.resize([1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1, -1, 1], 21) * (0.707 + 0.707j)


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def score_at(y, starts, sps, ref):
    taps = y[np.asarray(starts)[:, None] + np.arange(len(ref)) * sps]
    z = taps @ np.conj(ref)
    denom = np.maximum(np.sum(abs(taps) ** 2, axis=1) * np.vdot(ref, ref).real, 1e-30)
    return np.abs(z) / np.sqrt(denom)


def search_grid(y, sps, step, ref, count):
    """One normalized matched-filter score at every requested raw offset."""
    ref = np.asarray(ref, dtype=np.complex64)
    vals = np.zeros((count + step - 1) // step, dtype=np.float32)
    en_ref = np.vdot(ref, ref).real
    for ph in range(0, sps, step):
        seq = np.ascontiguousarray(y[ph::sps], dtype=np.complex64)
        dest = vals[ph // step::sps // step]
        if len(dest) == 0:
            continue
        powers = np.r_[0., np.cumsum(abs(seq) ** 2, dtype=np.float64)]
        power = powers[len(ref):] - powers[:-len(ref)]
        corr = np.correlate(seq, ref, mode="valid")[:len(dest)]
        dest[:] = abs(corr) / np.sqrt(np.maximum(power[:len(dest)] * en_ref, 1e-30))
    return vals


def refine(y, seed, sps, step, ref, count):
    pos = np.arange(max(0, seed-step), min(seed+step+1, count))
    scores = score_at(y, pos, sps, ref)
    i = int(np.argmax(scores))
    frac = 0.
    if 0 < i < len(scores)-1:
        a, b, c = scores[i-1:i+2]
        if a - 2*b+c < -1e-15:
            frac = float(np.clip(0.5*(a-c)/(a-2*b+c), -0.5, 0.5))
    return float(pos[i]+frac), float(scores[i])


def sample(y, start, sps, count):
    t = start + np.arange(count) * sps
    i = np.floor(t).astype(np.int64)
    w = t-i
    return (1-w)*y[i] + w*y[i+1]


def hardbits(x):
    return np.stack([x.real < 0, x.imag < 0], axis=-1)


def demod(z, ref, sps):
    """Two disjoint pilot halves identify local phase slope; pilot mean fits gain."""
    pilot = z[:len(ref)] * np.conj(ref)
    k = len(ref)//2
    slope = float(np.angle(np.sum(pilot[-k:]) * np.conj(np.sum(pilot[:k]))) / (len(ref)-k))
    corrected = z * np.exp(-1j * slope * np.arange(len(z)))
    gain = np.vdot(ref, corrected[:len(ref)]) / np.vdot(ref, ref)
    return hardbits(corrected * np.conj(gain)), slope/sps


def pluto_receiver(raw, step):
    y = raw - np.mean(raw)
    lag = 2520
    omega = float(np.angle(np.vdot(y[:-lag], y[lag:])) / lag)
    y = (y * np.exp(-1j * omega * np.arange(len(y)))).astype(np.complex64)
    # Search each possible complete frame start, with no acquisition offset hint.
    count = len(y) - 20*125 - 1
    scores = search_grid(y, 20, step, PLUTO_HEADER, count)
    seed = int(np.argmax(scores))*step
    start, score = refine(y, seed, 20, step, PLUTO_HEADER, count)
    if score < .65:
        return None
    z = sample(y, start, 20, 126)
    # Inter-copy pilot phase is the CFO estimate; fit complex gain and DC on pilots.
    model = np.stack([PLUTO_HEADER, np.ones_like(PLUTO_HEADER)], axis=1)
    h, dc = np.linalg.lstsq(model, z[:21], rcond=None)[0]
    return start, score, omega, hardbits((z[26:] - dc) * np.conj(h))


def rrc():
    t = np.arange(-16, 17, dtype=float)/4
    a = .2
    nz = t != 0
    h = np.empty_like(t)
    h[~nz] = 1-a+4*a/np.pi
    special = np.isclose(abs(t), 1/(4*a))
    h[special] = a/np.sqrt(2)*((1+2/np.pi)*np.sin(np.pi/(4*a))+(1-2/np.pi)*np.cos(np.pi/(4*a)))
    u = t[nz & ~special]
    h[nz & ~special] = (np.sin(np.pi*u*(1-a))+4*a*u*np.cos(np.pi*u*(1+a)))/(np.pi*u*(1-(4*a*u)**2))
    return (h / np.linalg.norm(h)).astype(np.float32)


def cttc_receiver(raw, refs, step):
    y = np.convolve(raw, rrc(), mode="same")
    power = (abs(raw)**2).reshape(-1, 20000).mean(axis=1)
    occupied = power > 1.25*np.quantile(power,.10)
    detections = []
    # Keep payload and next sample available for interpolation.
    count = len(y) - 4*159 - 1
    for lo in range(0, count, 262144):
        n = min(262144, count-lo)
        # A one-grid-point margin lets boundary peaks be selected.
        a, b = max(0, lo-step), min(count,lo+n+step)
        for parity, ref in enumerate(refs):
            scores = search_grid(y[a:b+4*(len(ref)-1)], 4, step, ref, b-a)
            peaks = find_peaks(np.r_[-1., scores, -1.], height=.52)[0]-1
            for idx in peaks:
                seed = a+int(idx)*step
                if not lo <= seed < lo+n:
                    continue
                start, score = refine(y, seed, 4, step, ref, count)
                z = sample(y,start,4,160)
                bits, omega = demod(z,ref,4)
                detections.append((start, score, parity, omega*FS/(2*np.pi), bits[64:]))
    hits = []
    for hit in sorted(detections, key=lambda v:v[1], reverse=True):
        if all(abs(hit[0]-old[0]) > 64 for old in hits):
            hits.append(hit)
    return occupied, sorted(hits, key=lambda v:v[0])


def timed(fn, *args):
    t = perf_counter()
    value = fn(*args)
    return value, perf_counter()-t


def counts(n, total):
    return {"count": int(n), "total": int(total), "rate": n/total if total else None}


def pluto(data):
    path = data / "pluto" / "QPSKlink.mat"
    digest = sha(path)
    assert digest == "c029532908f9702fea4be3ce37d0e1de9138019e12dd06e228abb1b83525f2b7"
    mat, load_s = timed(loadmat, path)
    print("Loaded Pluto acquisition buffers", flush=True)
    ids = np.arange(4800,7040,17)
    rx = mat["Rx_data"][:,ids].T.astype(np.complex64)
    truth = mat["Tx_data"][26:,ids].T
    del mat
    res = {}
    for step in (1,4):
        res[step] = {"wall_seconds": 0., "captures":[]}
    for ordinal, (idx, y) in enumerate(zip(ids, rx)):
        for step in ((1,4) if ordinal%2 == 0 else (4,1)):
            out, dur = timed(pluto_receiver, y, step)
            row = {"column": int(idx), "detected": out is not None}
            if out is not None:
                start, score, omega, bits = out
                row.update(start=start, score=score, cfo_rad_per_sample=omega,
                           bit_errors=int(np.count_nonzero(bits != hardbits(truth[ordinal]))))
            res[step]["captures"].append(row)
            res[step]["wall_seconds"] += dur
    for v in res.values():
        rows = v["captures"]
        hits = [r for r in rows if r["detected"]]
        v.update(p_miss=counts(len(rows)-len(hits),len(rows)),p_fa=counts(0,0),
                 ber_detected=counts(sum(r["bit_errors"] for r in hits),len(hits)*200),
                 ms_per_Msample=v["wall_seconds"]*1e9/rx.size)
    return {"sha256":digest,"load_seconds":load_s,"samples":rx.size,"methods":res,
            "speedup":res[1]["wall_seconds"]/res[4]["wall_seconds"]}


def judge_cttc(detected, truth, anchor, samples):
    occupied, hits = detected
    slots = []
    for loop in range(-4,5):
        pos = anchor["anchor_rx_pos"] + anchor["sps_eff"]*(MARK-anchor["anchor_src_sym"]+loop*PERIOD)
        if 1.45*FS <= pos < samples-640:
            slots.append(pos)
    used, rows = set(), []
    for pos in slots:
        close = [(i,q) for i,q in enumerate(hits) if i not in used and abs(q[0]-pos)<=256]
        row = {"expected_filtered_sample":pos, "detected":bool(close)}
        if close:
            i,q = max(close, key=lambda v:v[1][1])
            used.add(i)
            row.update(raw_start=q[0], score=q[1], parity=q[2],cfo_hz=q[3],
                       bit_errors=int(np.count_nonzero(q[4]!=truth)))
        rows.append(row)
    silence_blocks = {int(q[0]//20000) for q in hits if .1*FS<=q[0]<.85*FS}
    ok = [r for r in rows if r["detected"]]
    return {"events":rows,"marker_miss":counts(len(rows)-len(ok),len(rows)),
            "marker_fa":counts(len(silence_blocks),75),
            "active_unmatched_peaks":sum(i not in used and q[0]>=1.45*FS for i,q in enumerate(hits)),
            "rf_presence_miss":counts(np.count_nonzero(~occupied[145:]),len(occupied)-145),
            "rf_presence_fa":counts(np.count_nonzero(occupied[10:85]),75),
            "ber_detected":counts(sum(r["bit_errors"] for r in ok),192*len(ok))}


def cttc(data):
    base = data / "cttc" / "work"
    src = base / "sources" / "source_QPSK.dat"
    assert sha(src) == "6dc9635b72b34f2d792f7ec6522a0450181397fb616262b629ee593e35f3f1cb"
    bits = np.fromfile(src, dtype=np.uint8).astype(float)
    syms = [((1-2*p[::2]) + 1j*(1-2*p[1::2])).astype(np.complex64)/np.sqrt(2)
            for p in (bits,np.roll(bits,-1))]
    refs = [v[MARK:MARK+64].copy() for v in syms]
    judge = json.loads((HERE/"sync_judge.json").read_text("utf8"))
    res = {}
    for ordinal,(name,anchor) in enumerate(sorted(judge["sessions"].items())):
        path = base / "data" / name / "file_1.dat"
        assert sha(path) == anchor["raw_sha256"]
        start = perf_counter()
        raw = np.fromfile(path, dtype=np.complex64, count=7_200_000)
        load_s = perf_counter()-start
        assert len(raw)==7_200_000
        # The receiver never sees payload, the reference anchor, or the session frequency.
        truth = hardbits(syms[anchor["bit_alignment"]][MARK+64:MARK+160])
        session = {"load_seconds":load_s,"sha256":anchor["raw_sha256"],"methods":{}}
        for step in ((1,2) if ordinal%2==0 else (2,1)):
            out, dur = timed(cttc_receiver,raw,refs,step)
            scored = judge_cttc(out,truth,anchor,len(raw))
            scored.update(wall_seconds=dur,ms_per_Msample=1e9*dur/len(raw))
            session["methods"][step] = scored
        res[name] = session
        print("Finished raw CTTC session", name, flush=True)
    summary = {}
    for title, subset in (("all",res),("nominal_0db",[n for n in res if "_snr0_" in n])):
        summary[title] = {}
        for step in (1,2):
            methods = [res[k]["methods"][step] for k in subset]
            wall = sum(v["wall_seconds"] for v in methods)
            out = {"ms_per_Msample": 1e9*wall/(len(methods)*7_200_000)}
            for metric in ("marker_miss","marker_fa","rf_presence_miss","rf_presence_fa","ber_detected"):
                out[metric] = counts(sum(v[metric]["count"] for v in methods),
                                     sum(v[metric]["total"] for v in methods))
            out["active_unmatched_peaks"] = sum(v["active_unmatched_peaks"] for v in methods)
            summary[title][step] = out
        summary[title]["speedup"] = summary[title][1]["ms_per_Msample"]/summary[title][2]["ms_per_Msample"]
    return {"sessions":res,"summary":summary,"samples_per_session":7_200_000}


def cold_audit(first, second):
    clocks = {"wall_seconds", "load_seconds", "speedup", "ms_per_Msample"}
    def strip(value):
        if isinstance(value, dict):
            return {k:strip(v) for k,v in value.items() if k not in clocks}
        if isinstance(value, list):
            return [strip(v) for v in value]
        return value
    hashes = []
    for path in (first, second):
        obj = strip(json.loads(path.read_text(encoding="utf8")))
        canonical = json.dumps(obj,sort_keys=True,allow_nan=False,separators=(",",":"))
        hashes.append(hashlib.sha256(canonical.encode()).hexdigest())
    out = {"excluded_wall_clock_fields":sorted(clocks),
           "deterministic_json_sha256":hashes,"match":hashes[0]==hashes[1]}
    if not out["match"]:
        raise ValueError("Fresh-process receiver outputs disagree")
    return out


def main():
    p=argparse.ArgumentParser()
    p.add_argument("--data",type=Path)
    p.add_argument("--compare",type=Path,nargs=2,metavar=("FIRST","REPLAY"))
    p.add_argument("--output",type=Path,default=HERE/"results"/"sync.json")
    args=p.parse_args()
    if args.compare:
        if args.output.resolve() in (p.resolve() for p in args.compare):
            p.error("Select a separate cold audit output")
        out = cold_audit(*args.compare)
    elif args.data:
        out={"protocol_sha256":sha(HERE/"SYNC_PROTOCOL.md"),"pluto":pluto(args.data),"cttc":cttc(args.data)}
    else:
        p.error("Supply --data or --compare")
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(out,allow_nan=False,indent=2)+"\n",encoding="utf8",newline="\n")


if __name__=="__main__":
    main()
