"""Stage 1: waveform-only full-record rankings, no optical time read."""
from __future__ import annotations
import argparse
from datetime import datetime
import json
from pathlib import Path
import re
import struct

import numpy as np
from archive import Archive, IDS, require, sha

NFFT, HOP, FS = 688, 344, 5512.5
LO, HI, CELL = 5, 295, 5
BINS = (HI - LO) // CELL


def read_pcm(name, raw):
    match = re.fullmatch(r'RAD_BEDOUR_(\d{8}_\d{4})_BEHUMA_SYS001\.wav', name.split('/')[-1])
    require(match, 'unexpected waveform name')
    nominal = datetime.strptime(match[1], '%Y%m%d_%H%M')
    epoch_us = int((nominal - datetime(1970, 1, 1)).total_seconds()) * 10**6
    require(struct.unpack_from('<4sI4s', raw) == (b'RIFF', len(raw)-8, b'WAVE'), 'RIFF')
    chunks = {}
    at = 12
    while at < len(raw):
        kind, n = struct.unpack_from('<4sI', raw, at)
        require(kind not in chunks and at + 8+n <= len(raw), 'chunk length or duplicate')
        chunks[kind] = raw[at+8:at+8+n]
        at += 8 + n + (n % 2)
    require(at == len(raw) and struct.unpack('<HHIIHH', chunks[b'fmt ']) ==
            (1, 1, 5512, 11024, 2, 16), 'not mono PCM16 as expected')
    # BRA1 field layout and BRA2 pairs follow the source bramstimestamps.py.
    header = struct.unpack('<H2d2Q5d2H5d6s6s6s234s256s', chunks[b'BRA1'])
    require(header[:3] == (4, FS, 49969000) and header[8] == 49970000 and
            header[11] == 1 and header[17] == b'BEDOUR' and header[19] == b'BEHUMA',
            'station, stream, sampling rate or beacon mismatch')
    pcm = np.frombuffer(chunks[b'data'], dtype='<i2')
    sample, us = np.frombuffer(chunks[b'BRA2'], dtype='<u8').reshape(-1, 2).astype(np.int64).T
    us -= epoch_us
    require(len(sample) == header[4] and sample[0] >= 0 and sample[-1] < len(pcm)
            and np.all(np.diff(us) == 10**6) and np.all(np.isin(np.diff(sample), [5512, 5513])),
            f'{name}: missing PPS, jump or anomalous sample spacing')
    require(us[0] <= LO * 10**6 and us[-1] >= HI * 10**6, 'PPS coverage')
    t = us / 1e6
    # An endpoint estimate, not a replacement for PPS interpolation.
    pcm0 = float(t[0] - sample[0]/FS)
    start = (header[3] - epoch_us) / 1e6
    meta = dict(stamp=match[1], samples=len(pcm), pulses=len(sample),
                first_pps_s=float(t[0]), last_pps_s=float(t[-1]), bra1_s=start,
                estimated_pcm0_s=round(pcm0, 7),
                estimated_end_s=round(float(t[-1]+(len(pcm)-sample[-1])/FS), 7),
                pcm_sha256=sha(chunks[b'data']))
    return pcm, sample, t, meta


def full_scan(pcm, sample, t):
    """Use only PCM and PPS offsets. No absolute date, ID, target or MAT features."""
    frames = np.lib.stride_tricks.sliding_window_view(pcm, NFFT)[::HOP]
    centre = np.arange(len(frames))*HOP + (NFFT-1)/2
    pps_s = np.interp(centre, sample, t, left=np.nan, right=np.nan)
    naive_s = centre / FS
    power = np.abs(np.fft.rfft(frames * np.hanning(NFFT), axis=1))**2
    result = {}
    for name, seconds, first in [('rf', pps_s, 113), ('off', pps_s, 233),
                                 ('naive', naive_s, 113)]:
        keep = (seconds >= LO) & (seconds < HI)
        sec = seconds[keep]
        band = power[keep, first:first+25]
        med = np.median(band, axis=0)
        require(np.all(med > 0), 'unscalable frequency')
        score = np.sum(band / med, axis=1)
        cells = np.floor((sec-LO)/CELL).astype(int)
        require(np.isfinite(score).all() and np.array_equal(np.unique(cells), np.arange(BINS)),
                'missing or nonfinite scores')
        best = [np.max(score[cells == j]) for j in range(BINS)]
        ranks = np.argsort(np.argsort(-np.array(best), kind='stable')) + 1
        peak = int(np.argmax(score))
        result[name] = dict(ranks=ranks.tolist(), best_s=round(float(sec[peak]), 7),
                            frames=len(sec))
    return result


def make_scan(src):
    outputs = {}
    for event in IDS:
        name, raw = src.waveform(event)
        pcm, sample, t, meta = read_pcm(name, raw)
        outputs[str(event)] = dict(meta=meta, **full_scan(pcm, sample, t))
    require(len({o['meta']['pcm_sha256'] for o in outputs.values()}) == len(IDS),
            'duplicate waveform')
    stamps = [datetime.strptime(row['meta']['stamp'], '%Y%m%d_%H%M') for row in outputs.values()]
    require(all((b-a).total_seconds() >= 300 for a,b in zip(stamps,stamps[1:])),
            'overlapping nominal recordings or unordered split')
    return outputs


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('cache', type=Path)
    p.add_argument('output', type=Path)
    args = p.parse_args()
    out = make_scan(Archive(args.cache))
    args.output.write_text(json.dumps(out, separators=(',', ':'))+'\n', encoding='utf-8')
    print('waveform scan SHA256:', sha(args.output.read_bytes()))
