"""Independent numerical cross-check plus explicitly post-reveal diagnostics."""
from __future__ import annotations
import argparse
from datetime import timedelta
import io
from itertools import permutations
import json
from pathlib import Path
import wave

import numpy as np
import openpyxl

from archive import Archive, IDS, TEST, HERE, require, sha
from scan import read_pcm
from reveal import assignment


def independently_check_times(source, events):
    """Use a second workbook reader and time representation."""
    book = openpyxl.load_workbook(io.BytesIO(source.workbook()), data_only=True)
    rows = list(book.active.values)[2:]
    require(len(events) == len(rows) == 10, 'optical count')
    for event, (num, date, t, start, stop, *_) in zip(events, rows):
        nominal = date + timedelta(hours=t.hour, minutes=t.minute-t.minute%5)
        slot = t.minute%5*60 + t.second + t.microsecond/1e6 + (stop-start)/2
        require(num == event['id'] and nominal.strftime('%Y%m%d_%H%M') == event['stamp']
                and abs(slot-event['target_s']) < 1e-7, 'independent label mismatch')


def independent_trace(name, raw, pred):
    """Direct sine/cosine sums vs FFT; fresh Hann, timing and ranking calculations."""
    pcm, sample, t, _ = read_pcm(name, raw)
    with wave.open(io.BytesIO(raw)) as w:
        require(w.getnchannels() == 1 and w.getsampwidth() == 2 and
                w.readframes(w.getnframes()) == pcm.tobytes(), 'WAV PCM mismatch')
    n = np.arange(688)
    k = np.r_[113:138, 233:258]
    phase = 2*np.pi/688*np.outer(n, k)
    win = .5 - .5*np.cos(2*np.pi*n/687)
    starts = np.arange(0, len(pcm) - 687, 344)
    X = pcm[starts[:, None] + n].astype(float)
    power = (X @ (win[:,None]*np.cos(phase)))**2 + (X @ (win[:,None]*np.sin(phase)))**2
    # Integer half-sample centres. Clip only for extrapolation outside PPS;
    # that region is masked explicitly below.
    mid2 = 2*starts + 687
    pos = np.searchsorted(2*sample, mid2) - 1
    pos = pos.clip(0, len(t)-2)
    time = t[pos] + (mid2 - 2*sample[pos])/(2*np.diff(sample)[pos])
    time[(mid2 < 2*sample[0]) | (mid2 > 2*sample[-1])] = np.nan
    traces = {}
    for key, times, first in [('rf',time,0), ('off',time,25), ('naive',mid2/11025,0)]:
        mask = (times>=5) & (times<295)
        tick = times[mask]
        band = power[mask,first:first+25]
        value = (band / np.median(band,axis=0)).sum(axis=1)
        scores, _ = np.histogram(tick, bins=np.arange(5,300,5))
        require(len(scores)==58 and min(scores)>0, 'missing cells')
        maxima = np.full(58, -np.inf)
        np.maximum.at(maxima, (tick//5).astype(int)-1, value)
        order = sorted(range(58), key=lambda k: (-maxima[k],k))
        ranks = [order.index(j)+1 for j in range(58)]
        require(len(tick) == pred[key]['frames'] and ranks == pred[key]['ranks'] and
                abs(tick[np.argmax(value)] - pred[key]['best_s']) < 1e-7,
                'independent full-trace mismatch')
        traces[key] = (tick, value)
    return traces


def permutations_audit(matrix):
    """Enumerate all permutations; retain diagonal and fixed 536/598 swap."""
    def cost(order):
        return sum(row[k] for row,k in zip(matrix, order))
    identity, swap = cost(range(6)), cost([0,1,3,2,4,5])
    sums = sorted(cost(pi) for pi in permutations(range(6)))
    stats = assignment(matrix)
    require(stats['min'] == sums[0] and stats['max'] == sums[-1] and
            stats['strictly_better'] == sums.index(identity), 'permutation check')
    return dict(identity=identity, swap_536_598=swap, **stats)


def shift_profile(predictions, target_ms):
    # Right-continuous half-open cells. Include +2000 ms in last segment.
    switches = sorted({boundary - t for t in target_ms
                       for boundary in range(5000, 300000, 5000)
                       if -2000 < boundary-t <= 2000})
    def matrix(shift):
        cells = [(t + shift)//5000 - 1 for t in target_ms]
        require(all(0 <= c < 58 for c in cells), 'outside scored support')
        return [[predictions[str(i)]['rf']['ranks'][c] for c in cells] for i in TEST]
    pieces = []
    for a,b in zip([-2000]+switches, switches+[2000]):
        mat = matrix(a)
        pieces.append(dict(from_ms=a,to_ms=b,**permutations_audit(mat)))
    require(matrix(2000)==matrix(pieces[-1]['from_ms']), 'upper endpoint')
    return pieces


def candidate_control(trace, pred, ms, key):
    """After reveal ONLY: use six offered within-file offsets, each with a 5 s window."""
    centres = np.array(ms)/1000
    require(np.diff(np.sort(centres)).min() > 5 and
            min(centres)>=7.5 and max(centres)<292.5, 'overlapping or truncated options')
    cells = [(v//5000)-1 for v in ms]
    output = {}
    for shift in [None, -2, -1, 0, 1, 2]:
        matrix = []
        for i in TEST:
            tick, value = trace[i][key]
            if shift is None:
                # Keep the original fixed cells but rank only among offered cells.
                values = [-pred[str(i)][key]['ranks'][c] for c in cells]
            else:
                values = [max(value[(tick>=x-2.5) & (tick<x+2.5)]) for x in centres+shift]
            require(len(set(values)) == len(values), 'candidate score tie')
            matrix.append([sorted(values, reverse=True).index(s)+1 for s in values])
        tag = 'fixed_grid' if shift is None else f'centred_{shift:+d}s'
        output[tag] = dict(matrix=matrix, **permutations_audit(matrix))
    return output


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('cache', type=Path)
    p.add_argument('predictions', type=Path)
    p.add_argument('report', type=Path)
    p.add_argument('output', type=Path)
    a = p.parse_args()
    source = Archive(a.cache)
    pred, report = json.loads(a.predictions.read_bytes()), json.loads(a.report.read_bytes())
    require(sha(a.predictions.read_bytes()) == report['scan_sha256'] and
            sha((HERE/'protocol.md').read_bytes()) == report['protocol_sha256'], 'inconsistent files')
    independently_check_times(source, report['events'])
    traces = {i: independent_trace(*source.waveform(i), pred[str(i)]) for i in IDS}
    held = report['events'][4:]
    require([row['id'] for row in held] == list(TEST), 'split mismatch')
    ms = [int(round(1000*row['target_s'])) for row in held]
    require(all(abs(1000*row['target_s']-s)<1e-7 for s,row in zip(ms,held)), 'non-ms target')
    shifts = shift_profile(pred, ms)
    diag = {band:candidate_control(traces,pred,ms,band) for band in ['rf','off']}
    alternative = [int((row['target_s']+row['t_begin_s'])//5)*5 for row in report['events']]
    output = dict(confirmed_cell_ranks=3*58*len(IDS),confirmed_optical_rows=len(IDS),
                  common_shift_segments=shifts, ref_plus_average_start_end_cells=alternative,
                  exploratory_six_options=diag)
    a.output.write_text(json.dumps(output,indent=2)+'\n',encoding='utf-8')
    print('audit SHA256:',sha(a.output.read_bytes()))
