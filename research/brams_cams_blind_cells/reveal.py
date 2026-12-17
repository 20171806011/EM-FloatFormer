"""Stage 2: open the optical worksheet only after complete waveform predictions."""
from __future__ import annotations
import argparse
from collections import Counter
from datetime import datetime, timedelta
from decimal import Decimal
import io
from itertools import permutations
import json
from pathlib import Path
import statistics
from xml.etree import ElementTree as ET
import zipfile

from archive import Archive, DEV, TEST, IDS, HERE, sha, require
from scan import LO, HI, CELL, BINS


def targets(raw, predictions):
    """Read source decimals, not Excel's rendered HH:MM:SS.00 text."""
    book = zipfile.ZipFile(io.BytesIO(raw))
    text = [''.join(i.itertext()) for i in ET.fromstring(book.read('xl/sharedStrings.xml'))]
    sheet = ET.fromstring(book.read('xl/worksheets/sheet1.xml')).find('{*}sheetData')
    tab = []
    for row in sheet:
        r = row.attrib['r']
        require([c.attrib['r'] for c in row[:5]] == [j+r for j in 'ABCDE'], 'worksheet layout')
        line = []
        for cell in row[:5]:
            v = cell.find('{*}v').text
            line.append(text[int(v)] if cell.get('t') == 's' else Decimal(v))
        tab.append(line)
    require(tab[0][1:] == ['Observed', 'Ref Time', 'Tbeg', 'Tend'] and
            tab[1] == ['Number', 'Date', 'UT', 'sec', 'sec'], 'worksheet headers')
    require([r[0] for r in tab[2:]] == list(IDS), 'missing, duplicate, or reordered CAMS ID')
    labels = {}
    for number, date, fraction, begin, end in tab[2:]:
        i = int(number)
        sec = fraction * 86400
        require(0 <= sec < 86400 and date == int(date) and end > begin, f'bad time: {i}')
        nominal = datetime(1899, 12, 30) + timedelta(days=int(date), seconds=int(sec//300)*300)
        require(nominal.strftime('%Y%m%d_%H%M') == predictions[str(i)]['meta']['stamp'],
                f'CAMS time block inconsistent with WAV filename: {i}')
        ref = sec % 300
        middle = ref + (end-begin)/2  # published GetMeteorTimingCAMS.m convention
        labels[i] = dict(reference_s=round(float(ref), 8),
                         t_begin_s=float(begin), t_end_s=float(end),
                         target_s=round(float(middle), 8))
    return labels


def cell(s):
    return int((s - LO) // CELL) if LO <= s < HI else None


def fixed_order(position):
    order = sorted(range(BINS), key=lambda i: (abs(LO + (i+.5)*CELL - position), i))
    return [order.index(i) + 1 for i in range(BINS)]


def summarize(ranks):
    return {'ranks': ranks, 'sum': sum(ranks), 'top1': ranks.count(1),
            'top3': sum(r<=3 for r in ranks)}


def assignment(matrix):
    values = [sum(row[j] for row, j in zip(matrix, order))
              for order in permutations(range(len(matrix)))]
    diagonal = sum(row[i] for i, row in enumerate(matrix))
    return {'total': len(values), 'min': min(values), 'median': statistics.median(values),
            'max': max(values), 'strictly_better': sum(v < diagonal for v in values),
            'tied': values.count(diagonal), 'no_worse': sum(v <= diagonal for v in values)}


def report(pred, labels):
    events = []
    bad = []
    for i in IDS:
        pr = pred[str(i)]
        t = labels[i]['target_s']
        j = cell(t)
        if j is None:
            bad.append(i)
        events.append(dict(id=i, split='dev' if i in DEV else 'held',
                           stamp=pr['meta']['stamp'], **labels[i], cell_start_s=None
                           if j is None else LO+CELL*j, best_s=pr['rf']['best_s'],
                           peak_minus_target_s=round(pr['rf']['best_s']-t, 7),
                           **{k+'_rank': None if j is None else pr[k]['ranks'][j]
                              for k in ('rf', 'off', 'naive')}))
    if bad:
        return dict(events=events, fail_closed_outside=bad)

    dev_med = statistics.median(labels[i]['target_s'] for i in DEV)
    positions = [cell(labels[i]['target_s']) for i in TEST]
    count = Counter(positions)
    # Fixed ranking that knows only the held position histogram (optimistic oracle).
    oracle_order = sorted(range(BINS), key=lambda j: (-count[j], j))
    controls = {'centre': fixed_order(150), 'dev': fixed_order(dev_med),
                'oracle': [oracle_order.index(j)+1 for j in range(BINS)]}
    ranks = {key: summarize([order[j] for j in positions]) for key, order in controls.items()}
    for key in ('rf', 'off', 'naive'):
        ranks[key] = summarize([pred[str(i)][key]['ranks'][j] for i,j in zip(TEST, positions)])
    matrix = [[pred[str(i)]['rf']['ranks'][j] for j in positions] for i in TEST]
    sensitivity = {}
    for shift in (-2, -1, 0, 1, 2):
        jj = [cell(labels[i]['target_s'] + shift) for i in TEST]
        sensitivity[str(shift)] = (None if None in jj else summarize(
            [pred[str(i)]['rf']['ranks'][j] for i, j in zip(TEST, jj)]))
    return dict(events=events, dev_median_s=round(dev_med, 8), held=ranks, held_rf_matrix=matrix,
                assignment=assignment(matrix), rf_sensitivity=sensitivity)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('cache', type=Path)
    p.add_argument('predictions', type=Path)
    p.add_argument('output', type=Path)
    args = p.parse_args()
    source = Archive(args.cache)
    payload = args.predictions.read_bytes()
    pred = json.loads(payload)
    require(list(pred) == [str(i) for i in IDS], 'need every prediction before reveal')
    for i in IDS:
        for band in ('rf', 'off', 'naive'):
            require(sorted(pred[str(i)][band]['ranks']) == list(range(1,BINS+1)), 'bad ranks')
    results = report(pred, targets(source.workbook(), pred))
    results.update(scan_sha256=sha(payload), protocol_sha256=sha((HERE/'protocol.md').read_bytes()))
    args.output.write_text(json.dumps(results, indent=2)+'\n', encoding='utf-8')
    print('report SHA256:', sha(args.output.read_bytes()))
    require('fail_closed_outside' not in results, 'unscorable optical target; no primary result')
