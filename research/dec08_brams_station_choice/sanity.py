from pathlib import Path
import json,csv
from collections import Counter
import numpy as np
from geometry import ecef

with Path('scores.csv').open() as f: scores=list(csv.DictReader(f))
summary=json.loads(Path('results.json').read_text())
trace=json.loads(Path('trace.json').read_text())
coords=json.loads(Path('coordinates.json').read_text())
assert len(scores)==summary['after_clock_skip']==sum(summary['all']['target'][x] for x in ('wins','ties','losses'))
diff=[r for r in scores if r['robust']!= 'BEHUMA']
assert len(diff)==summary['distinct_fixed_count']
assert all(r['robust_target']==r['fixed_target'] and r['robust_contrast']==r['fixed_contrast']
           for r in scores if r['robust']=='BEHUMA')
assert len(set(r['id'] for r in scores))==len(scores)
assert set(trace)=={m['wav_name'] for m in json.loads(Path('manifest.json').read_text())}
allroutes=json.loads(Path('routes-local.json').read_text())
assert len(allroutes)==998 and len(set(r['id'] for r in allroutes))==998
for r in allroutes:
    if r['robust']: assert r['robust'] in set(r['api'])&set(r['hdr'])
for s,n in sorted(Counter(z['station'] for z in trace.values()).items()):
    m=[z for z in trace.values() if z['station']==s]
    d=[np.linalg.norm(ecef(*z['tx'])-ecef(*coords['BEDOUR']['api'])) for z in m]
    print(s, n, round(float(min(d)),2), round(float(max(d)),2))
print('Same-station equality, pairing, trace completeness, and frozen intersection verified.')
