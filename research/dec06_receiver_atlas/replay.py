"""Forecast author-published receiver slope summaries, not individual packets."""
import hashlib
import io
import json
import sys
import zipfile

import numpy as np
import pyarrow.parquet as pq

SHA256 = '863ae2c533b76da982783cec442ab3e08f8675e7ee08bc4868d903c5dcfe044c'
OLD = {1: 11, 6: 11, 40: 36, 44: 36, 157: 36}
ANCHORS = (-24, -8, 8, 24)

def load(path):
    with open(path, 'rb') as f:
        assert hashlib.file_digest(f, 'sha256').hexdigest() == SHA256
    out = {}
    with zipfile.ZipFile(path) as z:
        for ch in sorted(set(OLD) | set(OLD.values())):
            name = f'single_scs_results/sensitivity_ch{ch:02}.parquet'
            rows = pq.read_table(io.BytesIO(z.read(name))).to_pylist()
            out[ch] = {}
            for row in rows:
                k = (row['receiver_name'], row['antenna_idx'])
                d = out[ch].setdefault(k, {})
                i, value = row['modified_idx'], row['slope']
                assert i not in d and np.isfinite(value)
                d[i] = value
    return out

def predict(tones, x, probes):
    # Receives a mapping of paid probe values, not the full target vector.
    a = np.array([x[tones.index(i)] for i in ANCHORS])
    y = np.array([probes[i] for i in ANCHORS])
    assert len(probes) == len(ANCHORS) and a @ a > 0
    return {
        'ideal': np.ones_like(x),
        'old_atlas': x,
        'probes_only': np.interp(tones, ANCHORS, y),
        'old_plus_gain': x * ((a @ y) / (a @ a)),
        'old_plus_residual': x + np.interp(tones, ANCHORS, y-a),
    }

def metrics(v):
    return {'mae': round(float(np.mean(abs(v))), 7),
            'rmse': round(float(np.sqrt(np.mean(v*v))), 7)}

def main(path):
    data = load(path)
    details, excluded = [], {}
    pooled, per_rx, per_ch = {}, {}, {}
    for ch, prev in OLD.items():
        excluded[ch] = [list(k) for k in sorted(set(data[ch]) ^ set(data[prev]))]
        for dev, ant in sorted(set(data[ch]) & set(data[prev])):
            prior, target = data[prev][dev,ant], data[ch][dev,ant]
            tones = sorted(target)
            assert tones == sorted(prior) == [i for i in range(-28,29) if i]
            arr = np.array([prior[i] for i in tones])
            forecasts = predict(tones, arr, {i: target[i] for i in ANCHORS})
            test = [j for j, i in enumerate(tones) if i not in ANCHORS]
            actual = np.array([target[tones[j]] for j in test])
            res = {}
            for name, forecast in forecasts.items():
                err = forecast[test]-actual
                res[name] = metrics(err)
                for d in (pooled, per_rx.setdefault(dev, {}), per_ch.setdefault(ch, {})):
                    d.setdefault(name, []).append(err)
            details.append(dict(channel=ch, old=prev, receiver=dev, antenna=ant, n=len(test), metrics=res))
    combine = lambda z: {k:metrics(np.concatenate(v)) for k,v in z.items()}
    wins = {}
    for b in ('ideal','old_atlas','probes_only','old_plus_gain'):
        dv = [x['metrics']['old_plus_residual']['mae']-x['metrics'][b]['mae'] for x in details]
        wins[b] = [sum(d<0 for d in dv), sum(d==0 for d in dv), sum(d>0 for d in dv)]
    print(json.dumps(dict(archive_sha256=SHA256, splits=OLD, anchors=ANCHORS, details=details,
         pooled=combine(pooled), by_receiver={k:combine(v) for k,v in per_rx.items()},
         by_channel={k:combine(v) for k,v in per_ch.items()}, excluded=excluded,
         residual_wins_ties_losses_by_mae=wins),sort_keys=True,separators=(",",":")))
if __name__ == '__main__':
    main(sys.argv[1])
