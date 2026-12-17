#!/usr/bin/env python3
"""Exact finite audit of monotone single-threshold readouts of one archived scalar."""
import argparse, collections, decimal, hashlib, json
from pathlib import Path

SHA256 = "ea204cbfb635498696fe0c95cface9d6bb281245f1d06a673ff7e3d997b568d4"
FIXTURE = "research/stage14_open_signal/results_phase1_option_a/phase1_option_a_per_pair_records.json"
D = decimal.Decimal

def micro(x):
    v = D(x) * 1_000_000
    assert v == int(v), "published score contains a sub-micro digit"
    return int(v)

def max_closed_overlap(intervals):
    if not intervals:
        return 0
    start, end = collections.Counter(), collections.Counter()
    for a, b in intervals:
        if a <= b:
            start[a] += 1
            end[b] += 1
    cur = top = 0
    for t in sorted(set(start) | set(end)):
        cur += start[t]       # intervals ending here still cover t
        top = max(top, cur)
        cur -= end[t]
    assert cur == 0
    # Independent exhaustive endpoint check.
    assert top == max((sum(a <= t <= b for a,b in intervals) for t in set(start)|set(end)),default=0)
    return top

def scan(rows, sign):
    necessary, exact = [], []
    for row in rows:
        assert {row['target_0'],row['target_1']} == {-1,1}
        m = {row['target_0']: sign*micro(row['raw_out_0']), row['target_1']: sign*micro(row['raw_out_1'])}
        neg, pos = m[-1], m[1]
        necessary.append((2*neg-1, 2*pos+1))
        # For exact printed micro values, neg < threshold <= pos; if nonempty,
        # the integer threshold neg+1 suffices when scanning between integer logits.
        exact.append((neg+1,pos))
    return {'printed_exact_optimum': max_closed_overlap(exact),
            'rounding_robust_upper': max_closed_overlap(necessary)}

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('records',type=Path,nargs='?',default=Path(FIXTURE))
    args=ap.parse_args()
    data=args.records.read_bytes()
    assert hashlib.sha256(data).hexdigest()==SHA256, 'unexpected source bytes'
    p=json.loads(data, parse_float=D)
    output={'input_sha256':SHA256,'endpoint':'amplitude_ordering','reader':'calibrated_shallow_bf16','splits':{}}
    for k, split in p['splits'].items():
        rows=split['amplitude_ordering']['calibrated_shallow_bf16']
        assert len(rows)==len({row['pair_id'] for row in rows})==512
        output['splits'][k]={'n_pairs':len(rows), 'increasing':scan(rows,1), 'decreasing':scan(rows,-1)}
    assert max(q['rounding_robust_upper'] for q in (output['splits']['opt_a_heldout_tpl'][s] for s in ('increasing','decreasing')))==24
    assert max(q['rounding_robust_upper'] for q in (output['splits']['opt_a_eval'][s] for s in ('increasing','decreasing')))==31
    print(json.dumps(output,indent=2,sort_keys=True))

if __name__=='__main__':
    main()
