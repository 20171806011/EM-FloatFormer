"""Audit the complete calibrated-probe slice of the pinned public Option A records."""
import hashlib,json
from collections import defaultdict
from pathlib import Path
p=Path('phase1_option_a_per_pair_records.json')
b=p.read_bytes(); d=json.loads(b)
s={}
for name,split in d['splits'].items():
 z={}
 for ep,a in split.items():
    v=a['calibrated_shallow_bf16']; assert len(v)==len({r['pair_id'] for r in v})==512
    assert all(int(bool(r['ok_0'] and r['ok_1']))==r['both_correct'] for r in v)
    row=dict(both=sum(r['both_correct'] for r in v),
             min_other_rows=min(len(w) for k,w in a.items() if k!='calibrated_shallow_bf16'),
             max_other_rows=max(len(w) for k,w in a.items() if k!='calibrated_shallow_bf16'))
    if ep=='open_signed_frequency':
       row['both_sign']=sum(bool(r['sign_ok_0'] and r['sign_ok_1']) for r in v)
       ts=defaultdict(lambda:[0,0])
       for r in v:
           ts[r['template_id']][0]+=r['both_correct'];ts[r['template_id']][1]+=1
       row['templates']=dict(sorted(ts.items()))
       assert all(bool(r['both_correct'])==all(
           abs(r[f'pred_{k}']-r[f'target_{k}'])<=1/64 and bool(r[f'sign_ok_{k}']) for k in [0,1]) for r in v)
    if ep=='amplitude_ordering':
       row['identical_rounded_raw']=sum(r['raw_out_0']==r['raw_out_1'] for r in v)
       row['opposite_pred']=sum(r['pred_0']!=r['pred_1'] for r in v)
    z[ep]=row
 s[name]=z
print(json.dumps(dict(sha256=hashlib.sha256(b).hexdigest(),records=s),indent=2))
