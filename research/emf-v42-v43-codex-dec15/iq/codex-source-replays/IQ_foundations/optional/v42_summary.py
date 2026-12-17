#!/usr/bin/env python3
"""Only algebra on a separately supplied aggregate. No V42 weights, rows or runs."""
from pathlib import Path
import json
import sys
from fractions import Fraction as F
def changes(xs):
    a,b,n=xs
    assert 0<=a<=n and 0<=b<=n
    # x is the intersection of the pre- and post-correct sets. Enumerate
    # every nonnegative 2x2 table consistent with the reported margins.
    T=[(x,a-x,b-x,n-a-b+x)for x in range(n+1)if x<=min(a,b) and n-a-b+x>=0]
    assert len(T)==min(a,b)-max(0,a+b-n)+1
    return {key:[min(z),max(z)]for key,z in zip(
        ['both_correct','correct_to_wrong','wrong_to_correct','both_wrong'],zip(*T))}
def main():
    data=Path(sys.argv[1]).read_bytes()
    r=json.loads(data)
    t=r['text'];s=t['A2_after'];i=r['iq'];k=i['conditions']
    assert r['original_auditor']['status']=='UNRESOLVED'
    assert r['compatibility_replay']['status']=='NO_GO'
    assert sum(r['roots'].values())==416 and k*i['strict_roots_per_condition_before_after_total'][2]==288
    assert sum(s[j]for j in ('invalid','false_admit','correct'))==s['total']
    assert i['A1_after']['all_no']==i['A1_after']['all_absent']==4608
    assert not t['A3_negative_append_control'] and not r['per_row_boundaries_available_in_this_report']
    z,tz=i['zeroed_control_false_admits_after_per_condition']
    assert z==tz
    return dict(scope='arithmetic only, no sealed V42 rows or model boundary tensors inspected',
        official=r['original_auditor']['status'],compatibility_only=r['compatibility_replay']['status'],
        total_mothers=sum(r['roots'].values()),replies_across_both_checkpoints=2*r['native_replies_per_checkpoint'],
        A1_text_paired_bounds=changes(t['A1_correct_before_after_total']),
        text_strict_deficit=t['strict_minimum']-t['strict_roots_before_after_total'][1],
        A2_invalid_share_of_recorded_failures=str(F(s['invalid'],s['total']-s['correct'])),
        ordinary_text_paired_bounds=changes(r['ordinary_text_correct_before_after_total']),
        iq_A1_positive_denominator=0,iq_positive_recall=None,
        text_A3_fake_append_denominator=0,text_A3_reject_fake=None,
        zeroed_control_false_admit_calls=z*k,
        zeroed_original_region_calls=int(F(i['fraction_zeroed_at_original_region'])*z*k),
        cannot_infer=['individual forgetting events from net ordinary-text score',
           'true-positive detection from all-negative A1 calls','counterfactual revision from positive append only',
           'equality of adapter or host inputs from equal answers','physical RF properties or energy'])
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    print(json.dumps(main(),indent=2,sort_keys=True))
