#!/usr/bin/env python3
"""Post-run independent public accounting check. No inputs or challenge generation.
Checks published aggregates and precommit hashes, not undisclosed private truth.
"""
from collections import Counter
from fractions import Fraction
from pathlib import Path
import hashlib, json
HERE=Path(__file__).resolve().parent
def load(name):
    def pairs(v):
        if len(v)!=len(dict(v)): raise ValueError("DUPLICATE_KEY")
        return dict(v)
    return json.loads((HERE/name).read_bytes(),object_pairs_hook=pairs)
def canonical(x):return json.dumps(x,sort_keys=True,separators=(",",":"),allow_nan=False).encode()
def digest(x):return hashlib.sha256(x).hexdigest()
def check(ok,kind):
    if not ok: raise ValueError(kind)

def audit(r):
    a=load('BLIND_FREEZE.json')
    b=load('BLIND_COMMITMENT.json')
    check(a['freeze_sha256']==b['freeze_sha256']==r['freeze_sha256']==digest(canonical(a['files'])),
          'MANIFEST')
    check(len(a["files"])==17,"PIN_COUNT")
    for name,h in a['files'].items():
        check(Path(name).name==name and digest((HERE/name).read_bytes())==h,'PIN')
    check(r['seed_commitment_sha256']==b['seed_commitment_sha256'],"PRECOMMIT")
    check(r['type']=="LOCKED_SYNTHETIC_ONLY" and r['status']=="COMPLETED_SYNTHETIC_ONLY" and
          not any(r[k] for k in ('GPU','CU','training','real_G2','real_receiver','protocol_stops',
                                 'development_capture_collisions')),'SCOPE')
    check(r['completed_decisions']==224 and r["journal"]["links"]==14*2+56+224*3,'DECISIONS')
    check(r["as_hard_B_per_process"]==2_999_984_128,'LIMIT')
    for task,n in [('main',14),('reference',224),('old',28),('dense',28)]:
        c=r['children'][task]
        check(c['children']==c['locked']==c['exit_ok']==n and c['lock_stderr_B']==72*n,'CHILDREN')
        if task in ('old','dense'):
            check(c['bank_input_B']==n*4*256*2560*2 and c['prefix_input_B']==n*116*2560*2 and
                  c['ready_output_B']==6*n and c['complete_requests']==4*n and c['reply_output_B']>0,
                  'READER_PAYLOAD')
        else:
            x,y=(8192,116) if task=='main' else (769,256)
            check(c['raw_input_B']==n*x*8 and c['frame_output_B']==n*y*5120,'PROJECT_PAYLOAD')
    for label,n,x,y in [('twins',10,60,20),('duration_controls',4,12,20)]:
        raw=r['raw'][label]
        check(raw['positive']==x//2 and raw['absent']==y//2 and raw['unresolved']==0 and
              raw['lag_windows_per_reference']==7424 and Fraction(raw['positive_peak_min'])>=Fraction(3,4)
              and Fraction(raw['positive_gap_min'])>=Fraction(1,8)
              and Fraction(raw['absent_peak_max'])<Fraction(1,2),'RAW_GATE')
        check(sum(r['frequency_of_highest_raw64_repeated_row_counts'][label].values())==n,"ROW_COUNTS")
        for arm in ('old','dense'):
            obj=r['arms'][arm][label]
            c=obj['counts']
            check(c['positive']==x==c['positive_answered']+c['unknown_positive'] and
                  c['absent']==y==c['absent_answered']+c['unknown_absent'] and
                  sum(obj['unknown_by_reason'].values())==c['unknown_positive']+c['unknown_absent'],
                  'DENOMINATORS')
            agg=Counter()
            seen=0
            for pat in obj['anonymous_unordered_pages']:
                m=pat['multiplicity']; u=pat['counts']
                check(type(m) is int and m>0 and u['positive']+u['absent']==8,'PAGE')
                seen+=m
                for k,v in u.items():
                    check(type(v) is int and 0<=v<=8,'PAGE_RANGE')
                    agg[k]+=v*m
                for k,key,nkey in [('onset','onset_exact','positive_answered'),
                                    ('stop_derived','stop_exact_derived','positive_answered'),
                                    ('stop_measured','measured_stop_exact','measured_stop_available')]:
                    cnt=pat['abs_buckets'][k]
                    check(len(cnt)==5 and sum(cnt)==u[nkey] and cnt[0]==u[key]
                          and all(type(v) is int and v>=0 for v in cnt),'BUCKET')
            check(seen==n and all(c[k]==v for k,v in agg.items()),'PAGE_SUMS')
            check(c['order_comparison_pages']==n and c['order_equal_pages']<=n and
                  4*c['order_equal_pages']<=c['order_equal_references']<=4*n,'ORDER')
            for k,key,nkey in [('onset','onset_exact','positive_answered'),
                                ('stop_derived','stop_exact_derived','positive_answered'),
                                ('stop_measured','measured_stop_exact','measured_stop_available')]:
                u=obj['error_on_answered_positives'][k]
                if c[nkey]:
                    check(u['exact']==c[key] and u['n']==c[nkey] and
                          u['mean_abs']==u['abs_sum']/u['n'] and u['signed_mean']==u['signed_sum']/u['n']
                          and abs(u['signed_sum'])<=u['abs_sum'] and
                          u['max_abs']==max(abs(u['signed_min']),abs(u['signed_max'])),'ERROR_STATS')
                else:
                    check(u is None,'ERROR_NULL')
    dense=r['arms']['dense']
    primary=dense['twins']['counts']; stress=dense['duration_controls']['counts']
    acceptance=all(primary[k]==60 for k in ("correct_event","grid_coverage","onset_exact",
        "both_exact_derived","both_within_64_derived")) and (
        primary["unknown_absent"],primary["correct_gauge_stay"],primary["correct_switch"],
        primary["correct_twin_switch"],primary["order_equal_pages"])==(20,20,20,30,10)
    check(r['verdict']['fixed_length_synthetic_exact_and_controls']==acceptance,"VERDICT_PRIMARY")
    acceptance=(stress['correct_event'],stress['onset_exact'],stress["unknown_absent"],
                stress["order_equal_pages"],stress["correct_gauge_stay"],stress["correct_switch"])==(
                12,12,20,4,4,2)
    check(r['verdict']['variable_count_length_synthetic_onset_and_abstention']==acceptance,
          "VERDICT_CONTROL")
    check(r['verdict']['unconstrained_end_exact_on_fixed']==(primary["measured_both_exact"]==60) and
          r['verdict']['unconstrained_end_exact_on_controls']==(stress["measured_both_exact"]==12) and
          r['verdict']['unconstrained_end_within64_on_controls']==(stress["measured_both_within_64"]==12),
          "VERDICT_ENDS")
    return True
def main():
    r=load("BLIND_RESULT.json")
    audit(r)
    from copy import deepcopy
    mutations=[
        (['journal','links'],0),(['children','reference','raw_input_B'],0),
        (['raw','twins','positive_gap_min'],'1/9'),(['raw','duration_controls','absent_peak_max'],'1/2'),
        (['seed_commitment_sha256'],'0'*64),(['arms','dense','twins','counts','positive'],0),
        (['verdict','fixed_length_synthetic_exact_and_controls'],
          not r['verdict']['fixed_length_synthetic_exact_and_controls']),
        (['arms','dense','twins','anonymous_unordered_pages',0,'multiplicity'],0)]
    for path,val in mutations:
        item=deepcopy(r); cursor=item
        for step in path[:-1]:cursor=cursor[step]
        cursor[path[-1]]=val
        try:audit(item)
        except ValueError:pass
        else:raise ValueError("MUTATION_ACCEPTED")
    print("PASS: locked-source and published accounting; 8/8 mutations rejected; no raw replay.")
if __name__=="__main__":main()
