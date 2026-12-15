#!/usr/bin/env python3
"""Private scalar diagnostics only. Does not change labels/thresholds/verdict."""
from collections import Counter, defaultdict
import argparse,hashlib,json,os,re
from pathlib import Path

CONDS=('flat20','flat8','clock8','clock12','clock6','clock10','offgrid8','sweep8','pulse8')
CFS=('late_swap','physical','zero','wrong_mother','chronology','power_position','conflict')
FAM=('true','iid','edit2','edit5','burst8')
p=argparse.ArgumentParser()
p.add_argument('root',type=Path)
a=p.parse_args()
if hasattr(os,'sched_getaffinity'):os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
R=a.root
def loadj(p):return json.loads(p.read_bytes())
def js(p):
    with p.open('rb') as f:
        for l in f:yield json.loads(l)
def sha(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def nice(x):
    k=x.strip(' \t\r\n\v\f')
    return k[:-1] if k.endswith('.') else k

J=loadj(R/'INDEPENDENT-SCHEMA6-AUDIT.json')
assert J['status']=='NO_GO'
SEAL=loadj(R/'seal.json')['files']
for n in ('after.jsonl','before.jsonl','intake.jsonl','truth.jsonl'):
    assert sha(R/n)==SEAL[n]
def sum_a3(q):
    z=defaultdict(Counter)
    for name,t in q['A3'].items():
        x=z[name.rsplit('/',1)[-1]]
        x['natural_success']+=t['natural']['correct'];x['n']+=t['natural']['n']
        x['final_success']+=t['final_only']['correct'];x['prior_eligible']+=t['prior_eligible']
        x['false_admit']+=t['false_admit']
    return {k:dict(v) for k,v in z.items()}

truth={r['id']:r for r in js(R/'truth.jsonl')}
meta={r['id']:r for r in js(R/'intake.jsonl')}
agg={}
for stage in ('before','after'):
    text=defaultdict(Counter); wave=defaultdict(Counter); ordinary=defaultdict(Counter); zeros=defaultdict(Counter)
    bad=Counter()
    for r in js(R/(stage+'.jsonl')):
        m=meta[r['id']]
        g=truth[r['id']]
        d=r['domain'];c=r['condition']
        for key,v in r['trials'].items():
            t=m['trials'][key]
            k=t['mode'];family=t['family'];j=t['slot']
            x=nice(v['raw'])
            if d=='text' and k in ('A1','A2'):
                y=text[f'{k}/{("true" if j<2 else "absent")}']
                if k=='A1':
                    case=x if x in ('YES','NO') else 'invalid'
                else:
                    if x=='ABSENT NONE':case='canonical_absent'
                    elif re.fullmatch('PRESENT R(?:[0-5][0-9]|6[0-3])',x):case='canonical_present'
                    else:
                        case='invalid'
                        # Observe only coarse grammar shapes, not verbatim
                        # renderings, prompts, region truth or code strings.
                        tag=('ABSENT_without_NONE' if x=='ABSENT' else
                             'ABSENT_prefix_but_noncanonical' if x.startswith('ABSENT') else
                             'PRESENT_prefix_but_noncanonical' if x.startswith('PRESENT') else
                             'empty' if not x else 'other_invalid')
                        bad[tag]+=1
                y[case]+=1
            if d=='wave' and family=='main':
                if k=='class':
                    wave[f'{c}/class'][x if x in ('BPSK','QPSK') else 'invalid']+=1
                if k=='A2':
                    y=wave[f'{c}/A2/{FAM[j//2]}']
                    if x=='ABSENT NONE':case='canonical_absent'
                    elif re.fullmatch('PRESENT R(?:[0-5][0-9]|6[0-3])',x):case='canonical_present'
                    else:case='invalid'
                    y[case]+=1
            if d=='wave' and family=='zero':
                # Numeric answer-only labels; no originating truth or layout
                # content. Only a fully canonical output becomes a distinct bin.
                zeros[c][x if re.fullmatch('PRESENT R(?:[0-5][0-9]|6[0-3])',x) or x=='ABSENT NONE' else 'invalid']+=1
            if d=='retention':
                box=ordinary[str(g['task'])]
                box['n']+=1;box['correct']+=int(x==g['answer'])
    agg[stage]={'text_confusion_shapes':dict(text),'text_A2_invalid_coarse_shapes':dict(bad),
                'wave_class_and_A2_shape':dict(wave),'wave_zero_answer_histograms':dict(zeros),
                'ordinary_by_fixed_task':dict(ordinary)}
table=[];sums=Counter();controls=defaultdict(Counter)
for c in CONDS:
    b=J['before'][c];q=J['after'][c]
    y=q['A2']['main/1'];z=q['A2']['main/0'];v39=J['deterministic_v39'][c]
    p3=sum_a3(q)
    rows=dict(condition=c,
         strict_before=b['primary_strict']['correct'],strict_after=q['primary_strict']['correct'],
         strict_denominator=q['mothers'],class_correct_after=q['body_tally']['main/class']['correct'],
         class_denominator=q['body_tally']['main/class']['count'],
         true_admission_after=y['membership_correct'],true_localized_after=y['returned_correct_or_valid_absent'],
         true_denominator=y['n'],absent_reject_after=z['membership_correct'],absent_false_after=z['false_admit'],
         absent_denominator=z['n'],A3_positive_natural_after=p3['positive']['natural_success'],
         A3_sham_natural_after=p3['sham']['natural_success'],A3_positive_n=p3['positive']['n'],
         A3_sham_n=p3['sham']['n'],A3_sham_false_after=p3['sham']['false_admit'],
         waveform_V39_true=v39['true_localized'],waveform_V39_absent_false=v39['absent_false_admit'],
         failed_atoms=len(q['failed_atoms']))
    for k in CFS:
        rr=q['causal'][k]
        rows[k+'_strict']=rr['correct']
        rows[k+'_false_admit']=rr.get('valid_false_admissions')
        rows[k+'_original_target']=rr.get('original_target_returns')
        controls[k]['strict_mothers']+=rr['correct']
        controls[k]['cases']+=rr['n']
        if 'valid_false_admissions' in rr:
            controls[k]['false_admissions']+=rr['valid_false_admissions']
            controls[k]['native_outputs']+=rr['total_outputs']
            controls[k]['original_target_returns']+=rr['original_target_returns']
    for k,v in rows.items():
        if type(v) is int:sums[k]+=v
    table.append(rows)
with (R/'SCHEMA6-WAVE-BLOCKS.tsv').open('x') as f:
    print('\t'.join(table[0]),file=f)
    for x in table:print('\t'.join('' if v is None else str(v) for v in x.values()),file=f)
summary={'derived_from':sha(R/'INDEPENDENT-SCHEMA6-AUDIT.json'),'gates':J['gates'],'wave_descriptive_sums':dict(sums),
         'controls_descriptive_sums':dict(controls),'before_after_shapes':agg,'retention':J['retention'],
         'scope':'Descriptive sums only. Nine conditions retain disjoint gates; no raw truth or trials in this report.'}
with (R/'SCHEMA6-DESCRIPTIVE-SUMMARY.json').open('x') as f:json.dump(summary,f,indent=2,sort_keys=True);f.write('\n')
print('wave sums:',json.dumps(dict(sums),sort_keys=True))
print('controls:',json.dumps(dict(controls),sort_keys=True))
print('after zero native labels:',json.dumps(agg['after']['wave_zero_answer_histograms'],sort_keys=True))
print('after text:',json.dumps({k:agg['after'][k] for k in ('text_confusion_shapes','text_A2_invalid_coarse_shapes','ordinary_by_fixed_task')},sort_keys=True))
print('post class histograms:',json.dumps({k:v for k,v in agg['after']['wave_class_and_A2_shape'].items() if k.endswith('/class')},sort_keys=True))
