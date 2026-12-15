"""Only replays fixed enrolled V43 specimens; never adds a sample."""
import argparse
from collections import Counter
import json
import math
import os
from pathlib import Path
import low_clock43 as a

def main():
    p=argparse.ArgumentParser();p.add_argument('--expected-result-sha',required=True)
    o=p.parse_args();h=a.HERE;res=h/'run/RESULT.json';cov=h/'run/coverage.jsonl'
    assert a.hf(res)==o.expected_result_sha
    lock=a.rd(h/'LOW-CLOCK-LOCK.json');z=a.rd(res)
    assert z['source_lock']==a.hf(h/'LOW-CLOCK-LOCK.json') and lock['source']==a.hf(h/'low_clock43.py')
    assert a.hf(cov)==z['coverage_sha'] and a.sources()==lock['pinned_v39']
    os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
    os.environ['CUDA_VISIBLE_DEVICES']=''
    for k in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS'):os.environ[k]='1'
    np,w,r=a._imports()
    checks=[]
    with cov.open() as f:
     for line in f:
        old=json.loads(line);eligible=old['admitted_slots']
        if not eligible:continue
        mechanism,t,s=old['cell'].split('/')
        q=a.generate(np,w,mechanism,int(t[8:]),int(s[6:]),old['ordinal'])
        par=r.prepare_main(q['main']); clocks=[a.posterior(e) for e in par.compact_events]
        assert clocks==old['grouped_clock']
        ref=[(r0['observed'],r0['actual_phase'],r0['observed_clock'],r0['lane']) for r0 in q['refs']]
        raw,_=a.raw_calibrated(np,q['main'],q['main_phase'],ref,q['mechanism'])
        rb=[a.decide_quality(u,q['positions'],v) for u,v in zip(raw,q['refs'],strict=True)]
        assert rb==old['raw_quality']
        score=r.score_prepared(par,r.prepare_refs([v['observed'] for v in q['refs']]))
        for e in eligible:
            cases={}
            for j,v in enumerate(q['refs']):
                if v['intended_event']!=e:continue
                label='genuine' if v['truth_is_present'] else 'matched_foil'
                out={}
                for arm in a.ARMS:
                    pred=score[arm]['refs'][j]
                    out[arm]=dict(decision=pred['decision'],score=pred['score'],
                        valid_region=bool(a.decide_quality(pred,q['positions'],v)['correct']) if label=='genuine' else None,
                        compatible_hypothesis_pairs=pred['diag']['compatible'])
                cases[label]=out
            checks.append(dict(cell=old['cell'],frozen_ordinal=old['ordinal'],clock_posterior=clocks[e]['groups'],result=cases))
    assert len(checks)==3
    print(json.dumps(dict(scope='replay existing enrollment only; no new case',
        cutoff=math.log(3),results_sha=o.expected_result_sha,coverage_sha=z['coverage_sha'],replayed=checks),
        sort_keys=True,indent=2,allow_nan=False))
if __name__=='__main__':main()

