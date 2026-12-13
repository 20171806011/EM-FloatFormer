"""Run the retained CPU controls. No acquisition reads or model calls."""
import json
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from panel import (AXES,TASKS,PARENTS,ROLES,Control,capture,check,linked,oracle,
                   validate_design,witness)


def score(rows,judge):
    if judge is None:
        return dict(status='NO_VERIFIER_TRUTH',score=None)
    expected={k:judge(*k) for k in rows}
    correct={k:rows[k]==exp for k,exp in expected.items()}
    def panels(roles,charts):
        return sum(all(correct[p,r,c,t] for r in roles for c in charts for t in TASKS)
                   for p in PARENTS)
    def count(rule):
        return sum(rule(*expected[k],*rows[k]) for k in rows)
    # A tempting error: check only this diagonal; two sign reversals cancel.
    diag=sum(all(correct[p,r,c,'LAB'] for r,c in (('B','++'),('Q','--')))
             for p in PARENTS)
    counts=dict(
        answerable_sign_correct=count(lambda w,s,a,b: s!='NO_AXIS' and s==b),
        right_refusal=count(lambda w,s,a,b: s==b=='NO_AXIS'),
        false_refusal=count(lambda w,s,a,b: s!='NO_AXIS' and b=='NO_AXIS'),
        unsupported_sign=count(lambda w,s,a,b: s=='NO_AXIS' and b in ('+','-')),
        malformed=count(lambda w,s,a,b: b is None),
        right_window=count(lambda w,s,a,b: w==a),
        right_token_wrong_window=count(lambda w,s,a,b: s==b and w!=a),
        right_token_and_window=sum(correct.values()))
    # Every panel cut is scored against absolute truth including the window.
    cuts=dict(
        base_known_chart=panels(('B',),AXES[:2]),
        base_every_chart=panels(('B',),AXES),
        lab_cancel_diagonal=diag,
        fixed_prompt_sign_cross=panels(ROLES[:4],AXES[:2]),
        matched_distractors=panels(('B','NI','NQ'),AXES[:2]),
        common_rotation=panels(('B','G'),AXES[:2]),
        relocation=panels(('B','M'),AXES[:2]),
        conflicts_with_local_answers=panels(ROLES,AXES[2:4]),
        missing_chart_with_local_answers=panels(ROLES,('??',)),
        joint=panels(ROLES,AXES))
    return dict(status='SYNTHETIC_SCORED',score=dict(rows=counts,parents=cuts))


def challenge(w,run):
    roots,ledger,returned=run
    faults={}
    def must_fail(name,reason,mutant):
        try:
            linked(w,roots,ledger,mutant)
        except w.Block as e:
            check(str(e)==reason,'wrong rejection')
            faults[name]=dict(reason=reason,score=None)
        else:
            raise AssertionError('missed '+name)
    # Find two different enrolled roots with equal bytes and same question.
    seen={}
    for i,(k,f,b) in enumerate(returned):
        signature=(f.snapshot,k[2:])
        if signature in seen:
            j=seen[signature]
            _,old,wire=returned[j]
            check(old.parent is not f.parent and old.ticket!=f.ticket and b[32:]==wire[32:],
                  'invalid replay test')
            z=returned.copy()
            z[i]=(k,old,wire)
            must_fail('different_root_same_content','WRONG_ROOT',z)
            z[i]=(k,f,wire)
            must_fail('stale_return_identical_request','WRONG_CALL',z)
            break
        seen[signature]=i
    else:
        raise AssertionError('missing collision')
    # A content-changing swap is legal only under its registered role.
    lookup={k:i for i,(k,_,_) in enumerate(returned)}
    base=PARENTS[0],'B','++','Q'
    donor=PARENTS[0],'Q','++','Q'
    z=returned.copy()
    _,f,b=z[lookup[donor]]
    check(b[32:]!=z[lookup[base]][2][32:],'donor must flip')
    z[lookup[base]]=(base,f,b)
    must_fail('unplanned_donor','WRONG_ROOT',z)
    must_fail('missing_last_row','INCOMPLETE',returned[:-1])
    must_fail('repeat','DUPLICATE_OR_UNKNOWN',returned+[returned[-1]])
    return faults


def exercise(w):
    n=validate_design()
    controls={}
    for mode in ('analytical','marker','frozen_lab','wrong_window','first',
                 'presence','overrefuse','malformed'):
        run=capture(Control(mode),w)
        rows=linked(w,*run)
        report=score(rows,oracle)
        controls[mode]=report['score']
        if mode=='analytical':
            reject=challenge(w,run)
            ref_loss=score(rows,None)
            check(ref_loss['score'] is None,'ref loss not scored')
    p={k:v['parents'] for k,v in controls.items()}
    r={k:v['rows'] for k,v in controls.items()}
    check(n==112 and all(x==16 for x in p['analytical'].values()),'full control')
    check(r['analytical']['right_token_and_window']==1920,'count')
    check(p['marker']['base_every_chart']==16 and
          p['marker']['fixed_prompt_sign_cross']==0 and p['marker']['common_rotation']==0,
          'pilot baseline')
    check(p['frozen_lab']['lab_cancel_diagonal']==16 and
          p['frozen_lab']['base_known_chart']==0,'diagonal cancellation')
    check(r['wrong_window']['right_token_wrong_window']==1920,'false localization')
    check(p['first']['base_every_chart']==4 and p['first']['relocation']==0,'first slot')
    check(p['presence']['base_known_chart']==p['presence']['missing_chart_with_local_answers']==16
          and p['presence']['conflicts_with_local_answers']==0,'conflict')
    check(r['overrefuse']['false_refusal']==256,'indiscriminate')
    check(r['malformed']['malformed']==1920,'dropped malformed')
    check(all(v['joint']==0 for k,v in p.items() if k!='analytical'),'negative escaped')
    return dict(
        scope='SYNTHETIC_GRADER_ONLY',real_acquisitions=0,gpu_used=False,
        real_host=dict(required='Qwen3.5-4B native BF16 + 116x2560',launched=False,
                       receipt=None,score=None),prior_gates='UNCHANGED',
        per_control=dict(scripted_parents=16,sealed_prefixes=128,
                        distinct_waveforms=n,questions_per_seal=15,rows=1920,
                        answerable=1536,ambiguous=384),
        controls=controls,oracle_withheld_same_rows=ref_loss,invalid=reject)


if __name__=='__main__':
    print(json.dumps(exercise(witness(sys.argv[1])),sort_keys=True,indent=2))
