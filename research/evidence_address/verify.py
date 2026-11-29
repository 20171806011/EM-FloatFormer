#!/usr/bin/env python3
"""Audit accepted source/log/finite evidence. Does not replace re-running Lean."""
from pathlib import Path
import hashlib,json,re
ROOT=Path(__file__).resolve().parents[2]
P=ROOT/'research/evidence_address'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()

def main():
    sources=[P/f for f in ['Core.lean','RandomAccess.lean','Search.lean']]
    inherited=ROOT/'research/probe_backtracking/GaussianProbe.lean'
    expected=[]
    for p in [inherited]+sources:
        s=p.read_text()
        assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',s,re.M),p
        expected+=re.findall(r'^#print axioms (\S+)',s,re.M)
    log=(P/'evidence/lean-final.log').read_text()
    assert not re.search(r'sorryAx|Lean\.ofReduceBool|error:',log)
    assert 'Lean (version 4.24.0' in log
    assert 'Mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7' in log
    exits=dict(re.findall(r'^Exit (\w+): (\d+)$',log,re.M))
    assert exits=={m:'0' for m in ['GaussianProbe','Core','RandomAccess','Search']},exits
    lines=re.findall(r"^'([^']+)' (depends on axioms: \[[^\]]*\]|does not depend on any axioms)$",log,re.M)
    assert len(lines)==len(expected)==45 and sorted(n for n,_ in lines)==sorted(expected)
    allowed={'propext','Classical.choice','Quot.sound'}
    for n,tail in lines:
        if 'depends on axioms:' in tail:
            axioms={x.strip() for x in tail.split('[',1)[1][:-1].split(',') if x.strip()}
            assert axioms<=allowed,(n,axioms)
    assert dict(lines)['EvidenceAddress.xor_miss_determines_content']=='does not depend on any axioms'
    data=json.loads((P/'evidence/experiment.json').read_text())
    assert data['status']=='PASS' and data['seed']==2026113001
    f=data['finite_checks'];j=f['joint_encoder_checks']
    assert j['encoder_path_pairs']==36864 and j['max_hit']<=j['proved_upper']
    assert f['integer_budget_checks']==108 and f['exact_zero_read_optimum']['error']==5/16
    for row in data['coarse_address']:
        assert row['raw_calls_total']==row['trials']*row['raw_calls_per_trial']
        assert row['raw_calls_per_trial']==sum(n*q for n,q in row['phase_schedule'])+row['fresh_final_calls']
        assert row['analytic_error_upper']<=row['loose_error_target']
        assert row['raw_calls_per_trial']<=row['deterministic_cost_upper']
    controls=data['same_eight_call_controls']
    assert {r['raw_calls_per_trial'] for r in controls if r['protocol']!='full_content'}=={8}
    for r in controls:
        assert r['raw_calls_total']==r['trials']*r['raw_calls_per_trial']
    for key in ['one_shot_false_positive_controls','crosstalk_controls']:
        for r in data[key]:assert r['raw_calls_total']==r['trials']*r['calls_per_trial']
    history=[]
    for i in [1,2,3]:
        lp=P/f'evidence/lean-attempt{i}.log';s=lp.read_text()
        assert re.search(r'^Exit \w+: [1-9]',s,re.M)
        history.append({'attempt':i,'status':'REJECTED','log':str(lp.relative_to(ROOT)),
            'sha256':sha(lp),'errors':re.findall(r'^.*error:.*$',s,re.M),
            'generated_sorryAx_present':'sorryAx' in s})
    watched=[inherited]+sources+[P/f for f in ['check.sh','experiment.py','verify.py','requirements.txt']]
    out={'status':'PASS','baseline':'4cb53b06884b4f37e94c91902df390a8c65ffbca',
      'lean':'4.24.0','mathlib':'f897ebcf72cd16f89ab4577d0c826cd14afaafc7',
      'new_axiom_outputs':39,'inherited_axiom_outputs':6,'total_axiom_outputs':45,
      'module_exit_codes':exits,'axiom_whitelist':sorted(allowed),'source_sha256':{str(p.relative_to(ROOT)):sha(p) for p in watched},
      'accepted_log_sha256':sha(P/'evidence/lean-final.log'),
      'experiment_sha256':sha(P/'evidence/experiment.json'),'finite_encoder_path_pairs':36864,
      'integer_budget_cases':108,'rejected_attempts':history,
      'scope':'Kernel-checked components plus written operational proof; synthetic controls only.',
      'round_status':'Freeze after publication; no follow-up task.'}
    (P/'evidence/acceptance.json').write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')
    (P/'evidence/axioms.txt').write_text('\n'.join("'%s' %s"%(n,t) for n,t in lines)+'\n')
    print(json.dumps({'status':'PASS','new':39,'inherited':6,'total':45,
      'finite_encoder_path_pairs':36864,'integer_budget_cases':108,'accepted_modules':exits},sort_keys=True))
if __name__=='__main__':main()
