"""Independent finite cost frontier and check the scorecard as exact rationals."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json

ROOT=Path(__file__).resolve().parent
R=(None,'MATCH','CONTROL')

def proof_fixture():
    tested=0
    for n in range(1,5):
        boundary={}
        for menu in product(R,repeat=2*n):
            # Each of n linked and n forked "parents" has two matched worlds.
            # With optional choice fixed before either child, both linked
            # labels can be correct; the fork gives one hard guess or two.
            paid=sum(v is not None for v in menu)
            resolved=sum(v=='MATCH' for v in menu[n:])
            score=2*n+n+resolved
            ground=2*n+2*resolved
            cost=F(paid,2*n)
            worst=F(score,4*n);adv=F(ground,4*n)
            agree=(min(F(1),F(3,4)+cost/2),min(F(1),F(1,2)+cost))
            assert worst<=agree[0] and adv<=agree[1]
            bb=boundary.setdefault(paid,[F(0),F(0)])
            bb[0]=max(bb[0],worst);bb[1]=max(bb[1],adv)
            tested+=1
        for k,vals in boundary.items():
            assert vals==[min(F(1),F(3,4)+F(k,4*n)),min(F(1),F(1,2)+F(k,2*n))]
    return {'fixed_choice_tables':tested,'pairs_per_mode_tested':[1,2,3,4]}

def replay_numbers(p):
    t=p['per_task']; ans={}
    assert p['old_waveform_encodes']==p['eligible_old_records']==576
    assert p['sealed_memory_bytes']==34 and p['optional_right_per_forecast_bits']==1
    assert len(p['independent_archival_numerical_reference'])==8 and p['source_branches']==4
    assert p['mirrored_cases']=={'one_old_freeze_two_identical_matched_bits':288,
                                 'one_old_freeze_two_opposite_matched_bits':288}
    for q in ('A','B'):
        assert all(t[q][k]['trials']==576 for k in t[q])
        assert all(t[q][k]['correct']==576 and t[q][k]['joint_grounded_correct']==576 for k in ('cpu_budgeted','cpu_no_read'))
        assert all(t[q][k]['correct']==288 and t[q][k]['joint_grounded_correct']==96 for k in ('state_paid','state_wrong_read'))
    assert all(t['NATIVE'][k]['trials']==8 for k in t['NATIVE'])
    assert t['NATIVE']['cpu_budgeted']['correct']==8 and t['NATIVE']['state_paid']['correct']==4
    for name,info in t['FUTURE'].items():
        n=info['trials']; assert n==1152
        assert t['FUTURE_fork'][name]['trials']==t['FUTURE_link'][name]['trials']==576
        cost=F(info['read_bits'],n)
        acc=F(info['correct'],n); grounded=F(info['joint_grounded_correct'],n)
        gains=sum(F(info.get(f'forecast_n_{i}',0)*i*i + info.get(f'forecast_pos_{i}',0)*(4-4*i),4*n) for i in (0,1,2))
        assert gains==F(info['pre_brier'])
        assert acc<=min(1,F(3,4)+cost/2)
        assert grounded<=min(1,F(1,2)+cost)
        assert gains>=F(1,8)
        ans[name]={'pre_brier':str(gains),'answer_accuracy':str(acc),'grounded_accuracy':str(grounded),
                    'actual_bits_per_future':str(cost)}
    return ans
if __name__=='__main__':
    print(json.dumps({'theory_exhaustive':proof_fixture(),
                      'independently_recomputed':replay_numbers(json.loads((ROOT/'RESULT.json').read_bytes()))},
                     sort_keys=True))
