"""Optional arithmetic on a separately supplied aggregate. No model or row data."""
import json,sys
from fractions import Fraction as F
from pathlib import Path
def summary():
    raw=Path(sys.argv[1]).read_bytes()
    s=json.loads(raw);x=s['single_candidate'];per=s['preprojection_true_correct'][0]
    assert s['conditions']*s['first_roots_per_condition']==s['roots']==36
    assert s['layouts']*2==per==288
    assert per*(1+s['preprojection_false_classes'])==s['joint_decision_and_interval_agreement'][0]==1440
    assert x['covered_layouts']+x['uncovered_layouts']==s['layouts']
    assert x['covered_layouts']*2==x['true_correct_per_mode'][0]==58
    assert x['reject_correct_per_false_class_per_mode']==[58,58]
    assert s['fp32_collisions']==s['direct_bf16_rounding_collisions']==0
    return dict(provenance='aggregate arithmetic only',
      covered_layout_fraction=str(F(x['covered_layouts'],s['layouts'])),
      layouts_not_covered=x['uncovered_layouts'],per_mode_single_candidate_total=58*5,
      no_independence_assumed=True)
if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions required')
    print(json.dumps(summary(),indent=2,sort_keys=True))
