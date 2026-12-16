"""Descriptive audit of already-sealed numeric tapes. No comparison feedback to the host."""
from pathlib import Path
from collections import Counter,defaultdict
from math import log,isfinite
import sys
import dataset42 as d
def need(b):
    if not b:raise ValueError('bad numeric tape')
def read(p):return list(d.lines(p))
def run(p):
    tr=read(p/'evaluator/content.jsonl');ad=read(p/'evaluator/address.jsonl')
    s=dict(construction=d.rd(p/'evaluator/fixture_receipt.json'),validation=d.rd(p/'evaluator/validation.json'),
           limitation='Four small synthetic construction roots and one V39 readout family; no host, real RF, or general success rate.')
    for reader in ('raw','compact','pre'):
        z={}
        for k in ('content','wrong_mother','noise_main'):
            tape=read(p/(reader+'.'+k+'.jsonl'));n=Counter();roots=defaultdict(list);scores=defaultdict(list)
            for a,b in zip(tr,tape,strict=True):
                need(a['uid']==b['uid'])
                expected=a['answer'] if k=='content' else 'ABSENT'
                good=b['answer']==expected
                roots[a['root']].append(good)
                sc=b['score']; action=b['decision']
                if sc is None:need(action=='R')
                else:
                    need(isfinite(sc))
                    need(action==('A' if sc>=log(3.) else 'R' if sc<=-log(3.) else 'U'))
                    scores[expected].append((sc if expected!='ABSENT' else -sc)-log(3.))
                n.update(total=1,correct=int(good),admitted_P=int(b['answer']=='P'),admitted_Q=int(b['answer']=='Q'),
                         rejected=int(b['answer']=='ABSENT'),unresolved=int(action=='U'),no_compatible_clock=int(sc is None))
            need(n['total']==36 and len(roots)==2 and all(len(v)==18 for v in roots.values()))
            z[k]={'counts':n,'strict_roots':sum(int(all(u)) for u in roots.values()),'minimum_log_threshold_slack':{k:min(v) for k,v in scores.items()}}
        tape=read(p/(reader+'.address.jsonl'));sums=Counter()
        for a,b in zip(ad,tape,strict=True):
            need(a['uid']==b['uid'])
            correct=sum(int(a['clock'][name]==bin) for name,bin in zip(a['slot_order'],b['chronological_bins'],strict=True))
            sums.update(history_total=1,history_both_exact=int(correct==2),slot_total=2,slot_exact=correct)
        need(sums['history_total']==6)
        z['address_numeric']=sums;s[reader]=z
    d.emit(p/'REPORT.json',s)
    for v in ('raw','compact','pre'):
        print(v,{a:(b['counts']['correct'],b['counts']['total']) if 'counts' in b else
              (b['history_both_exact'],b['history_total']) for a,b in s[v].items()})
if __name__=='__main__':run(Path(sys.argv[1]))

