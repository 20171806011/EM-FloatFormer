"""Score closed V45 non-host tapes descriptively; independent adjudication remains separate."""
import sys,math
from pathlib import Path
from collections import Counter,defaultdict
import numpy as np
import dataset42 as d
def need(v,s='protocol'):
    if not v:raise ValueError(s)
def pscore(pillow):
    g=Counter(n=1);g['correct_A1']=int(pillow[0]);g['correct_A2']=int(pillow[1]);return g
def report(panel):
    tr=list(d.lines(panel/'evaluator/truth.jsonl'))
    out=dict(scope='Three frozen non-host V39-derived readers, not separate physical trials or algorithms. Only 18 independent roots.',
             validation=d.rd(panel/'evaluator/validation.json'),generation=d.rd(panel/'evaluator/generation.json'))
    dx=math.log(3.)
    for name in ('raw','compact','pre'):
        preds=list(d.lines(panel/(name+'.primary.jsonl')))
        total=Counter();by_family=defaultdict(Counter);by_cond=defaultdict(Counter)
        roots=defaultdict(list);slack=defaultdict(list);triples=defaultdict(dict)
        for r,x in zip(tr,preds,strict=True):
            need(r['uid']==x['uid'] and x['wording']==0)
            u=x['interval'];sc=x['score'];decision=x['decision'];key=r['family'];truth=key=='true'
            if decision=='A':
                need(u is not None and u[0]%128==0 and u[1]==u[0]+128 and 0<=u[0]<u[1]<=8192)
                ans='PRESENT R%02d'%(u[0]//128);m='YES'
            elif decision=='R':ans='ABSENT NONE';m='NO';need(u is None)
            elif decision=='U':ans='UNRESOLVED';m='UNRESOLVED';need(u is None)
            else:raise ValueError('unknown response')
            need((m,ans)==(x['membership'],x['answer']))
            if sc is None:need(decision=='R')
            else:
                need(math.isfinite(sc))
                need(decision==('A' if sc>=dx else ('R' if sc<=-dx else 'U')))
                slack[key].append((sc if truth else -sc)-dx)
            a1=(decision=='A' if truth else decision=='R')
            a=r['at'][r['target']]
            overlap=0 if u is None else max(0,min(a+768,u[1])-max(a,u[0]))
            a2=a1 and (not truth or overlap>=96)
            g=pscore((a1,a2))
            g['true']=int(truth);g['correct_center']=int(truth and u is not None and (a+384)//128==u[0]//128)
            g['unresolved']=int(decision=='U');g['false_admit']=int(not truth and decision=='A')
            g['no_compatible_clock']=int(sc is None)
            total.update(g);by_family[key].update(g);by_cond[r['condition']].update(g)
            roots[r['root']].append((a1,a2))
            if truth:
                q=triples[r['root'],tuple(r['world']),r['layout'],r['target']];shift=r['shift']
                need(shift not in q);q[shift]=(a2,None if u is None else u[0]//128)
        need(total['n']==1836 and len(roots)==18 and all(len(z)==102 for z in roots.values()))
        moves=Counter()
        for t in triples.values():
            need(set(t)=={0,1,2})
            q=[t[i][1]-13*i if t[i][0] else None for i in range(3)]
            moves['triples']+=1
            moves['adjacent_n']+=2;moves['extreme_n']+=1
            moves['adjacent_correct']+=sum(q[a] is not None and q[a]==q[a+1] for a in (0,1))
            moves['extreme_correct']+=int(q[0] is not None and q[0]==q[2])
            moves['triple_correct']+=int(q[0] is not None and q[0]==q[1]==q[2])
        out[name]=dict(total=total,by_family=by_family,by_condition=by_cond,physical_translation=moves,
             strict_A1_A2_roots=[sum(int(all(v[i] for v in b)) for b in roots.values()) for i in (0,1)],
             min_log_threshold_slack={k:min(v) for k,v in slack.items()})
    weights={}
    with np.load(panel/'inputs.npz',allow_pickle=False) as f:
        for k in ('main_w','ref_w'):
            w=f[k];r=w.max(-1)
            weights[k]={'n':r.size,'min_max_posterior':float(r.min()),
                        'exact_single_nonzero':int((np.count_nonzero(w,axis=-1)==1).sum())}
    out['FP32_mixing_weights']=weights
    d.emit(panel/'REPORT.json',out)
    print({n:{'a1':out[n]['total']['correct_A1'],'a2':out[n]['total']['correct_A2'],
              'roots':out[n]['strict_A1_A2_roots'],'triple':out[n]['physical_translation']['triple_correct']}
              for n in ('raw','compact','pre')})
if __name__=='__main__':report(Path(sys.argv[1]))

