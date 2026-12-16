"""Descriptive check (not a replacement for the separate, locked scorer).
Run after blind tapes are immutable. Only scalar aggregates are written.
"""
import json,math,sys
from pathlib import Path
from collections import Counter,defaultdict
import dataset42 as d
from generate44 import check
def assess(panel,reader,mode):
    truth=list(d.lines(panel/'evaluator/truth.jsonl'))
    tape=list(d.lines(panel/(reader+'.'+mode+'.jsonl')))
    check(len(tape)==len(truth) and len({t['uid'] for t in tape})==len(tape))
    cells=defaultdict(Counter);roles=defaultdict(Counter);allc=Counter()
    roots=defaultdict(list); pairs=defaultdict(list); seen=defaultdict(list)
    margins=defaultdict(list);edge=Counter()
    for y,z in zip(truth,tape,strict=True):
        check(y['uid']==z['uid'] and z['wording']==0)
        actual=mode=='primary' and y['family']=='true'
        step=y['at'][y['target']];iv=z['interval'];score=z['score'];decision=z['decision']
        if score is None:check(decision=='R')
        else:
            check(math.isfinite(score))
            expected='A' if score>=math.log(3.) else 'R' if score<=-math.log(3.) else 'U'
            check(expected==decision)
            margins[y['family']].append((1 if actual else -1)*score-math.log(3.))
        if decision=='A':
            check(len(iv)==2 and iv[0]%128==0 and iv[0]+128==iv[1] and 0<=iv[0]<8192)
            check(z['answer']=='PRESENT R%02d'%(iv[0]//128))
        else:check(iv is None and z['answer']==('ABSENT NONE' if decision=='R' else 'UNRESOLVED'))
        overlap=0 if iv is None else max(0,min(iv[1],step+768)-max(iv[0],step))
        ok=bool(overlap>=96) if actual else decision=='R'
        exact=bool(actual and iv is not None and iv[0]//128==(step+384)//128)
        if actual and ok and not exact:
            edge[(y['condition'],step%128,iv[0]//128-(step+384)//128,overlap)]+=1
        s=dict(n=1,correct=int(ok),present=int(actual),located=int(actual and ok),
               exact_center=int(exact),reject=int(not actual and decision=='R'),
               false_admit=int(not actual and decision=='A'),unresolved=int(decision=='U'),
               incompatible=int(score is None))
        allc.update(s);cells[y['condition']].update(s);roles[y['family']].update(s)
        roots[y['root']].append(ok)
        if actual:
            pairs[y['main_sha']].append((ok,tuple(iv or [])))
            seen[y['root'],tuple(y.get('world',[0,0])),y['ref_sha']].append((ok,tuple(iv or [])))
    def count(z):
        check(all(len(r)==2 for r in z.values()))
        return sum(1 for r in z.values() if all(w[0] for w in r) and r[0][1]!=r[1][1])
    return dict(total=allc,by_condition=cells,by_query=roles,n_roots=len(roots),
                strict_roots=sum(int(all(v)) for v in roots.values()),
                true_AB_pairs=[count(pairs),len(pairs)],
                true_position_swaps=[count(seen),len(seen)],
                finite_signed_min_slack_natural_log={k:min(v) for k,v in margins.items()},
                located_but_not_center=[dict(condition=c,start_mod128=mod,
                    bin_shift=dx,overlap=ov,branches=n) for (c,mod,dx,ov),n in edge.items()])
def run(home):
    report={'scope':'No-host synthetic CPU diagnostics, not an independent replication. Fixed V39 reader, no fusion.',
            'main_definition':'2 layouts * 6 queries, target interval overlap >=96; wrong control answer ABSENT NONE.',
            'cross_definition':'4 matched-world states * 2 layouts * 4 queries. Reuses 576 main pairs, same roots.',
            'preprojection':'both slots decoded from 83D features, no true clock, answer, reference identity or externally supplied phase',
            'diagnostic_limit':'No inference about the frozen host or about a universal channel. No IID interpretation of branch counts.',
            'validation':d.rd(home/'evaluator/validation.json')}
    for name,p in (('core',home),('cross',home/'cross')):
        report[name]={}
        for reader in ('raw','compact','pre'):
            for test in ('primary','wrong'):
                z=assess(p,reader,test);report[name][reader+'-'+test]=z
                print(name,reader,test,z['total']['correct'],z['total']['n'],z['strict_roots'])
    d.emit(home/'REPORT.json',report)
if __name__=='__main__':run(Path(sys.argv[1]))

