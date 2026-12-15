#!/usr/bin/env python3
"""No-refit V39-only paired output audit using signed-off public rows.
Raw output IDs differ only if the output changed. Equality of output IDs
does not imply an input collision or a specific internal mechanism."""
from pathlib import Path
from collections import Counter,defaultdict
import sys,json,io,tarfile
from hashlib import sha256
from archive_audit import take,raw_archive,FILES

def audit(root):
    ps='v39-host/run/'
    pred,truth,protocol,seal=take(root,'v39h',ps+'pred.jsonl',ps+'truth.json',ps+'protocol.json',ps+'final_seal.json')
    with tarfile.open(fileobj=io.BytesIO(raw_archive(root,'v39h')),mode='r:xz')as t:
        for key,name in [('pred','pred.jsonl'),('truth','truth.json')]:
            assert sha256(t.extractfile(ps+name).read()).hexdigest()==seal[key]
        code=t.extractfile('v39-host/runtime39.py').read().decode()
    assert 'for j in (0,1):ask(\'r\'+str(j),0,(0,1,2,3),[j]*8)' in code
    assert "ask('rn',0,(0,1),neg,True)" in code and "ask('rt',1,(0,1),query_plan)" in code
    assert "ask('rn',1,(0,1),neg)" in code and 'neg=[2+i for i in query_plan]'in code
    assert protocol['qids']['Matching region:']!=protocol['qids']['Reference bin:']
    count=defaultdict(Counter);changes=defaultdict(set);natives=defaultdict(set)
    by_cond=defaultdict(lambda:defaultdict(Counter));seen=set();examples={}
    def allowed(at):return {u for u in range(64) if min(128*(u+1),at+768)-max(u*128,at)>=96}
    def pair(kind,idx,layout,u,v,A,B,keys):
        assert A and B and not A&B
        c=count[kind];c['pairs']+=1
        changed=u['id']!=v['id']
        c['native_id_changed']+=changed;c['same_native_id']+=not changed
        c['both_invalid']+=not u['valid']and not v['valid']
        c['changed_but_both_invalid']+=changed and not u['valid']and not v['valid']
        c['both_valid']+=u['valid']and v['valid']
        c['both_correct']+=u['value']in A and v['value']in B
        c['one_or_more_correct']+=u['value']in A or v['value']in B
        by_cond[idx[0]][kind]['total']+=1
        by_cond[idx[0]][kind]['id_changed']+=changed
        if changed:changes[kind].add(idx)
        if u['value']in A and v['value']in B:natives[kind].add(idx)
        key=kind+('_different' if changed else '_same')
        if key not in examples:
            examples[key]=dict(condition=idx[0],mother=idx[1],layout=layout,fields=keys,
                ids=[u['id'],v['id']],valid=[u['valid'],v['valid']],both_correct=u['value']in A and v['value']in B)
    for r,t in zip(pred,truth,strict=True):
        idx=(r['condition'],r['m'])
        assert idx==(t['condition'],t['m'])and idx not in seen
        seen.add(idx);target=idx[1]%2
        assert r['stores']==r['after'] and len(r['stores'])==4
        for l,o in enumerate(r['outputs']):
            at=t['truth'][l]['at']
            pair('two_true_targets',idx,l,o['r0:0'],o['r1:0'],allowed(at[0]),allowed(at[1]),['r0:0','r1:0'])
            if l>1:continue
            for wording,k in enumerate(['r%d:0'%target,'rt:1']):
                name='present_absent_prompt_%d'%wording
                h='rn:%d'%wording
                pair(name,idx,l,o[k],o[h],allowed(at[target]),{-1},[k,h])
    assert len(seen)==72
    for kind,c in count.items():
        c['mothers_with_any_id_change']=len(changes[kind])
        c['mothers_with_any_both_correct']=len(natives[kind])
    return dict(scope='V39 host only, not V42, post-hoc matched output diagnostics, no new credits',
        source=FILES['v39h'],condition_mothers=len(seen),totals=count,per_condition=by_cond,examples=examples,
        present_absent_mothers_with_any_change=len(changes['present_absent_prompt_0']|changes['present_absent_prompt_1']),
        cannot_establish=['input byte collision','causal semantics','V42 performance'])
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    print(json.dumps(audit(Path(sys.argv[1])),ensure_ascii=False,indent=2,sort_keys=True))
