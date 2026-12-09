"""Strict parse, separated detector/readout targets; recount saved generation (no server)."""
import json,re
from collections import Counter
from pathlib import Path
from infer import SYS,text,asks
def load(a):return json.loads(Path(a).read_text())
def parse(s):
    x=re.fullmatch(r'([AB])@([0-9]{2})',s.strip(),re.ASCII)
    return (x[1],x[2]) if x else (None,None)
def hit(a,b):
    x=parse(a);g=parse(b)
    return dict(label=x[0]==g[0],tile=x[1]==g[1],full=x==g)
def audit():
    f=load('fixtures.json'); oo=[json.loads(l) for l in open('outputs.jsonl')]; outputs={}
    for o in oo:
        ms=o['messages'];assert len(ms)==2 and ms[0]==dict(role='system',content=SYS) and ms[1]['role']=='user'
        t=ms[1]['content'];assert t not in outputs;outputs[t]=o['answer']
    assert set(outputs)==set(asks(f))
    ix={(r['id'],r['world']):r for r in f['states']}
    sm={};by={}; transitions=[];worlds=[];terms=Counter(o['finish'] for o in oo)
    def add(id,stage,arm,target,flags):
        for counter in (sm.setdefault(stage,{}).setdefault(arm,{}).setdefault(target,Counter()),
                        by.setdefault(id,{}).setdefault(stage,{}).setdefault(arm,{}).setdefault(target,Counter())):
            counter['n']+=1
            for k,v in flags.items():counter[k]+=int(v)
    def pair(vals,truth):
        hs=[hit(a,b) for a,b in zip(vals,truth)]
        return dict(both_labels=all(h['label'] for h in hs),both_tiles=all(h['tile'] for h in hs),
                    both_full=all(h['full'] for h in hs),valid_format_fields=sum(parse(x)!=(None,None) for x in vals),
                    correct_labels=sum(h['label'] for h in hs),correct_tiles=sum(h['tile'] for h in hs))
    for r in ix.values():
        obs=r['read'];ans=[outputs[text(obs,q)] for q in range(2)]
        worlds.append(dict(id=r['id'],world=r['world'],truth=r['truth'],read=obs,snapshot=ans))
        for arm,vals in [('typed_reference',obs),('snapshot',ans)]:
            for target in ('truth','read'):
                add(r['id'],'before',arm,target,pair(vals,r[target]))
    for e in f['edges']:
        id=e['id'];old=ix[id,e['old']];new=ix[id,e['new']];k=e['key'];rev=(k,e['patch'])
        direct=[*old['read']];direct[k]=e['patch'];assert direct==new['read']
        oldout=[outputs[text(old['read'],q)] for q in range(2)]
        snap=[outputs[text(direct,q)] for q in range(2)]
        hist=[outputs[text(old['read'],q,rev)] for q in range(2)]
        transitions.append(dict(id=id,old=e['old'],new=e['new'],key=k,
                                before=oldout,after_snapshot=snap,after_history=hist))
        for arm,before,after in [('typed_reference',old['read'],direct),('snapshot',oldout,snap),('history',oldout,hist)]:
            for target in ('truth','read'):
                flags=pair(after,new[target]);changed=hit(after[k],new[target][k]);unchanged=hit(after[1-k],new[target][1-k])
                for label,fields in [('updated',changed),('untouched',unchanged)]:
                    for suffix,yes in fields.items():flags[label+'_'+suffix]=yes
                flags.update(both_full_old_and_new=flags['both_full'] and pair(before,old[target])['both_full'],
                             untouched_full_old_and_new=unchanged['full'] and hit(before[1-k],old[target][1-k])['full'])
                add(id,'edge',arm,target,flags)
    return dict(aggregates=sm,by_parent=by,generations=dict(unique_prompts=len(outputs),finish=dict(terms),
            strict_invalid=sum(parse(s)==(None,None) for s in outputs.values())),
            provenance=dict(inputs=len(f['inputs']),worlds=len(worlds),edges=len(transitions),
            no_change_in_edited_read=sum(ix[e['id'],e['old']]['read'][e['key']]==e['patch'] for e in f['edges'])),
            worlds=worlds,edge_responses=transitions)
if __name__=='__main__':
    Path('scores.json').write_text(json.dumps(audit(),indent=2)+'\n')
