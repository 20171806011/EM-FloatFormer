"""Independent split/feature/audit receipt. No model import, no parameter access, no fitting."""
import argparse,itertools,json,sys,hashlib
from pathlib import Path
from collections import Counter,defaultdict
import numpy as np
from factory49 import C,SPLIT_N,NAMES
def req(x,msg='V49 split/shape'):
    if not x:raise ValueError(msg)
def dr(p):
    return [json.loads(l) for l in p.read_text().splitlines()]
def h(x):return hashlib.sha256(x).hexdigest()
def verify_plan(path):
    z=dr(path)
    keys=('partition','condition','ordinal')
    req(all(set(p)==set(keys) for p in z))
    eq={tuple(row[k] for k in keys) for row in z}
    want={(a,b,c) for a,n in SPLIT_N.items() for b in C for c in range(n)}
    req(len(z)==len(eq)==len(want)==378 and eq==want)
    return {split:sum(x['partition']==split for x in z) for split in SPLIT_N}
def arrays(root):
    actual=('uid','hi','ri','main_x','main_w','ref_x','ref_w')
    with np.load(root/'inputs.npz',allow_pickle=False) as f:
        req(set(f.files)==set(actual))
        ar={k:f[k] for k in actual}
    v={'main_x':(6,2,3,12,83),'main_w':(6,2,3),'ref_x':(3,1,3,12,83),'ref_w':(3,1,3)}
    req(len(set(ar['uid']))==18 and ar['hi'].dtype==ar['ri'].dtype=='u1')
    for k,t in v.items():req(ar[k].shape==t and ar[k].dtype=='<f4' and np.isfinite(ar[k]).all(),k)
    req(set(zip(ar['hi'],ar['ri']))==set(itertools.product(range(6),range(3))))
    for k in ('main_w','ref_w'):req(np.all(ar[k]>=0) and np.allclose(ar[k].sum(axis=-1),1.0,rtol=0,atol=2.e-7))
    return ar
def inspect(first,second,role=None):
    ar=arrays(first)
    z=dr(second/'answers.jsonl');fp,=dr(second/'fingerprints.json')
    req(len(z)==18 and ar['uid'].tolist()==[q['uid'] for q in z])
    req(len({tuple(q[k] for k in ('partition','condition','ordinal','root')) for q in z})==1)
    req({(tuple(q['history']),q['ref_content']) for q in z}==
        {(hist,ref) for hist in itertools.permutations(range(3),2) for ref in range(3)})
    req(len(fp['wave'])==6 and len(fp['ref'])==len(fp['code'])==3)
    req(len(set(fp['wave']))==6 and len(set(fp['ref']))==len(set(fp['code']))==3)
    if role: req(z[0]['partition']==role, 'wrong data role')
    public_raw=[defaultdict(set),defaultdict(set)]
    cross=[defaultdict(Counter) for _ in range(4)]
    for i,q in enumerate(z):
        hi,ri=int(ar['hi'][i]),int(ar['ri'][i])
        req((hi,ri)==(q['hi'],q['ri']))
        p,r=q['history'],q['ref_content']
        target='P' if r==p[0] else 'Q' if r==p[1] else 'ABSENT'
        req(q['answer']==target and q['class_id']==NAMES.index(target))
        H=h(ar['main_x'][hi].tobytes()+ar['main_w'][hi].tobytes())
        R=h(ar['ref_x'][ri].tobytes()+ar['ref_w'][ri].tobytes())
        both=[h(ar['main_x'][hi,k].tobytes()+ar['main_w'][hi,k].tobytes()) for k in (0,1)]
        for hside in (0,1):public_raw[hside][p[hside]].add(both[hside])
        for d,k in zip(cross,(H,R,(both[0],R),(both[1],R)),strict=True):d[k][target]+=1
    counts=Counter(q['answer'] for q in z)
    req(counts==dict.fromkeys(NAMES,6))
    upper=[sum(max(c.values()) for c in t.values()) for t in cross]
    req(upper[:2]==[6,6],'history=only / reference=only leakage')
    # Do not assert 12/18 on real projected windows if existing global
    # estimator leaked natural features between slots. Count it in place.
    diff=sum(int(len(v)>1) for bank in public_raw for v in bank.values())
    sample=dict(partition=z[0]['partition'],condition=z[0]['condition'],ordinal=z[0]['ordinal'],
                structural_counts=counts,feature_upper_history_ref_slotP_slotQ=upper,
                feature_slot_groups_with_cross_effect=diff,n=18)
    return sample,fp
def main(plan,features,labels,role,history,out,allow_partial):
    ans=verify_plan(plan)
    if role=='smoke':
        homes=[f'smoke-{k}' for k in range(2)]
    else:
        homes=[f'{role}-{c}-{i:02d}' for c in C for i in range(SPLIT_N[role])]
    existing={p.name for p in features.iterdir() if p.is_dir()}
    roots=sorted(existing)
    req(existing<set(homes) if allow_partial and len(existing)<len(homes) else existing==set(homes))
    req(existing=={p.name for p in labels.iterdir() if p.is_dir()})
    req(len(roots)>0)
    old={k:set() for k in ('wave','ref','code','root')}
    for p in history:
        for q in dr(p):
            for k,f in [('wave','main_sha'),('ref','ref_sha'),('code','code_sha'),('root','root')]:
                if f in q:old[k].add(q[f])
    seen={k:set() for k in old}
    records=[];joint=Counter()
    for a in roots:
        s,f=inspect(features/a,labels/a,role)
        records.append(s);joint[s['condition']]+=1
        expected=f"{role}-{s['condition']}-{s['ordinal']:02d}"
        if role!='smoke':req(a==expected,'manifest role metadata mismatch')
        f['root']=[f['root']]
        for k,items in f.items():
            v=set(items)
            req(len(items)==len(v) and not v&(seen[k]|old[k]),'same root, capture or payload identity; stop and retain failure')
            seen[k].update(v)
    rep=dict(scope='mechanics only, excluded from evaluation' if role=='smoke' else 'privileged, prepared data audit, not a classifier result',
           role=role,planned_roles=ans,verified_roots=len(roots),condition_counts=joint,
           new_uniques={k:len(v) for k,v in seen.items()},old_unique_checked={k:len(v) for k,v in old.items()},
           records=records)
    with out.open('x') as f:json.dump(rep,f,indent=2,sort_keys=True,allow_nan=False);f.write('\n')
    print(json.dumps({k:v for k,v in rep.items() if k!='records'},sort_keys=True))
if __name__=='__main__':
    p=argparse.ArgumentParser()
    for k in ('plan','features','labels','out'):p.add_argument('--'+k,required=True,type=Path)
    p.add_argument('--role',required=True,choices=('smoke',*SPLIT_N))
    p.add_argument('--history',action='append',default=[],type=Path,
          help='Prior private truth ledger, or previous approved split truth ledger, read for collision only')
    p.add_argument('--allow-partial',action='store_true')
    a=p.parse_args();main(a.plan,a.features,a.labels,a.role,a.history,a.out,a.allow_partial)

