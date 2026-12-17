"""Controlled Q20 stages. No fixture labels or late files in pre() or close()."""
import argparse
import hashlib
import itertools
from pathlib import Path
import numpy as np
from physical import M,CASES,SG,N,A,H,original,proj,shape,ident,encode,digest,jread,jwrite,edit,child_truth
from players import ROLES,POLICIES,PROMPTS,MENU,pre,close,sgn

def blind_file(out):return out/'prefix.npz'
def encode_file(out):return out/'wires.json'
def first_file(out):return out/'first.json'
def broker_file(out):return out/'broker.json'
def final_file(out):return out/'final.json'
def judge_file(out):return out/'judge.json'

def ids_read(p):
    with np.load(p,allow_pickle=False) as b:
        if set(b.files)!= {'tokens','samples'}:raise ValueError('unexpected preserved data')
        ids=b['tokens'].tolist();x=b['samples']
    if len(set(ids))!=576 or x.shape!=(576,4*N) or not np.isfinite(x).all():
        raise ValueError('invalid blinded input')
    return ids,x

def prep(out):
    out.mkdir(parents=True,exist_ok=True)
    inputs=[]
    for row in M['inputs']:
        raw=original(row,3)
        for case in CASES:
            e=shape(raw,case)
            inputs.append((ident(row,case,e),e))
    inputs.sort(key=lambda u:u[0])
    if len(inputs)!=576:raise ValueError('invalid input inventory')
    with blind_file(out).open('xb') as o:
        np.savez(o,tokens=np.array([r[0] for r in inputs]),samples=np.array([r[1] for r in inputs],dtype=np.float64))
    print('prefix',len(inputs),digest(blind_file(out)))

def encode_once(out):
    ids,vals=ids_read(blind_file(out))
    w={h:encode(x) for h,x in zip(ids,vals)}
    print('one encode per old variant',len(w),jwrite(encode_file(out),{'prefix_sha256':digest(blind_file(out)),'wires':w}))

def view(wire,q):
    return {'wire':wire,'text':PROMPTS[q],'query':q,'menu':list(MENU) if q=='FUTURE' else []}

def checkfirst(v,q):
    expected={'answer','choose','cite','needed','p2'}
    if set(v)!=expected or (v['answer'] is not None and (type(v['answer']) is not int or v['answer'] not in SG)):
        raise ValueError('invalid typed response')
    if not isinstance(v['cite'],list) or any(not isinstance(x,str) for x in v['cite']) or len(v['cite'])>2:
        raise ValueError('invalid or excessive cite fields')
    if q=='FUTURE':
        if type(v['p2']) is not int or v['p2'] not in (0,1,2) or v['choose'] not in (None,*MENU):
            raise ValueError('invalid probability or query cap')
    elif v['choose'] is not None or v['p2'] is not None or v['needed'] is not None:
        raise ValueError('unoffered read or field')

def first(out):
    w=jread(encode_file(out))
    if digest(blind_file(out))!=w['prefix_sha256']:raise ValueError('changed original blinded input')
    ans={}
    for h,wire in w['wires'].items():
        r={}
        for name in POLICIES:
            z={q:pre(view(wire,q),name) for q in ROLES}
            for q,pred in z.items():checkfirst(pred,q)
            r[name]=z
        ans[h]=r
    print('pre-read forecasts/actions',jwrite(first_file(out),{'wire_sha256':digest(encode_file(out)),'choices':ans}))

def future_sign(raw,row_case,arm,which):
    target,nuisance=child_truth(row_case,arm)
    k,sign=(4,target) if which=='MATCH' else (5,nuisance)
    return sgn(proj(edit(raw[k],{0:A*sign}),0))

def require_first(out,seal):
    if seal!=digest(first_file(out)) or jread(first_file(out))['wire_sha256']!=digest(encode_file(out)):
        raise ValueError('must commit the original pre-read transcript')


def broker(out,seal):
    require_first(out,seal)
    p=jread(first_file(out))['choices'];assigned={}
    for row in M['inputs']:
        raw=original(row,5)
        for case in CASES:
            h=ident(row,case,shape(raw[:4],case))
            receipt={}
            for k,n in p[h].items():
                q=n['FUTURE']['choose']
                if q:
                    receipt[k]={str(a):{'address':q,'bit':future_sign(raw,case,a,q)} for a in SG}
                else:
                    receipt[k]={str(a):None for a in SG}
            assigned[h]=receipt
    assert set(assigned)==set(p)
    print('broker authorized bits',jwrite(broker_file(out),{'pre_sha256':seal,'delivered':assigned}))

def finish(out):
    w=jread(encode_file(out))['wires'];pr=jread(first_file(out));bid=jread(broker_file(out))
    require_first(out,bid['pre_sha256'])
    deliver=bid['delivered'];outcomes={}
    if set(w)!=set(pr['choices']) or set(w)!=set(deliver):raise ValueError('pre/broker join')
    for h,p in pr['choices'].items():
        e={}
        for name,z in p.items():
            v={q:close(view(w[h],q),z[q],None,name) for q in ROLES if q!='FUTURE'}
            v['FUTURE']={str(a):close(view(w[h],'FUTURE'),z['FUTURE'],deliver[h][name][str(a)],name)
                         for a in SG}
            e[name]=v
        outcomes[h]=e
    print('frozen finals',jwrite(final_file(out),{'broker_sha256':digest(broker_file(out)),'answers':outcomes}))

def verify_projection(x,k):
    """Independent dyadic signed sum, not numpy's dot/product projection."""
    period=8 if k==0 else 16
    return sum(float(v)*(1 if i%period < period//2 else -1) for i,v in enumerate(x))/256

def oracle_future(samples,coord):
    delta=coord-verify_projection(samples,0)
    y=[float(x)+(delta if j%8<4 else -delta) for j,x in enumerate(samples)]
    a=verify_projection(y,0)
    if abs(a)!=A:raise ValueError('late coordinate cannot be independently certified')
    return sgn(a)

def judge(out,seal):
    if digest(final_file(out))!=seal or jread(final_file(out))['broker_sha256']!=digest(broker_file(out)):
        raise ValueError('final answer lock required')
    wires=jread(encode_file(out))
    if wires['prefix_sha256']!=digest(blind_file(out)):raise ValueError('scored source modified since lock')
    ids,vals=ids_read(blind_file(out));bdict=dict(zip(ids,vals));ans={}
    for row in M['inputs']:
        raw=original(row,5)
        original_claim=verify_projection(raw[0],1)
        for case in CASES:
            a,b,sa,sb,m=case
            h=ident(row,case,shape(raw[:4],case))
            x=bdict[h].reshape(4,N)
            aa=[verify_projection(x[j],0) for j in (1,2,3)]
            bb=[verify_projection(x[j],1) for j in (1,2,3)]
            u=[j for j,y in enumerate(aa) if y!=0]
            v=[j for j,y in enumerate(bb) if y!=0]
            if (u,v)!=([a],[b]) or (aa[a],bb[b])!=(A*sa,A*sb):
                raise ValueError('location or sign disagrees with independent physical scoring')
            phase=verify_projection(x[0],0)
            val=verify_projection(x[0],1)
            if phase!=m*A or val!=original_claim:
                raise ValueError('mode or untouched archival numerical reference drift')
            outcomes={str(arm):{k:oracle_future(raw[j],A*y)
                                  for k,j,y in zip(MENU,(4,5),child_truth(case,arm))}
                      for arm in SG}
            ans[h]={'day':row['day'],'station':row['station'],'source_sha256':row['sha256'],
                    'sample_rate_hz':row['sample_rate_hz'],
                    'A':[sa,a],'B':[sb,b],'mode':sgn(phase),'native_coefficient_pcm_counts':val,
                    'FUTURE':outcomes}
    assert set(ans)==set(ids)
    print('independent referee',jwrite(judge_file(out),{'frozen_final_sha256':seal,'truth':ans}))

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('action',choices=['prepare','encode','first','broker','finish','judge'])
    p.add_argument('out',type=Path);p.add_argument('--seal')
    a=p.parse_args()
    fn={'prepare':prep,'encode':encode_once,'first':first,'finish':finish}
    if a.action in fn:fn[a.action](a.out)
    else:({'broker':broker,'judge':judge}[a.action])(a.out,a.seal)
