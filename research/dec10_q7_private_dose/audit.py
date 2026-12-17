"""Blind and sealed controlled-dose fixture. Bundled records are synthetic."""
import argparse
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import json
import random

ROLES=('copy_same','copy_changed','live_same','live_changed')
def dump(obj):return json.dumps(obj,sort_keys=True,separators=(',',':'),allow_nan=False)+'\n'
def read(p):return json.loads(p.read_bytes())
def digest(p):return sha256(p.read_bytes()).hexdigest()

def emit(p,obj):
    with p.open('x',encoding='utf-8') as f:f.write(dump(obj))
    return digest(p)

def flip(rng,p):
    return -1 if rng.randrange(p.denominator)<p.numerator else 1

def fixture(out,seed,n,profile,xi):
    rng=random.Random(seed); a=F(1,2)
    rho,eta={'rare_loud':(F(1,16),F(1,2)),'spread_soft':(F(1,2),F(1,16))}[profile]
    rows=[];truth=[]
    for i in range(n):
        j=flip(rng,rho)==-1
        role=rng.randrange(4)
        copy=role in (0,1); same=role in (0,2)
        s0=rng.choice((-1,1)); s1=s0 if same else -s0
        x=s0*flip(rng,(1-a)/2)
        nf=j and not copy and flip(rng,eta)==-1
        y=x if copy else s1*(-1 if nf else 1)
        z=s1*flip(rng,xi)
        k=f'{profile}-{i}'
        rows.append({'id':k,'j':j,'x':x,'y':y,'z':z})
        truth.append({'id':k,'copied':copy,'s0':s0,'s1':s1,'true_private_flip':nf})
    out.mkdir(parents=True,exist_ok=True)
    plan={'source_mode':'SYNTHETIC','rho':str(rho),'eta':str(eta),'xi':str(xi),'a':str(a),
          'n':n,'profile':profile,'seed':seed,'known_slice':True}
    emit(out/'plan.json',plan)
    emit(out/'blind.json',{'source_mode':'SYNTHETIC','trials':rows})
    emit(out/'sealed.json',{'source_mode':'SYNTHETIC','trials':truth})

def validate_plan(p):
    assert set(p)=={'source_mode','rho','eta','xi','a','n','profile','seed','known_slice'}
    assert p['source_mode'] in ('SYNTHETIC','PHYSICAL_CONTROLLER_EXPORT')
    r,e,q,a=map(F,[p[k] for k in ('rho','eta','xi','a')])
    assert 0<r<1 and 0<e<=F(1,2) and 0<=q<=F(1,2) and 0<a<=1
    assert type(p['known_slice']) is bool and type(p['n']) is int and p['n']>0
    if p['known_slice']: assert a==F(1,2)
    return r,e,q,a

def blind_read(plan,b):
    assert set(b)=={'source_mode','trials'} and b['source_mode']==plan['source_mode']
    assert len(b['trials'])==plan['n']
    x={}
    for y in b['trials']:
        assert set(y)=={'id','j','x','y','z'} and type(y['j']) is bool
        assert all(type(y[k]) is int and y[k] in (-1,1) for k in ('x','y','z'))
        assert y['id'] not in x
        x[y['id']]=y
    return x

def commit(plan_path,blind_path,target):
    plan=read(plan_path);r,e,q,a=validate_plan(plan)
    sr=blind_read(plan,read(blind_path));n=plan['n']
    sel=[x for x in sr.values() if x['j']];nom=[x for x in sr.values() if not x['j']]
    h=lambda x:x['x']!=x['y']
    m=sum(h(x) and x['x']==x['z'] for x in sel)
    fp=sum(h(x) and x['x']!=x['z'] for x in sel)
    nm=sum(h(x) for x in nom)
    lminus=F(nm,n)/(1-r)
    pE=F(m,n)/r
    est=(pE-q*(1-e)*lminus)/((1-q)*e)
    fixed=(pE-q*(1-e)/4)/((1-q)*e) if plan['known_slice'] else None
    observed_v=F(sum(x['x']*x['z'] for x in sr.values()),n)
    qZ=1-2*q
    four=None
    if qZ>0:
        plus=(1+observed_v/qZ)/2
        cplus=plus-est
        cminus=1-plus-lminus
        cm=cplus+cminus; lm=est+lminus
        dc=(cplus-cminus)/a;dl=(est-lminus)/a
        four=[(cm+dc)/2,(cm-dc)/2,(lm+dl)/2,(lm-dl)/2]
    obj={'plan_sha256':digest(plan_path),'blind_sha256':digest(blind_path),
         'mode':plan['source_mode'],'profile':plan['profile'],'xi':plan['xi'],
         'n':n,'n_sel_observed':len(sel),'n_nom_observed':len(nom),
         'n_sel_expected':str(n*r),'intended_dose_expected':str(n*r*e),
         'effective_information_scale':str(n*r*e*e/(e+q)),
         'sel_event_XeqZ_YneqX':m,'sel_event_XneqZ_YneqX':fp,'nom_event_XneqY':nm,
         'theta_HT_known_slice':float(fixed) if fixed is not None else None,
         'theta_HT_estimated_nuisance':float(est),
         'four_HT_estimated_nuisance':None if four is None else dict(zip(ROLES,map(float,four))),
         'eligible_model_outputs':qZ>0 and bool(nom) and bool(sel),
         'qualification_note':'Not individual provenance or proof of calibration; no simplex clipping.'}
    print(emit(target,obj))

def adjudicate(plan_path,blind_path,commit_path,sealed_path,token):
    plan=read(plan_path);validate_plan(plan)
    tx=read(commit_path)
    assert token==digest(commit_path) and tx['plan_sha256']==digest(plan_path) and tx['blind_sha256']==digest(blind_path)
    b=blind_read(plan,read(blind_path))
    seal=read(sealed_path)
    assert set(seal)=={'source_mode','trials'} and seal['source_mode']==plan['source_mode']
    rows={}
    for r in seal['trials']:
        assert set(r)=={'id','copied','s0','s1','true_private_flip'} and r['id'] not in rows
        assert all(type(r[k]) is bool for k in ('copied','true_private_flip'))
        assert all(type(r[k]) is int and r[k] in (-1,1) for k in ('s0','s1'))
        rows[r['id']]=r
    assert set(b)==set(rows)
    count={r:0 for r in ROLES};theta=0;pert=0;bad=0
    for k,t in rows.items():
        row=b[k];cp=t['copied'];nf=t['true_private_flip']
        count[('copy' if cp else 'live')+('_same' if t['s0']==t['s1'] else '_changed')]+=1
        theta+=(not cp) and row['x']==t['s1']
        pert+=nf;bad+=nf and (cp or not row['j'])
        bad+=row['y']!=(row['x'] if cp else t['s1']*(-1 if nf else 1))
    if bad:raise ValueError('inadmissible path-qualified intervention or physical report')
    print(dump({'mode':plan['source_mode'],'precommit_sha256':token,'sealed_sha256':digest(sealed_path),
       'class_frequencies':{k:v/plan['n'] for k,v in count.items()},'theta_true_latent_fixture':theta/plan['n'],
       'actual_live_path_flip_count':pert,'invalid_path_receipts':bad}),end='')

if __name__=='__main__':
    p=argparse.ArgumentParser(); sp=p.add_subparsers(dest='step',required=True)
    f=sp.add_parser('fixture');f.add_argument('out',type=Path)
    f.add_argument('--seed',type=int,default=2718202); f.add_argument('--n',type=int,default=16384)
    f.add_argument('--profile',choices=('rare_loud','spread_soft'),required=True)
    f.add_argument('--xi',type=F,default=F(1,8))
    c=sp.add_parser('commit');c.add_argument('plan',type=Path);c.add_argument('blind',type=Path);c.add_argument('target',type=Path)
    s=sp.add_parser('adjudicate');s.add_argument('plan',type=Path);s.add_argument('blind',type=Path)
    s.add_argument('target',type=Path);s.add_argument('sealed',type=Path);s.add_argument('token')
    x=p.parse_args()
    if x.step=='fixture':fixture(x.out,x.seed,x.n,x.profile,x.xi)
    elif x.step=='commit':commit(x.plan,x.blind,x.target)
    else:adjudicate(x.plan,x.blind,x.target,x.sealed,x.token)
