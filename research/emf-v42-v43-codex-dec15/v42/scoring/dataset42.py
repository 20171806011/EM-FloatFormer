"""V42 stage-disjoint synthetic banks and teacher-only dataset adapter (cold import)."""
from __future__ import annotations
from dataclasses import dataclass
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
from collections import deque
import argparse
import hashlib
import json
import math
import os
import random
import re
import sys
import time

ROOT=Path(__file__).resolve().parent
V39=ROOT/'vendor/v39' if (ROOT/'vendor/v39/LOCK.json').is_file() else Path('/tmp/emf-v39')
V39_LOCK='791af721bf00cffa1ca96c875e7421e7f66f11c15309c478d747c846e5f90d03'
V39_FILES=('world/world39.py','clock/clock39.py','impl/codec39.py','impl/representation39.py','impl/soft39.py','SEED-COMMITMENTS.json')
FEATURES=ROOT/'features40.py' if (ROOT/'features40.py').is_file() else Path('/tmp/emf-v42-retrain-prep/features40.py')
NS='EMF/V42/seq43/iqnative/20261215/v1'
CONDITIONS=('flat20','flat8','clock8','clock12','clock6','clock10','offgrid8','sweep8','pulse8')
LAYOUTS=('base','swap','move_late','move_early')
FAMILIES=('true','iid','edit2','edit5','burst8')
WORDINGS=(0,1)
STAGES=('train','held')
REFS=10
HELD_PER_CELL=32
TEXT_HELD=64
ORDINARY_HELD=64
TRAIN_STEPS=345
ACCUM=16
TRAIN_WAVE=TRAIN_STEPS*12
TRAIN_TEXT=TRAIN_STEPS*4
MAIN_BYTES=14024
MAX_SEQ=512
EOS=151645
START='<|im_start|>'
END='<|im_end|>'
CLASSES=('BPSK','QPSK')
FP=re.compile(r'[0-9a-f]{64}\Z')
assert TRAIN_WAVE==460*len(CONDITIONS) and TRAIN_TEXT==1380
DEDUP=('codes','root','wave','ref','textcode','textroot')
_SYSTEM=(
 'Read the recording evidence and query evidence. A matching signal must be present in the recording, '
 'not just in the query. A similar but different signal is absent. A new recording segment '
 'adds evidence and does not erase the earlier recording. For membership reply YES or NO. '
 'For membership and region reply PRESENT plus a region code if supported, otherwise ABSENT NONE. '
 'For modulation reply BPSK or QPSK. A region code R00 through R63 denotes a 128-sample recording '
 'interval in order from the beginning. Output only the requested answer.')
_TEXT_SYSTEM=(
 'A packet code matches only if every letter is identical in order. A new recording row is '
 'added to prior recording rows. Membership output: YES if present, NO otherwise. '
 'For membership and region output PRESENT and its listed region label if an exact match '
 'exists, otherwise ABSENT NONE. Write only the requested answer.')

def require(q,e):
    if not q:raise ValueError(e)
def sha(x):return hashlib.sha256(x).hexdigest()
def fsha(p):
    with Path(p).open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def canon(x):return json.dumps(x,sort_keys=True,allow_nan=False,separators=(',',':'))
def objsha(x):return sha(canon(x).encode())
def rd(p):return json.loads(Path(p).read_text())
def lines(p):
    with Path(p).open() as f:
        for s in f:yield json.loads(s)
def emit(p,x):
    with Path(p).open('x') as f:f.write(canon(x)+'\n');f.flush();os.fsync(f.fileno())
def cleanhash(x):return isinstance(x,str) and FP.fullmatch(x) is not None

def accepted():
    require(fsha(V39/'LOCK.json')==V39_LOCK,'accepted V39 lock is not original')
    l=rd(V39/'LOCK.json')
    now={x:fsha(V39/x) for x in V39_FILES}
    require(all(l['files'][x]==z for x,z in now.items()),'V39 frozen sources changed')
    return now
def train_schedule():
    wi=ti=0
    for s in range(TRAIN_STEPS):
        text={(s+4*j)%ACCUM for j in range(4)}
        for k in range(ACCUM):
            if k in text:
                yield dict(step=s,micro=k,modality='text',rank=ti);ti+=1
            else:
                yield dict(step=s,micro=k,modality='iq',rank=wi,
                           condition=CONDITIONS[wi%9],mother=wi//9);wi+=1
    assert (wi,ti)==(TRAIN_WAVE,TRAIN_TEXT)

def rf_question(mode,w,subject=None):
    require(w in WORDINGS and mode in ('CLASS','REGION','A1','A2','A3'),'undeclared RF task')
    if mode in ('CLASS','REGION'):
        require(subject in (0,1),'only an observed earlier/later ordinal is supplied')
        p=('first','second')[subject];q=('earlier','later')[subject]
        return {'CLASS':(f'What modulation is the {p} event?',f'What modulation does the {q} event use?'),
                'REGION':(f'What is the evidence region of the {p} event?',f'Identify the evidence region of the {q} event.') }[mode][w]
    require(subject is None,'reference identity is continuous, never a printed code/role')
    if mode in ('A1','A3'):
        return ('Membership: is the query signal present in the recording?',
                'Membership: does the recording contain the query signal?')[w]
    return ('Membership and region if present for the query signal.',
            'Check membership and, only if present, the evidence region of the query signal.')[w]

def wave_trial_specs():
    for l,name in enumerate(LAYOUTS):
        for w in WORDINGS:
            p=f'L:{name}/W:{w}'
            for j in (0,1):yield dict(id=f'{p}/CLASS:{j}',layout=l,wording=w,mode='CLASS',subject=j)
            for j in range(10):yield dict(id=f'{p}/A2:{j}',layout=l,wording=w,mode='A2',ref_index=j)
            for j in (2,3):yield dict(id=f'{p}/A1:{j}',layout=l,wording=w,mode='A1',ref_index=j)
            for j in (2,3):
                for a in ('positive','sham'):
                    yield dict(id=f'{p}/A3:{j}:{a}',layout=l,wording=w,mode='A3',ref_index=j,addition=a,prior=f'{p}/A1:{j}')

def train_trial(condition,mother):
    i=CONDITIONS.index(condition);j=mother
    cycle=j//10
    mode=(j%10+cycle+i)%10
    target=(cycle+j%3+i)%2
    layout=(cycle+cycle//8+i)%4
    w=(j//2+i)%2
    if mode<=3:
        return dict(mode='A1' if mode<2 else 'A2',layout=layout,wording=w,
                    ref_index=target+2*(mode%2))
    if mode<=5:
        return dict(mode='A3',layout=layout,wording=w,ref_index=2+target,addition=('positive','sham')[mode-4])
    return dict(mode='CLASS' if mode<=7 else 'REGION',layout=layout,wording=w,subject=(mode%2))
def region(n):
    require(type(n) is int and 0<=n<64,'invalid evidence bin');return f'R{n:02d}'
def target_region(at):return region((int(at)+384)//128)

def _new_factory_salt(salt,stage,condition,mother):
    return objsha([NS,salt,stage,'factory',condition,mother//64])
def _world():
    # Imports occur only inside materialization after explicit private authorization.
    for d in ('world','clock','impl'):sys.path.insert(0,str(V39/d))
    sys.path.insert(0,str(FEATURES.parent))
    import numpy as np
    import world39 as w,representation39 as rep,codec39 as codec,features40 as features
    return np,w,rep,codec,features

def _additional(np,w,salt,c,i,b,target,kind):
    # Same packet identity but independently captured I/Q, never replay raw
    # bytes from the query. Hidden word stays solely in waveform generation.
    p=w.CLOCKS.get(c,4);k=divmod(i%4,2)
    words,ds=w._messages(w._rng(salt,'repblind',i,c,'messages'),k,p)
    require(ds==b['codes'],'frozen factory identity replay drift')
    k0=2+target
    if kind=='positive':
        word=words[k0];code=ds[k0]
    else:
        arbitrary=w._rng(salt,'repblind',i,c,f'{NS}/append/{target}/sham/independent-message')
        zs,hs=w._messages(arbitrary,k,p)
        word=zs[target];code=hs[target]
        require(code not in ds,'sham message collided with original assay; no redraw')
    s0=w._rng(salt,'repblind',i,c,f'{NS}/append/{target}/{kind}/channel')
    s1=w._rng(salt,'repblind',i,c,f'{NS}/append/{target}/{kind}/phase')
    s2=w._rng(salt,'repblind',i,c,f'{NS}/append/{target}/{kind}/noise')
    nuisance=w._nuisance(s0,c,False)
    phase=float(s1.random()) if c in w.HELD_ONLY else float(s1.integers(4))/4.
    z=np.repeat(word,p)[:w.D]*np.exp(2j*np.pi*phase)
    wave=(w._channel(z,nuisance)+(10.**(-({'flat20':20}.get(c,8))/20))*w._cn(s2,(w.D,))).astype('<c8')
    require(wave.shape==(768,) and sha(wave.tobytes())!=sha(b['refs'][target+2].tobytes()),'replayed exact old observation')
    return wave,code

def wave_sample(job):
    """Return sealed physical features plus separate evaluator metadata, never raw data."""
    stage,c,m,salt=job
    np,w,rep,codec,feat=_world()
    fs=_new_factory_salt(salt,stage,c,m);idx=m%64
    # 'repblind' is only the frozen factory method name; a wholly new V42
    # split-specific salt gives independent messages/noise/phases/locations.
    b=w.mother('repblind',idx,c,fs)
    id=f'{stage}-iq-{c}-{m:04d}'
    task=train_trial(c,m) if stage=='train' else None
    layouts=[task['layout']] if task else list(range(4))
    main={};main_md=[]
    for l in layouts:
        wave=b['waves'][l]
        p=rep.seal_main(wave)
        require(type(p) is bytes and len(p)==MAIN_BYTES,'accepted main bytes not sealed')
        h=codec.digest(p)
        y=feat.main_features(p,codec.decode)
        require(codec.digest(p)==h,'physical parent changed')
        obs=dict(layout=LAYOUTS[l],parent_sha=h,raw_sha=sha(wave.tobytes()))
        main[l]=(p,y);main_md.append(obs|b['truth'][l])
    ri=[] if task and 'ref_index' not in task else ([task['ref_index']] if task else list(range(10)))
    refs={};ref_md=[];ref_hyp=[]
    for j in ri:
        late=b['refs'][j]
        hyp=rep.prepare_refs([late])[0][0]
        ref_hyp.append(hyp)
        y=feat.ref_features(hyp)
        refs[j]=y;ref_md.append(dict(ref_index=j,family=FAMILIES[j//2],target=j%2,
                                       capture_sha=sha(late.tobytes()),code_sha=b['codes'][j]))
    additions={};addon_md=[]
    aj=([(task['ref_index']-2,task['addition'])] if task and task['mode']=='A3' else
        [] if task else [(target,kind) for target in (0,1) for kind in ('positive','sham')])
    for target,kind in aj:
        obs,cs=_additional(np,w,fs,c,idx,b,target,kind)
        y=feat.ref_features(rep.prepare_refs([obs])[0][0])
        additions[(target,kind)]=y
        addon_md.append(dict(target=target,kind=kind,capture_sha=sha(obs.tobytes()),code_sha=cs))
    # Check full observed provenance even when only one branch is materialized.
    waves_sha=[sha(x.tobytes()) for x in b['waves']]
    refs_sha=[sha(x.tobytes()) for x in b['refs']]
    identity=objsha([NS,c,waves_sha,refs_sha,b['codes']])
    meta=dict(id=id,split=stage,domain='iq',condition=c,mother=m,root_sha=identity,
              codes_sha=b['codes'],waves_sha=waves_sha,refs_sha=refs_sha,
              layouts=main_md,refs=ref_md,additions=addon_md,
              paired_wrong_mother=None if task else (m+1)%HELD_PER_CELL)
    if task:
        t0=b['truth'][task['layout']];kind=task['mode']
        if kind in ('CLASS','REGION'):
            u=sorted((0,1),key=lambda j:t0['at'][j])[task['subject']]
            label=CLASSES[t0['k'][u]] if kind=='CLASS' else target_region(t0['at'][u])
        else:
            j=task['ref_index'];yes=j<2
            if kind=='A1':label='YES' if yes else 'NO'
            elif kind=='A2':label='PRESENT '+target_region(t0['at'][j]) if yes else 'ABSENT NONE'
            else:label=['NO','YES' if task['addition']=='positive' else 'NO']
        return meta,task,label,main,refs,additions
    from soft39 import classes,match
    det={}
    for l,(pp,_) in main.items():
        events,anchors=codec.decode(pp)
        mc=classes(events,anchors=anchors)
        mr=match(events,ref_hyp)
        tag=f'L:{LAYOUTS[l]}/W:0';ph=codec.digest(pp)
        for j,z in enumerate(mc):
            det[f'{tag}/CLASS:{j}']=dict(main_sha=ph,ref_sha=None,**{'class':z['class']})
        for j,z in enumerate(mr):
            det[f'{tag}/A2:{j}']=dict(main_sha=ph,ref_sha=refs_sha[j],admit=z['decision']=='A',
                                  interval=z['interval'],decision=z['decision'])
    meta['_deterministic']=dict(id=id,domain='wave',condition=c,trials=det)
    return meta,None,None,main,refs,additions


def text_question(mode,w,code,held=False):
    c='[ '+code+' ]'
    if mode in ('A1','A3'):
        s=(('Membership: is exact_code '+c+' present?', 'Membership: does exact_code '+c+' occur?') if held
           else ('Membership: do the rows contain exact_code '+c+'?', 'Membership: is there an exact match for '+c+'?'))
    else:
        s=(('Membership and region if present for exact_code '+c+'.',
            'Check presence and report the region only if found: exact_code '+c+'.') if held
           else ('Membership and, if present, region of exact_code '+c+'.',
                 'For exact_code '+c+', report membership plus the region only when present.'))
    return s[w]

def text_sample(stage,m,salt):
    r=random.Random(int(objsha([NS,stage,'text',salt,m]),16))
    codes0=[[r.choice('ABCDEFGHIJKLMNOPQRSTUVWXYZ') for _ in range(6)] for j in range(2)]
    foil=[]
    for u in codes0:
        z=u[:];p=r.randrange(len(z));z[p]=r.choice('ABCDEFGHIJKLMNOPQRSTUVWXYZ'.replace(z[p],''));foil.append(z)
    codes=[' '.join(x) for x in codes0+foil]
    require(len(set(codes))==4,'text code collision')
    a,b,c,d,e,f=r.sample(range(64),6)
    k=divmod(m%4,2)
    events=[dict(code=codes[0],**{'class':CLASSES[k[0]]},bins=[a,a,c,a]),
            dict(code=codes[1],**{'class':CLASSES[k[1]]},bins=[b,b,b,d])]
    foils=[dict(code=codes[2],**{'class':CLASSES[k[0]]},late_bins=[e]*4),
           dict(code=codes[3],**{'class':CLASSES[k[1]]},late_bins=[f]*4)]
    order=[m//4%2,1-m//4%2];orders=[order,order[::-1],order[:],order[:]]
    def field(x,k,n):return 'exact_code=[ '+x+' ]; class='+k+'; region='+region(n)+'.'
    bodies=['Recording rows:\n'+'\n'.join(field(events[ii]['code'],events[ii]['class'],events[ii]['bins'][l]) for ii in orders[l]) for l in range(4)]
    addons=[[['Add one recording row:\n'+field(foils[j if t==0 else 1-j]['code'],
            foils[j if t==0 else 1-j]['class'],foils[j if t==0 else 1-j]['late_bins'][l]) for t in (0,1)] for j in (0,1)] for l in range(4)]
    md=dict(id=f'{stage}-text-{m:04d}',split=stage,domain='text',mother=m,condition='text',
            root_sha=objsha([NS,stage,'text',bodies,codes,addons]),events=events,foils=foils,
            mention_orders=orders,references_sha=[sha(x.encode()) for x in codes])
    sample=dict(bodies=bodies,codes=codes,additions=addons)
    if stage=='train':
        i=(m%6+m//6)%6
        l=(m//3)%4;w=(m//6+m)%2;u=(m//2)%2
        mode=('A1' if i<2 else 'A2' if i<4 else 'A3')
        j=u+2*(i%2) if i<4 else u+2
        task=dict(mode=mode,layout=l,wording=w,ref_index=j)
        if mode=='A1':label='YES' if j<2 else 'NO'
        elif mode=='A2':label='PRESENT '+region(events[j]['bins'][l]) if j<2 else 'ABSENT NONE'
        else:
            task['addition']=('positive','sham')[i-4]
            label=['NO','YES' if i==4 else 'NO']
        return md,sample,task,label
    return md,sample,None,None

def ordinary_sample(stage,m,salt):
    r=random.Random(int(objsha([NS,stage,'retention',salt,m]),16))
    a=2+m//4;b=r.randrange(19,47);p=m%4
    if p==0:question=f'What is {a} plus {b}? Write only the whole-number answer.';y=str(a+b)
    elif p==1:question=f'What is {b} minus {a}? Write only the whole-number answer.';y=str(b-a)
    elif p==2:
        import itertools
        pool=list(itertools.permutations(['cedar','willow','maple','elm','birch','olive','fig','plum','kiwi'],3))
        z=random.Random(int(objsha([NS,stage,'retention-list',salt]),16));z.shuffle(pool);x=pool[m//4];question=f'List: {x[0]}, {x[1]}, {x[2]}. Write only the second item.';y=x[1]
    else:
        x=r.sample(['Ava','Mia','Noah','Liam','Eli','Maya','Ian','Ada'],3)
        question=f'{x[0]} reports {a} boxes, {x[1]} reports {b} boxes, and {x[2]} reports zero. Write only the person reporting the largest count.';y=x[1]
    id=f'{stage}-retention-{m:04d}'
    return (dict(id=id,split=stage,domain='retention',condition='retention',mother=m,
                 root_sha=objsha([NS,'ordinary',question]),answer=y,task=p),
            dict(question=question))

def rf_held_question(mode,w,subject=None):
    if mode=='CLASS':
        return (f'Identify the modulation used by event number {subject+1} in time order.',
                f'Give the modulation for the {"earlier" if subject==0 else "later"} recording event.')[w]
    if mode in ('A1','A3'):
        return ('Membership: would an exact signal match be found in the recording?',
                'Membership: does the query signal match an observed recording event?')[w]
    if mode=='A2':
        return ('Report membership, adding its evidence region only for a match.',
                'Check whether the query is supported; give its region only if it is present.')[w]
    raise ValueError('undeclared held question')

def public_trials(g):
    """Raw-free fixed scorer/decoder receipts, with no expected labels or fields."""
    out={}
    for s in wave_trial_specs():
        l=s['layout'];w=s['wording'];mo=s['mode'];ref=s.get('ref_index')
        p=g['layouts'][l];r=None if ref is None else g['refs'][ref]
        a=next((x for x in g['additions'] if ref is not None and x['target']==ref-2 and x['kind']==s.get('addition')),None)
        q=rf_held_question(mo,w,s.get('subject'))
        meta=dict(s,layout=LAYOUTS[l],mode='class' if mo=='CLASS' else mo,stem=w,slot=s.get('subject',ref),variant=s.get('addition'),
                  family='main',ref_family=(r['family'] if r else 'modulation'),group=f'L{l}',held=True,
                  prompt_sha=sha(q.encode()),main_sha=p['parent_sha'],ref_sha=None if r is None else r['capture_sha'],
                  append_sha=None if a is None else a['capture_sha'],
                  shape_sha=objsha([24,0 if r is None else 12,0 if a is None else 12]))
        meta['input_sha']=objsha([meta[k] for k in ('prompt_sha','main_sha','ref_sha','append_sha','shape_sha')])
        out[s['id']]=meta
    return dict(id=g['id'],domain='wave',condition=g['condition'],mother=g['mother'],
                root_sha=g['root_sha'],codes=g['codes_sha'],trials=out)

def text_public(g,sample):
    out={}
    for l,name in enumerate(('base','swap','move0','move1')):
        for w in WORDINGS:
            for mo in ('A1','A2','A3'):
                # Same 80-way orthogonal A1/A2/A3 footprint as V41.
                for j in (range(2,4) if mo=='A3' else range(4)):
                    id=f'L:{name}/W:{w}/{mo}:{j}'
                    z=dict(id=id,mode=mo,layout=name,wording=w,stem=w,ref_index=j,slot=j,held=True,
                           family='main',ref_family='text-exact',group=f'L{l}',main_sha=sha(sample['bodies'][l].encode()),
                           ref_sha=g['references_sha'][j],append_sha=None,variant=None,
                           prior=None,prompt_sha=sha(text_question(mo,w,sample['codes'][j],True).encode()),
                           shape_sha=objsha(['text-exact',l,mo]))
                    if mo=='A3':
                        z.update(addition='positive',variant='positive',append_sha=sha(sample['additions'][l][j-2][0].encode()),
                                 prior=f'L:{name}/W:{w}/A1:{j}')
                    z['input_sha']=objsha([z[k] for k in ('prompt_sha','main_sha','ref_sha','append_sha','shape_sha')])
                    out[id]=z
    assert len(out)==80
    return dict(id=g['id'],condition='text',domain='text',mother=g['mother'],
                root_sha=g['root_sha'],codes=g['references_sha'],trials=out)

def ordinary_public(g,sample):
    t=dict(id='ordinary',answer_key='ordinary',mode='literal',held=True,layout=0,wording=0,stem=0,slot=0,variant=None,group='main',family='main',
           main_sha=g['root_sha'],ref_sha=None,append_sha=None,prior=None,
           prompt_sha=sha(sample['question'].encode()),shape_sha=objsha(['ordinary',g['task']]))
    t['input_sha']=objsha([t[k] for k in ('prompt_sha','main_sha','ref_sha','append_sha','shape_sha')])
    return dict(id=g['id'],condition='retention',domain='retention',mother=g['mother'],root_sha=g['root_sha'],
                codes=[],trials={'ordinary':t})


def _np():
    import numpy as np
    return np

def feature_put(f,z):
    np=_np()
    require(z.x.dtype==np.dtype('<f4') and z.w.dtype==np.dtype('<f4'),'network receives frozen FP32 feature layout')
    b=z.x.tobytes(order='C')+z.w.tobytes(order='C')
    p=f.tell();f.write(b)
    return dict(offset=p,count=len(z.x),nbytes=len(b),sha=sha(b))
def parent_put(f,b):
    require(type(b) is bytes and len(b)==MAIN_BYTES,'cannot serialize an unsealed main')
    p=f.tell();f.write(b);return dict(offset=p,nbytes=len(b),sha=sha(b))

def feature_read(bank,d):
    np=_np()
    from types import SimpleNamespace
    require(d['count'] in (1,2) and d['nbytes']==d['count']*(3*12*83+3)*4,'bad physical feature layout')
    with Path(bank).open('rb') as f:f.seek(d['offset']);b=f.read(d['nbytes'])
    require(len(b)==d['nbytes'] and sha(b)==d['sha'],'derived feature file digest mismatch')
    z=np.frombuffer(b,dtype='<f4');n=d['count'];i=n*3*12*83
    return SimpleNamespace(x=z[:i].reshape(n,3,12,83),w=z[i:].reshape(n,3))

def _wave_private(meta,main,refs,adds,f):
    b={}
    for l,(p,z) in main.items():
        q=parent_put(f,p);h=next(v['parent_sha'] for v in meta['layouts'] if v['layout']==LAYOUTS[l])
        require(q['sha']==h,'stored parent vs emitted phenotype differs')
        b[str(l)]=dict(parent=q,features=feature_put(f,z))
    return dict(id=meta['id'],domain='wave',root_sha=meta['root_sha'],condition=meta['condition'],
                mother=meta['mother'],main=b,refs={str(j):feature_put(f,z) for j,z in refs.items()},
                additions={f'{j}:{k}':feature_put(f,z) for (j,k),z in adds.items()})

def _texture_private(g,s):
    return dict(gid=g['id'],id=g['id'],domain=g['domain'],root_sha=g['root_sha'],
                condition=None,mother=g['mother'],**s)

def _segments(root,trial,prior=None):
    """Rendering units only; deliberately no ground truth, labels or case flags."""
    dom=root['domain'];mode=trial['mode'].upper();w=trial.get('wording',0);l=trial.get('layout',0);held=bool(trial.get('held',False))
    def sys_head(content):return START+'system\n'+content+END+'\n'+START+'user\n'
    def assistant(rev=False):return END+'\n'+START+'assistant\n'+('Revised answer:' if rev else 'Answer:')
    if dom!='retention' and isinstance(l,str):l=(('base','swap','move0','move1') if dom=='text' else LAYOUTS).index(l)
    if dom=='retention':
        return [sys_head('Answer ordinary questions exactly as requested.')],[root['question']+assistant()]
    j=trial.get('ref_index')
    if dom=='text':
        q=text_question(mode,w,root['codes'][j],held)
        parent=[sys_head(_TEXT_SYSTEM)+root['bodies'][l]]
        if mode!='A3':return parent,['\n'+q+assistant()]
        require(prior is not None and len(prior)>0,'A3 continuation needs actual or explicitly teacher-only prior tokens')
        ad=root['additions'][l][j-2][0 if trial['addition']=='positive' else 1]
        closer='' if prior[-1]==EOS else END
        return parent,[closer+'\n'+START+'user\n'+ad+'\n'+q+assistant(True)]
    require(dom=='wave','unrecognized modality')
    s=trial.get('subject')
    q=(rf_held_question(mode,w,s) if held else rf_question(mode,w,s))
    parent=[sys_head(_SYSTEM)+'Recording evidence:\n',('main',str(l))]
    if mode=='A3':
        require(prior is not None and len(prior)>0,'A3 continuation needs actual or explicitly teacher-only prior tokens')
        closer='' if prior[-1]==EOS else END
        return parent,[closer+'\n'+START+'user\nAdd continuous recording evidence:\n',
                       ('append',f'{j-2}:{trial["addition"]}'),'\n'+q+assistant(True)]
    suffix=[]
    if j is not None:suffix=['\nQuery signal evidence:\n',('ref',str(j))]
    if 'conflict_note' in trial:suffix.append('\nUnverified textual note: '+trial['conflict_note']+'\nUse the observed signal evidence rather than this note.\n')
    return parent,suffix+['\n'+q+assistant()]

def _embedding_segments(parts,root,host,connector,tok,t):
    emb=host.get_input_embeddings();dev=emb.weight.device
    out=[]
    for z in parts:
        if isinstance(z,str):
            ids=tok.encode(z,add_special_tokens=False)
            if ids:out.append(emb(t.tensor(ids,dtype=t.long,device=dev)))
        elif isinstance(z,list):
            require(z and type(z[0]) is int,'only actual native prior tokens may enter a revision')
            out.append(emb(t.tensor(z,dtype=t.long,device=dev)))
        else:
            typ,key=z
            raw=(root['main'][key]['features'] if typ=='main' else root['refs'][key] if typ=='ref'
                 else root['additions'][key])
            f=feature_read(root['bank'],raw) if isinstance(raw,dict) else raw
            a=t.tensor(f.x,dtype=t.float32,device=dev)
            w=t.tensor(f.w,dtype=t.float32,device=dev)
            v=(.13*t.tanh(connector(a))*w[:,:,None,None]).sum(dim=1).reshape(-1,896)
            require(len(v)==(24 if typ=='main' else 12),'frozen ordered input width')
            out.append(t.zeros_like(v) if root.get('zero_all') else v.to(dtype=emb.weight.dtype))
    require(bool(out),'empty native segment')
    return t.cat(out,0).unsqueeze(0)

def build_eval_parts(private_root,trial,host,connector,tok,torch,prior=None):
    p,q=_segments(private_root,trial,prior)
    # The scorer/evaluator decides actual cache continuation; A3 suffix
    # deliberately does not reinsert old tokens already in that live KV.
    return (_embedding_segments(p,private_root,host,connector,tok,torch),
            _embedding_segments(q,private_root,host,connector,tok,torch))

def _prior_greedy(t,host,tok,x):
    ids=[];start=host.training
    try:
        host.eval()
        with t.no_grad(),t.autocast(device_type='cuda',dtype=t.bfloat16,cache_enabled=False):
            obj=host.model(inputs_embeds=x.detach(),use_cache=True,return_dict=True)
            cur=obj.last_hidden_state[:,-1]
            cache=obj.past_key_values
            require(cache is not None,'actual A3 prior cannot be generated without its causal KV')
            for i in range(7):
                logits=host.get_output_embeddings()(cur)
                require(tuple(logits.shape)==(1,151936),'unrestricted prior native logits required')
                j=int(logits.argmax(-1));ids.append(j)
                word=tok.decode(ids,skip_special_tokens=False,clean_up_tokenization_spaces=False).lstrip(' \t\r\n')
                if j in (151643,EOS) or any(v in word for v in ('\n','\r','.')) or i==6:break
                u=host.model(input_ids=t.tensor([[j]],dtype=t.long,device=x.device),past_key_values=cache,use_cache=True,return_dict=True)
                cache=u.past_key_values;cur=u.last_hidden_state[:,-1]
    finally:host.train(start)
    return ids

def build_train_row(row,host,connector,tok,torch):
    """Return differentiable x and answer positions/teacher ids only; labels never in evidence/prompt."""
    t=torch
    q=dict(row['trial'],held=False)
    root=row['private']
    y=row['labels']
    mo=q['mode'];dev=host.get_input_embeddings().weight.device
    emb=host.get_input_embeddings()
    def answer(s):
        z=tok.encode(' '+s,add_special_tokens=False)
        require(1<=len(z)<=7,'fixed native target length')
        return z
    p,sfx=build_eval_parts(root,q|({'mode':'A1'} if mo=='A3' else {}),host,connector,tok,t)
    x=t.cat((p,sfx),dim=1);n=x.shape[1]
    targets=[];positions=[]
    def add(z,*,as_input=True):
        nonlocal x
        positions.extend(range(x.shape[1]-1,x.shape[1]+len(z)-1))
        targets.extend(z)
        if as_input:x=t.cat((x,emb(t.tensor([z],dtype=t.long,device=dev))),dim=1)
    if mo!='A3':
        add(answer(y)+[EOS])
    elif row['teacher_mode']=='natural_a3':
        # Supervise the first next token against the target NO but put the
        # *actual* prior model IDs, not that target, into the later question.
        only=answer(y[0]);require(len(only)==1,'native NO target should be one token')
        previous=_prior_greedy(t,host,tok,x)
        add(only,as_input=False)
        x=t.cat((x,emb(t.tensor([previous],dtype=t.long,device=dev))),dim=1)
        _,tail=_segments(root,q,previous)
        x=t.cat((x,_embedding_segments(tail,root,host,connector,tok,t)),dim=1)
        add(answer(y[1])+[EOS])
    else:
        require(row['teacher_mode']=='teacher_a3','undeclared revision variant')
        previous=answer(y[0])+[EOS]
        add(previous)
        _,tail=_segments(root,q,previous)
        x=t.cat((x,_embedding_segments(tail,root,host,connector,tok,t)),dim=1)
        add(answer(y[1])+[EOS])
    require(n>0 and x.shape[1]<=MAX_SEQ and positions==sorted(set(positions)),'invalid response target positions')
    return x,t.tensor(positions,dtype=t.long,device=dev),t.tensor(targets,dtype=t.long,device=dev)

def control_root(root,name,mother=None):
    """Admit predeclared label-free feature transforms only."""
    if name=='zero':return dict(root,zero_all=True)
    if name=='wrong_mother':
        require(mother is not None and mother['root_sha']!=root['root_sha'] and mother['condition']==root['condition'],'wrong mother must be distinct same cell')
        return dict(root,main={k:dict(v,features=feature_read(mother['bank'],v['features'])) for k,v in mother['main'].items()})
    require(name in ('chronology','power_position'),'unknown continuous control')
    sys.path.insert(0,str(FEATURES.parent))
    from features40 import Continuous,chronology_only,power_position
    src={}
    for l,d in root['main'].items():
        x=feature_read(root['bank'],d['features'])
        y=Continuous(x.x,x.w)
        src[l]=dict(d,features=chronology_only(y) if name=='chronology' else power_position(y))
    if name=='power_position':
        def power(d):
            y=feature_read(root['bank'],d)
            return power_position(Continuous(y.x,y.w))
        return dict(root,main=src,refs={j:power(d) for j,d in root['refs'].items()},
                    additions={j:power(d) for j,d in root['additions'].items()})
    return dict(root,main=src)


_BANK_FILES=('features.bin','input.jsonl','teacher.jsonl','truth.jsonl','public.jsonl','v39.jsonl','fingerprints.json')

def _known_source():
    return dict(dataset=fsha(ROOT/'dataset42.py'),v39=accepted(),features=fsha(FEATURES))

def make_lock(commits):
    c=rd(commits)
    require(set(c)=={'iqtrain','texttrain','iqheld','textheld','ordinaryheld'} and
            len(set(c.values()))==5 and all(cleanhash(x) for x in c.values()),'five disjoint root commitments required')
    require(not set(c.values())&set(rd(V39/'SEED-COMMITMENTS.json').values()),'V39 salts reused')
    emit(ROOT/'data.lock.json',dict(version='V42-GPU-data-v1',scope=fsha(ROOT/'WORK-SCOPE.md'),sources=_known_source(),
         seed_commitments=c,train_steps=TRAIN_STEPS,accum=ACCUM,train_wave=TRAIN_WAVE,train_text=TRAIN_TEXT,
         wave_held=len(CONDITIONS)*HELD_PER_CELL,text_held=TEXT_HELD,ordinary_held=ORDINARY_HELD))
    return fsha(ROOT/'data.lock.json')

def bind(p,h):
    require(cleanhash(h) and fsha(p)==h,'mismatched frozen file receipt')
    return Path(p).resolve()

def _authorized_bank(args):
    a=rd(bind(args.release,args.release_sha))
    keys={'stage','root_release','cpu_only','data_lock_sha','salts','legacy_ledger','train_ledger',
          'frozen_final','deadline_monotonic','destination'}
    require(set(a)==keys and a['stage']==args.stage and a['root_release'] is True and a['cpu_only'] is True,
            'explicit no-accelerator root dataset release required')
    k=rd(bind(ROOT/'data.lock.json',a['data_lock_sha']))
    require(k['version']=='V42-GPU-data-v1' and k['sources']==_known_source(),'data lock sources changed')
    targets=('iqtrain','texttrain') if args.stage=='train' else ('iqheld','textheld','ordinaryheld')
    require(set(a['salts'])==set(targets) and all(isinstance(v,str) and v.isascii() and sha(v.encode())==k['seed_commitments'][s] for s,v in a['salts'].items()),
            'unsealed seed, extra partition or legacy seed reuse')
    if args.stage=='train':require(a['train_ledger'] is None and a['frozen_final'] is None,'training data release cannot expose blind bank')
    else:
        final=a['frozen_final']
        require(isinstance(final,dict) and (final=={'custodian_only_preseal':True} or
                (final.get('optimizer_steps')==TRAIN_STEPS and cleanhash(final.get('weights_sha')))),
                'held custody preseal or frozen final authorization required')
    dst=Path(a['destination']).resolve()
    require(dst==Path(args.out).resolve() and not dst.exists(),'stage output not isolated or already used')
    require(not dst.is_relative_to(Path('/tmp').resolve()),'private physical bank does not go into tmpfs')
    deadline=float(a['deadline_monotonic'])
    require(math.isfinite(deadline) and deadline>time.monotonic(),'CPU stage deadline not available')
    old=a['legacy_ledger']
    ledgers=[rd(bind(old['p'],old['h']))]
    if args.stage=='held':
        tr=a['train_ledger'];train_meta=rd(bind(tr['p'],tr['h']))
        require(train_meta['stage']=='train' and train_meta['data_lock_sha']==a['data_lock_sha'],
                'held exclusion ledger is not exact authorized train data')
        dp=Path(tr['p']).parent/'fingerprints.json'
        ledgers.append(rd(bind(dp,train_meta['files']['fingerprints.json'])))
    def acceptable(z):
        require(isinstance(z,dict) and all(isinstance(z.get(x),list) and all(cleanhash(v) for v in z[x]) for x in DEDUP),
                'legacy ledger must contain SHA-only group lists, never raw or hidden labels')
        return z
    for a0 in ledgers:acceptable(a0)
    return a,dst,deadline,k,ledgers

def _receipt_row(g,public=None):
    if g['domain']=='iq':
        return dict(codes=g['codes_sha']+[x['code_sha'] for x in g['additions'] if x['kind']=='sham'],root=[g['root_sha']],wave=g['waves_sha'],
                    ref=g['refs_sha']+[x['capture_sha'] for x in g['additions']],textcode=[],textroot=[])
    return dict(codes=[],root=[],wave=[],ref=[],textcode=g.get('references_sha',[]),textroot=[g['root_sha']])

def _merge_fps(seen,old,g):
    add=_receipt_row(g)
    for x in DEDUP:
        r=add[x]
        require(len(set(r))==len(r) and not set(r)&old[x] and not set(r)&seen[x],
                'frozen split hit repeated content '+x+' '+g['id'])
        seen[x].update(r)

def _train_ledger(p):
    return {k:p.get(k) for k in ('root_sha','family','condition','bucket','teacher_mode')}

def bounded_map(ctx,jobs,width):
    if ctx is None:yield from map(wave_sample,jobs);return
    it=iter(jobs);q=deque()
    for _ in range(width*4):
        j=next(it,None)
        if j is not None:q.append(ctx.submit(wave_sample,j))
    while q:
        yield q.popleft().result()
        j=next(it,None)
        if j is not None:q.append(ctx.submit(wave_sample,j))

def materialize(args):
    ent,out,deadline,l,old=_authorized_bank(args)
    require(1<=args.workers<=3,'only bounded independent CPU workers')
    cpu=sorted(os.sched_getaffinity(0))[:args.workers]
    require(len(cpu)==args.workers,'requested CPU capacity unavailable')
    os.sched_setaffinity(0,cpu)
    for k in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS','BLIS_NUM_THREADS'):
        os.environ[k]='1'
    os.umask(0o077);out.mkdir(mode=0o700)
    start=time.monotonic()
    stage=args.stage;ss=ent['salts'];train=stage=='train'
    earlier={k:set().union(*(set(v[k]) for v in old)) for k in DEDUP}
    seen={k:set() for k in DEDUP}
    jobs=((stage,CONDITIONS[i%9],i//9,ss['iqtrain' if train else 'iqheld'])
          for i in range(TRAIN_WAVE if train else HELD_PER_CELL*9))
    t1=time.monotonic()
    metadata=[];count=0
    ctx=ProcessPoolExecutor(max_workers=args.workers) if args.workers>1 else None
    try:
        it=iter(bounded_map(ctx,jobs,args.workers))
        with (out/'features.bin').open('xb') as fx, (out/'input.jsonl').open('x') as inp, \
             (out/'teacher.jsonl').open('x') as teach,(out/'truth.jsonl').open('x') as truth,(out/'public.jsonl').open('x') as pub,(out/'v39.jsonl').open('x') as dsp:
          def put(f,z):f.write(canon(z)+'\n')
          def write_train(private,g,q,y,yid,family):
            t0='native_ce'
            if q['mode']=='A3':
                kk=g['mother']//10 if family=='iq' else g['mother']//6
                ci=CONDITIONS.index(g['condition']) if family=='iq' else 0
                t0='natural_a3' if (kk+q['ref_index']-2+ci)%2==0 else 'teacher_a3'
            bucket=q['mode']+(':'+q['addition'] if 'addition' in q else '')
            rec=dict(root_sha=g['root_sha'],family=family,condition=g['condition'],bucket=bucket,teacher_mode=t0,
                     trial=q,id=g['id'],step=yid['step'],micro=yid['micro'])
            metadata.append(_train_ledger(rec))
            put(inp,dict(rec,private=private));put(teach,dict(id=g['id'],root_sha=g['root_sha'],labels=y))
          if train:
            for yid in train_schedule():
                require(time.monotonic()<deadline,'CPU train bank stage expired')
                if yid['modality']=='iq':
                    g,q,y,m,r,a=next(it);pv=_wave_private(g,m,r,a,fx)
                    require(g['mother']==yid['mother'] and g['condition']==yid['condition'],'train role order changed')
                    _merge_fps(seen,earlier,g);write_train(pv,g,q,y,yid,'iq')
                else:
                    g,s,q,y=text_sample(stage,yid['rank'],ss['texttrain'])
                    _merge_fps(seen,earlier,g);write_train(_texture_private(g,s),g,q,y,yid,'text')
                count+=1
                if count%128==0:print(f'train bank {count}/{TRAIN_STEPS*ACCUM}, {time.monotonic()-t1:.2f}s',flush=True)
            require(next(it,None) is None,'extra train roots')
          else:
            for g,_,_,m,r,a in it:
                require(time.monotonic()<deadline,'CPU held bank stage expired')
                _merge_fps(seen,earlier,g)
                put(inp,_wave_private(g,m,r,a,fx));put(dsp,g.pop('_deterministic'))
                put(truth,dict(g,domain='wave',codes=g['codes_sha']+[x['code_sha'] for x in g['additions'] if x['kind']=='sham']));put(pub,public_trials(g))
                count+=1
            for m in range(TEXT_HELD):
                g,s,q,y=text_sample(stage,m,ss['textheld'])
                _merge_fps(seen,earlier,g)
                put(inp,_texture_private(g,s));put(truth,dict(g,codes=g['references_sha']));put(pub,text_public(g,s))
                count+=1
            for m in range(ORDINARY_HELD):
                g,s=ordinary_sample(stage,m,ss['ordinaryheld'])
                _merge_fps(seen,earlier,g)
                put(inp,_texture_private(g,s))
                deck=([str(i) for i in range(101)] if g['task']<=1 else
                      ['cedar','willow','maple','elm','birch','olive','fig','plum','kiwi'] if g['task']==2 else
                      ['Ava','Mia','Noah','Liam','Eli','Maya','Ian','Ada'])
                put(truth,dict(g,codes=[sha(s['question'].encode())],
                               answers={'ordinary':dict(value=g['answer'],deck=deck,critical=g['task']>=2)}))
                put(pub,ordinary_public(g,s));count+=1
          for f in (fx,inp,teach,truth,pub,dsp):f.flush();os.fsync(f.fileno())
    finally:
        if ctx:ctx.shutdown(wait=True,cancel_futures=True)
    require(count==(TRAIN_STEPS*ACCUM if train else 9*HELD_PER_CELL+TEXT_HELD+ORDINARY_HELD),'not the locked bank')
    if train:require(len(metadata)==count and any(x['teacher_mode']=='natural_a3' for x in metadata[:ACCUM]),
                     'engineering first batch lacks actual natural continuation')
    emit(out/'fingerprints.json',{k:sorted(v) for k,v in seen.items()})
    report=dict(schema='V42-private-derived-feature-bank-v1',stage=stage,rows=count,inputs_src=_known_source(),
        files={k:fsha(out/k) for k in _BANK_FILES},data_lock_sha=ent['data_lock_sha'],cpu_workers=args.workers,
        elapsed_s=time.monotonic()-start,split_content_sha=objsha({k:sorted(v) for k,v in seen.items()}),
        actual_counts={k:len(v) for k,v in seen.items()},legacy_receipts=[ent['legacy_ledger']['h']] +
        ([] if train else [ent['train_ledger']['h']]),train_row_plan_sha=objsha(metadata) if train else None,
        final_checkpoint_sha=None if train else ent['frozen_final'].get('weights_sha'),
        custodian_only_preseal=not train and ent['frozen_final'].get('custodian_only_preseal',False),
        raw_exports=False)
    emit(out/'bank.json',report)
    print(canon(report),flush=True)

def _read_bank(m,stage):
    if isinstance(m,dict):
        if 'path' in m:p=bind(m['path'],m['sha'])
        else:
            name='train-bank/bank.json' if stage=='train' else 'held-bank/bank.json'
            p=bind(ROOT/name,m['sources'][name])
    else:
        p=Path(m)
    z=rd(p)
    require(z['schema']=='V42-private-derived-feature-bank-v1' and z['stage']==stage and z['raw_exports'] is False,'wrong or invalid bank')
    require(z['inputs_src']==_known_source(),'dataset consumer does not have identical frozen sources')
    names=('features.bin','input.jsonl','teacher.jsonl','fingerprints.json') if stage=='train' else ('features.bin','input.jsonl','public.jsonl','fingerprints.json')
    for k in names:bind(p.parent/k,z['files'][k])
    return p.parent,z

def prepare_train(manifest,tok):
    d,z=_read_bank(manifest,'train')
    pred=[]
    for row,y in zip(lines(d/'input.jsonl'),lines(d/'teacher.jsonl'),strict=True):
        require(row['id']==y['id'] and row['root_sha']==y['root_sha'],'unjoined teacher target')
        row['private']['bank']=str(d/'features.bin')
        pred.append(dict(row,labels=y['labels']))
    require(len(pred)==z['rows']==TRAIN_STEPS*ACCUM and objsha([_train_ledger(x) for x in pred])==z['train_row_plan_sha'],'incomplete or changed teacher plan')
    if isinstance(manifest,dict) and 'train_row_plan_sha' in manifest:
        require(z['train_row_plan_sha']==manifest['train_row_plan_sha'],'science lock train plan mismatch')
    return pred

def load_held(manifest,final_receipt=None):
    d,z=_read_bank(manifest,'held')
    if z.get('custodian_only_preseal'):
        require(isinstance(final_receipt,dict) and final_receipt.get('optimizer_steps')==TRAIN_STEPS and
                cleanhash(final_receipt.get('weights_sha')),'presealed custodian held bank opens only after chosen final')
    else:require(cleanhash(z['final_checkpoint_sha']),'no held release before chosen final')
    count=0
    for p,q in zip(lines(d/'input.jsonl'),lines(d/'public.jsonl'),strict=True):
        require(p['id']==q['id'] and p['root_sha']==q['root_sha'],'unjoined reference descriptors')
        count+=1;p['bank']=str(d/'features.bin')
        yield p,q
    require(count==z['rows']==9*HELD_PER_CELL+TEXT_HELD+ORDINARY_HELD,'wrong independent held denominator')

def main(argv=None):
    p=argparse.ArgumentParser()
    p.add_argument('action',choices=('make_lock','materialize'))
    p.add_argument('--commitments');p.add_argument('--stage',choices=STAGES)
    p.add_argument('--release');p.add_argument('--release-sha');p.add_argument('--out')
    p.add_argument('--workers',type=int,default=1)
    a=p.parse_args(argv)
    if a.action=='make_lock':
        require(a.commitments,'prospective root commitments required');print(make_lock(a.commitments));return
    require(a.stage and a.release and a.release_sha and a.out,'explicit signed split-specific CPU release required')
    materialize(a)
if __name__=='__main__':main()

