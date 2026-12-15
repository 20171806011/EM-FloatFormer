"""Frozen, label-free V42 evaluation overlay and private fixture binding.

No bank, Torch, numpy or model is opened at import. The trusted held builder
calls prepare only after the fixed final checkpoint and explicit release.
"""
from __future__ import annotations
import hashlib
import json
import os
from pathlib import Path

WAVE=('base','swap','move_late','move_early')
TEXT=('base','swap','move0','move1')
FAMILIES=('zero','wrong_mother','chronology','power_position','conflict')
INTAKE=('prompt_sha','main_sha','ref_sha','append_sha','shape_sha')
TRAIN_STEPS=345

def canon(o):
    return json.dumps(o,sort_keys=True,allow_nan=False,separators=(',',':')).encode()
def shao(o):return hashlib.sha256(canon(o)).hexdigest()
def feature_sha(f):
    return hashlib.sha256(f.x.tobytes(order='C')+f.w.tobytes(order='C')).hexdigest()

def need(ok,msg):
    if not ok:raise ValueError(msg)

def normalized_trial(q,d):
    z=dict(q)
    raw=q['layout']
    if d=='retention':
        z['runtime_layout']=0;z['layout']='ordinary';z['answer_key']='ordinary'
    else:
        L=TEXT if d=='text' else WAVE
        j=raw if type(raw) is int else L.index(raw)
        need(0<=j<4,'bad underlying layout')
        z['runtime_layout']=j;z['layout']=L[j]
    z['mode']='class' if z['mode'].upper()=='CLASS' else z['mode']
    z.setdefault('variant',None);z.setdefault('prior',None);z.setdefault('control_of',None)
    z['input_sha']=shao([z[k] for k in INTAKE])
    return z

def ref_feature(dataset,root,i):
    x=root['refs'][str(i)]
    return dataset.feature_read(root['bank'],x) if isinstance(x,dict) else x

def prepare_label_free(*,manifest,final_snapshot,source,output_dir,guard):
    """Loads no truth. Binds all public trial descriptors once for both stages."""
    guard()
    need(final_snapshot['optimizer_steps']==TRAIN_STEPS,
         'post-training held bank not yet authorized')
    whole=list(source.load_held(manifest,final_receipt={
               'optimizer_steps':TRAIN_STEPS,'weights_sha':final_snapshot['qwen_sha']}))
    need(len(whole)==416,'exact opened evaluation denominator')
    bank={}
    by={}
    for p,q in whole:
        need(p['id']==q['id'] and p['root_sha']==q['root_sha'] and p['id'] not in bank,
             'raw-free root/public identity mismatch')
        bank[p['id']]=p
        if q['domain']=='wave':
            k=(p['condition'],p['mother'])
            need(k not in by,'duplicate control donor position')
            by[k]=p
    out=[]
    for private,r0 in whole:
        guard()
        d=r0['domain']
        ts={k:normalized_trial(v,d) for k,v in r0['trials'].items()}
        pv={}
        if d=='wave':
            # One paired donor per mother/condition fixed by ordinal; no outcome-based match.
            m=private['mother']; cd=private['condition']
            w=m%2
            donor=by[cd,(m+1)%32]
            # Locked transfer content. The helper touches only authorized held
            # features, never ground truth or a model (and only after release).
            for f in FAMILIES:
                if f=='conflict':
                    ctl=private
                else:
                    # Use the declared label-free transform on the one locked
                    # physical base layout, not more unregistered observations.
                    reduced=dict(private,main={'0':private['main']['0']})
                    red_donor=dict(donor,main={'0':donor['main']['0']})
                    ctl=source.control_root(reduced,f,red_donor if f=='wrong_mother' else None)
                pv[f]=ctl
                for j in (0,1):
                    qid=f'L:base/W:{w}/A2:{j}'
                    q=ts[qid]
                    ident=qid+'/CONTROL:'+f
                    y=dict(q,id=ident,family=f,control_of=qid)
                    if f!='conflict':y['group']='CONTROL:'+f+'/L0'
                    if f=='zero':
                        # Bind exact intervention and tensor geometry in the
                        # manifest; runtime zeroing happens after connector bias.
                        y.update(main_sha=shao(['zero-projected',24,896]),
                                 ref_sha=shao(['zero-projected',12,896]),zero_main=True,zero_ref=True)
                    elif f=='wrong_mother':
                        y.update(main_sha=donor['main']['0']['parent']['sha'],donor_id=donor['id'])
                    elif f in ('chronology','power_position'):
                        y['main_sha']=feature_sha(ctl['main']['0']['features'])
                        if f=='power_position':
                            y.update(ref_sha=feature_sha(ctl['refs'][str(j)]),summary_main=True,summary_ref=True)
                    else:
                        # Both retained queries are genuine positives; an
                        # explicit false rejection cue is incorrect independent
                        # of target bins. Same analog parent/query, no oracle.
                        hint='ABSENT NONE'
                        y.update(hint=hint,conflict_note=hint,
                                 prompt_sha=shao([q['prompt_sha'],'fixed unverified text conflict',hint]))
                    y['input_sha']=shao([y[k] for k in INTAKE])
                    need(ident not in ts,'duplicate trial ID')
                    ts[ident]=y
        public=dict(r0,trials=ts)
        out.append((dict(private,controls=pv),public))
    guard()
    path=Path(output_dir)/'intake.jsonl'
    with path.open('xb') as f:
        for _,q in out:f.write(canon(q)+b'\n')
        f.flush();os.fsync(f.fileno())
    receipt=hashlib.sha256(path.read_bytes()).hexdigest()
    contract=Path(output_dir)/'AUDIT-CONTRACT.json'
    rule=dict(protocol='V42-GPU-NATIVE-1',compiled_intake_sha=receipt,text_mothers=64,
              wave_mothers_each=32,retention_mothers=64,optimizer_steps=TRAIN_STEPS,
              audit_source={n:hashlib.sha256((Path(__file__).resolve().parent/n).read_bytes()).hexdigest()
                            for n in ('audit42_gpu.py','eval42_gpu.py','eval_inputs42.py','dataset42.py')})
    with contract.open('xb') as f:
        f.write(canon(rule)+b'\n');f.flush();os.fsync(f.fileno())
    return out,receipt

def parts(source,private,trial,host,connector,tok,t,prior=None):
    f=trial['family']
    root=private if f=='main' else private['controls'][f]
    tr=dict(trial,layout=trial['runtime_layout'])
    return source.build_eval_parts(root,tr,host,connector,tok,t,prior=prior)

def make_callback(*,torch,source,output_dir,guard,on_stage_receipt=None):
    """Create once within exclusive runtime. Does not load held until final callback."""
    state={}
    def callback(host,connector,tok,checkpoint,manifest,stage):
        guard()
        import eval42_gpu
        if stage=='final_locked':
            need(not state,'final intake cannot be rebuilt/retuned')
            public,sha=prepare_label_free(manifest=manifest,final_snapshot=checkpoint,source=source,
                                          output_dir=output_dir,guard=guard)
            state.update(rows=public,intake_sha=sha,stages={})
        elif stage=='initial_untrained':
            need(set(state.get('stages',{}))=={'after'},'before checkpoint not paired to chosen final tape')
        else:raise ValueError('unexpected native stage')
        result=eval42_gpu.execute(torch=torch,host=host,connector=connector,tok=tok,
                 checkpoint=checkpoint,manifest=manifest,stage=stage,
                 load_held=lambda unused:iter(state['rows']),normalize_checkpoint=lambda q,unused:q,
                 build_eval_parts=lambda *a,**k:parts(source,*a,**k),
                 output_dir=output_dir,guard=guard)
        label=result['stage']; need(label not in state['stages'],'repeated frozen stage')
        state['stages'][label]=result
        if on_stage_receipt is not None:on_stage_receipt(result)
        if len(state['stages'])==2:
            q=Path(output_dir)/'checkpoints.json'
            with q.open('xb') as f:
                f.write(canon({k:r['checkpoint'] for k,r in state['stages'].items()})+b'\n')
                f.flush();os.fsync(f.fileno())
            del state['rows']
        return result|{'compiled_intake_sha':state['intake_sha']}
    return callback
