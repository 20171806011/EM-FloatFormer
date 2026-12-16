"""Public orchestration for the V49/V50 external comparators.

No real root roster, enrollment key, operator authorization or checkpoint is
included. Train loader, loss, and model factory are explicit local callables.
This does not expose or read development/held labels.
"""
from __future__ import annotations
import json
import os
import random
import resource
import signal
import sys
import time
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
try:
    from .native_cpu import expect
except ImportError:
    from native_cpu import expect

CPU_LIMIT=4
ADDRESS_SPACE_LIMIT=12*1024**3
WALL_SECONDS=7200
STEPS=288
ROWS=18
PARAMETERS=59569
TRAIN_ROOTS=288
H_ROWS=24
R_ROWS=12
D=896

@dataclass(frozen=True)
class RootSpec:
    key: str
    condition: str
    split: str = 'train'

@dataclass(frozen=True)
class Root:
    spec: RootSpec
    full_h: object
    full_r: object
    h_index: object
    r_index: object
    y: object
    observed_slot_mask: object | None = None

def paired_schedule(roots, order_seed):
    """One deterministic shuffled pass repeated twice; no replacement inside a pass."""
    x=tuple(roots)
    expect(type(order_seed) is int and len(x)==TRAIN_ROOTS and len({z.key for z in x})==TRAIN_ROOTS
           and all(z.split=='train' for z in x),'need 288 distinct training roots and a prechosen order seed')
    n=Counter(z.condition for z in x)
    expect(len(n)==9 and set(n.values())=={32},'incorrect train distribution')
    rnd=random.Random(order_seed)
    for ep in range(2):
        order=list(x);rnd.shuffle(order)
        for from_i in range(0,TRAIN_ROOTS,2):
            yield ep,order[from_i:from_i+2]

def validate(t,q,requested):
    expect(q.spec==requested and q.spec.split=='train','invalid actual root source')
    H,R,hi,ri,y=q.full_h,q.full_r,q.h_index,q.r_index,q.y
    expect(H.shape==(6,H_ROWS,D) and R.shape==(3,R_ROWS,D) and
           all(v.dtype==t.float32 and v.device.type=='cpu' and not v.requires_grad
               and bool(t.isfinite(v).all()) for v in (H,R)),'need frozen full CPU FP32 histories and references')
    expect(hi.shape==ri.shape==y.shape==(ROWS,) and
           all(v.dtype==t.long and v.device.type=='cpu' for v in (hi,ri,y)) and
           set(zip(hi.tolist(),ri.tolist()))=={(a,b) for a in range(6) for b in range(3)}
           and Counter(y.tolist())=={0:6,1:6,2:6},'root cannot be partial or selectively sampled')
    s=q.observed_slot_mask
    if s is not None:
        expect(s.shape==(6,2,24) and s.dtype==t.bool and s.device.type=='cpu' and
               bool(s.any(-1).all()) and bool(s.any(1).all()) and not bool((s[:,0]&s[:,1]).any()),
               'V50 requires disjoint observed masks preserving all original valid rows, or stop')
    return q

def forward_one(t,m,q):
    """Only the full physical arrays and a permissible pre-query mask reach the comparator."""
    H,R=q.full_h.index_select(0,q.h_index),q.full_r.index_select(0,q.r_index)
    kw={} if q.observed_slot_mask is None else {'slot_mask':q.observed_slot_mask.index_select(0,q.h_index)}
    score=m(H,R,**kw)
    expect(score.shape==(ROWS,3) and score.dtype==t.float32 and score.device.type=='cpu' and
           bool(t.isfinite(score).all()) and bool((score[:,2]==0).all()),'unexpected score or fixed null')
    return score

def _new_json(path,item):
    with Path(path).open('x') as f:
        json.dump(item,f,allow_nan=False,sort_keys=True)
        f.write('\n');f.flush();os.fsync(f.fileno())

def just_one_fit(t, comparator_factory, loader, roots, loss, out, *, initialization_seed, order_seed, wall_seconds=WALL_SECONDS):
    """Intentional local execution on caller's train-only cohort; no evaluation feedback.

    comparator_factory(initialization_seed) -> CPU comparator.
    loader(root_spec) -> frozen full Root; for V50 route before late inputs or labels.
    loss(logits[2,18,3],targets[2,18]) -> scalar mean objective, e.g. the companion
    connector package's paired loss. No Qwen is loaded by this function.
    """
    expect(type(initialization_seed) is int and type(order_seed) is int,
           'both seeds must be chosen outside the trainer before fit')
    expect(0<wall_seconds<=WALL_SECONDS and hasattr(os,'sched_getaffinity')
           and len(os.sched_getaffinity(0))<=CPU_LIMIT and t.get_num_threads()<=CPU_LIMIT
           and t.get_num_interop_threads()==1 and t.version.cuda is None and t.version.hip is None,
           'fit must run on a bounded CPU-only worker')
    r,h=resource.getrlimit(resource.RLIMIT_AS)
    lower=min([ADDRESS_SPACE_LIMIT]+[v for v in (r,h) if v!=resource.RLIM_INFINITY])
    resource.setrlimit(resource.RLIMIT_AS,(lower,h))
    o=Path(out);o.mkdir(exist_ok=False)
    _new_json(o/'started.json',dict(max_steps=STEPS,train_only=True,max_cores=CPU_LIMIT))
    started=time.monotonic()
    stop_at=started+wall_seconds
    def check_budget():
        if time.monotonic()>=stop_at or resource.getrusage(resource.RUSAGE_SELF).ru_maxrss*1024>ADDRESS_SPACE_LIMIT:
            raise RuntimeError('resource stop without eligible candidate')
    def alarm(_signum,_frame):
        raise RuntimeError('wall-time stop without eligible candidate')
    previous=signal.signal(signal.SIGALRM,alarm)
    signal.setitimer(signal.ITIMER_REAL,wall_seconds)
    actual=0
    try:
        m=comparator_factory(initialization_seed).train()
        p=tuple(m.parameters())
        expect(sum(v.numel() for v in p)==PARAMETERS and
               all(v.dtype==t.float32 and v.device.type=='cpu' and v.requires_grad for v in p),
               'only the original comparator parameters are allowed')
        opt=t.optim.AdamW(p,lr=.001,weight_decay=.0001,betas=(.9,.999),eps=1e-8,
                          foreach=False,fused=False,amsgrad=False)
        all_roots={}
        steps_per_epoch=Counter()
        for ep,descriptors in paired_schedule(roots,order_seed):
            check_budget()
            expect(actual<STEPS and len(descriptors)==2,'unexpected training schedule')
            pair=[]
            for desc in descriptors:
                if desc.key not in all_roots:
                    all_roots[desc.key]=validate(t,loader(desc),desc)
                pair.append(all_roots[desc.key])
            opt.zero_grad(set_to_none=True)
            z=t.stack([forward_one(t,m,q) for q in pair])
            y=t.stack([q.y for q in pair])
            L=loss(z,y)
            expect(L.ndim==0 and bool(t.isfinite(L)),'nonfinite paired objective')
            L.backward()
            expect(all(v.grad is not None and bool(t.isfinite(v.grad).all()) for v in p),'nonfinite gradient')
            t.nn.utils.clip_grad_norm_(p,1.,error_if_nonfinite=True)
            check_budget()
            opt.step()
            expect(all(bool(t.isfinite(v).all()) for v in p),'nonfinite optimizer output')
            actual+=1;steps_per_epoch[ep]+=1
        expect(actual==STEPS and steps_per_epoch=={0:144,1:144} and len(all_roots)==288,
               'only fixed terminal checkpoint qualifies')
        from safetensors.torch import save_file
        tmp=o/'.terminal.new'
        save_file({k:v.detach().cpu().contiguous() for k,v in m.state_dict().items()}, str(tmp))
        with tmp.open('rb') as f:os.fsync(f.fileno())
        check_budget()
        os.rename(tmp,o/'terminal.safetensors')
        _new_json(o/'terminal.json',dict(complete=True,actual_steps=actual,
                  dev_evaluations_started=0,held_inputs_read=False,
                  peak_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
                  elapsed=time.monotonic()-started))
    except BaseException as e:
        # Configuration/data failures aren't scientific negative results.
        _new_json(o/'stopped.json',dict(complete=False,actual_steps=actual,stopped=type(e).__name__))
        raise
    finally:
        signal.setitimer(signal.ITIMER_REAL,0);signal.signal(signal.SIGALRM,previous)

def gate_dev(complete_counts):
    """Aggregate only: new 18-root dev, two roots per each of nine conditions."""
    s=tuple(complete_counts)
    expect(len(s)==9 and all(type(k) is int and 0<=k<=2 for k in s),'not a nine-condition root aggregate')
    return sum(s)>=16 and min(s)>=1

def observe_single_readonly_forward(t, model, fwd):
    """Capture u/a/logits from the same native return frame, with no second computation.

    fwd calls the comparator exactly once on one complete prechosen root.
    Labels aren't needed to capture these float32 arrays.
    """
    expect(not model.training,'eval mode required')
    target=model.score_late.__func__.__code__
    seen={}
    calls=[0,0]
    def first(_model,_args):
        calls[0]+=1
        expect(calls[0]==1 and not t.is_grad_enabled(),'not one eval/no-grad forward')
    def actual(frame,event,arg):
        if event=='return' and isinstance(arg,t.Tensor):
            loc=frame.f_locals
            expect(arg is loc['result'] and not seen,'not a native late return')
            seen.update(u=loc['u'].detach().clone(),a=loc['seal'].slot_weights.detach().clone(),
                        logits=arg.detach().clone(),result_id=id(arg))
        return actual
    def tracer(frame,event,_):
        if event=='call' and frame.f_code is target:
            calls[1]+=1
            expect(calls[1]==1,'more than one late computation')
            return actual
        return None
    h=model.register_forward_pre_hook(first)
    previous=sys.gettrace()
    try:
        with t.no_grad():
            sys.settrace(tracer)
            out=fwd()
    finally:
        sys.settrace(previous)
        h.remove()
    expect(calls==[1,1] and seen.pop('result_id')==id(out),'unobserved or repeated native output')
    sizes={'u':(18,24),'a':(18,2,24),'logits':(18,3)}
    expect(all(x.shape==sizes[k] and x.dtype==t.float32 and x.device.type=='cpu' for k,x in seen.items()),
           'unexpected actual tensor dimensions')
    return seen

