"""Numerical child. Entry is only from the independently supervised Linux launcher."""
from __future__ import annotations
from contextlib import contextmanager, ExitStack
from dataclasses import replace
import gc
import hashlib
import math
import os
import sys
import time
from types import SimpleNamespace as NS
from unittest.mock import patch

from contract import (A,P,T,F,FIRST,FULL,DIRECT,TRAIN,C25,PREC,SEEDS,SPLITS,STEPS,
                      c,g,a3,fp,canon,need,same,slices,definition,number,validate_slice,
                      forward_plan,factor_check,meter,validate_payload,validate_mock)
import linux_compute as lc
import native
from linux_smoke import check_torch,load_torch
from v2j_associations import bind, direct_metadata


def tensor_digest_update(hasher,v):
    import torch
    hasher.update(memoryview(v.detach().contiguous().view(torch.uint8).numpy()).cast("B"))


def reader_sha(au,model):
    import torch
    need(not model.training and all(not p.requires_grad and p.dtype == torch.float32 and
         p.device.type=="cpu" and torch.isfinite(p).all() for p in model.parameters()),
         "reader must be frozen finite CPU FP32")
    return fp({k:au.tensor_hash(v.reshape(-1)) for k,v in model.state_dict().items()})


class Steps:
    """Reserve exactly one AdamW construction, meter pre/post hooks on actual calls."""
    def __init__(self,torch,n,progress):
        need(n in (1,STEPS),"invalid step allowance")
        self.t=torch
        self.n=n
        self.progress=progress
        self.active=False
        self.opt=None
        self.started=self.done=0

    def before(self,opt,*_):
        need(self.active and self.opt is opt and opt is not None and self.started==self.done
             and self.started<self.n, "update outside allowance")
        check_torch(self.t)
        group=opt.param_groups[0]
        intended=.00005+.00095*(1+math.cos(math.pi*self.done/self.n))/2
        need(len(opt.param_groups)==1 and group["weight_decay"]==.01 and group["eps"]==1e-8
             and group["betas"]==(.9,.999) and abs(group["lr"]-intended)<2e-14
             and not group["amsgrad"] and not group["maximize"], "optimizer or schedule drift")
        params=group["params"]
        need(tuple(map(id,params))==self.ids and all(p.requires_grad and p.grad is not None and
             p.dtype==self.t.float32 and p.device.type=="cpu" for p in params), "optimizer target")
        for seq in (params, [p.grad for p in params]):
            need(bool(self.t.isfinite(self.t.cat([p.detach().reshape(-1) for p in seq])).all()),
                 "nonfinite parameter or gradient")
        self.started+=1
        # Write-ahead; a killed worker cannot silently restart this arm.
        self.progress("step_reserved",started=self.started,completed=self.done)

    def after(self,opt,*_):
        need(self.active and self.opt is opt and self.started==self.done+1,"unmatched step")
        self.done+=1
        if self.done%32==0 or self.done==self.n:
            self.progress("step_completed",started=self.started,completed=self.done)

    @contextmanager
    def observe(self):
        init=self.t.optim.Optimizer.__init__
        def gate(obj,*args,**kw):
            need(self.active and self.opt is None and type(obj) is self.t.optim.AdamW,
                 "unauthorized optimizer")
            self.opt=obj
            init(obj,*args,**kw)
            self.ids=tuple(map(id,obj.param_groups[0]["params"]))
            obj.register_step_pre_hook(self.before)
            obj.register_step_post_hook(self.after)
        with patch.object(self.t.optim.Optimizer,"__init__",gate):
            yield

    @contextmanager
    def charge(self):
        need(not self.active and self.opt is None,"duplicate constructor window")
        self.active=True
        try:
            yield
        finally:
            self.active=False

    def close(self,model):
        need(not self.active and self.opt is not None and self.started==self.done==self.n and
             self.ids==tuple(map(id,model.parameters())) and len(set(self.ids))==len(self.ids)
             and abs(self.opt.param_groups[0]["lr"]-.00005)<2e-14 and
             all(int(self.opt.state[p]["step"])==self.n for p in model.parameters()),
             "unmatched optimizer state")
        return meter(self.n)


class Rows:
    """The pinned predictor requests only ordered 64-row slices. Materialize just those."""
    def __init__(self,au,blocks,weights,mask,view):
        self.au=au
        self.blocks=blocks
        self.weights=weights
        self.mask=mask
        self.shape=(len(mask),c.WIDTHS[view],2560)
        self.cursor=0

    def __len__(self):
        return self.shape[0]

    def __getitem__(self,sl):
        need(sl==slice(self.cursor,self.cursor+64),"unexpected reader batch")
        self.cursor=(self.cursor+64)%len(self)
        full=self.au.legacy.synthesize(self.au.PACKET,[v[sl] for v in self.blocks],
                                       self.weights,self.mask[sl,92])
        return full[:,:self.shape[1]]

    def new_zeros(self,shape):
        need(shape==(1,*self.shape[1:]),"unexpected empty query")
        z=self.blocks[0].new_zeros(shape)
        def expand_as(rows):
            need(rows is self,"query-only shape source")
            return z.expand(*self.shape)
        return NS(expand_as=expand_as)


def checked_eval(torch,au,ep,view,model,d,blocks,weights,info):
    if view==DIRECT:
        need(ep==T,"direct endpoint")
        signal=blocks[3]
        meta=au.isolated_coords(replace(d))
        want=info["direct_packet_sha256"]
    else:
        signal=Rows(au,blocks,weights,d.mask,view)
        meta=lc.prefix_meta(d) if view==FIRST else d
        want=info["packet_sha256"][view]
    n=len(d.examples)
    role=ep in (A,P)
    need(n==len(signal) and n%64==0 and signal.shape==(n,c.WIDTHS[view],192 if view==DIRECT else 2560)
         and meta.mask.shape==signal.shape[:2] and meta.coords.shape[:2]==signal.shape[:2],
         "wrong evaluation geometry")
    rev=None
    if role:
        y=au.leg._build_targets_tensor(ep,d.examples)
        rev=au.apply_role_permutation(meta.coords,y,True,ep)[0]
    passes=[(q,zero,revflag) for q in PREC for zero in ((False,True) if role else (False,))
            for revflag in ((False,True) if role else (False,))]
    idx=call=real=dark=0
    def observe(mod,args):
        nonlocal idx,call,real,dark,hasher
        need(mod is model and call<len(passes) and len(args)==3,"unexpected forward")
        q,zero,flip=passes[call]
        x,cc,vm=args
        sl=slice(idx,idx+64)
        need(x.dtype==(torch.bfloat16 if q=="bf16" else torch.float32)
             and x.shape==(64,*signal.shape[1:]) and torch.equal(vm,meta.mask[sl])
             and torch.equal(cc,(rev if flip else meta.coords)[sl]),"reader batch linkage")
        if zero:
            need(not x.count_nonzero(),"nonzero ablation")
            dark+=1
        else:
            tensor_digest_update(hasher,x)
            real+=1
        idx+=64
        if idx==n:
            need(zero or hasher.hexdigest()==want[q],"actual packet hash")
            hasher=hashlib.sha256()
            call+=1
            idx=0
    hasher=hashlib.sha256()
    hook=model.register_forward_pre_hook(observe)
    try:
        scores=au.evaluate(ep,model,signal,meta)
    finally:
        hook.remove()
    need(call==len(passes) and idx==0 and tuple(scores)==PREC,"incomplete paired pass")
    plan=dict(batch=64,members=n,real_forwards=real,zero_forwards=dark,precisions=list(scores))
    same(plan,forward_plan(ep,n),"forward count")
    return scores,plan


def factorial_input(au):
    """Independent data-only regeneration of the pinned 2×2; no reader or waveform retained."""
    import numpy as np
    import torch
    n=64
    rng=np.random.default_rng(6100026)
    t=np.arange(8192)
    noise=(rng.standard_normal((n,8192))+1j*rng.standard_normal((n,8192)))/2**.5
    scale=10.**rng.uniform(-3,1.5,n)
    levels=np.r_[rng.uniform(14,20,n//2),rng.uniform(22,30,n//2)]
    noise*=10**(-levels[:,None]/20)
    phase=rng.uniform(-np.pi,0,n)
    sign=rng.choice([-1,1],n)
    uf,ud,ur,ua,ub=rng.random((5,n))
    rise=np.array([0,8,16])[(ur*3).astype(int)]
    on=(ua*2433).astype(int)+128
    late=(ub*1473).astype(int)+3840
    cells={}
    for name,Fwide,Dwide in (("base",0,0),("F",1,0),("D",0,1),("FD",1,1)):
        carrier=sign*(uf*.17+[.05,.23][Fwide])
        dur=(ud*[1025,1089][Dwide]).astype(int)+[576,1728][Dwide]
        waves=[]
        for i in range(n):
            env=au.p._make_raised_cosine_envelope(8192,on[i],on[i]+dur[i],rise[i])
            v=scale[i]*(env*np.exp(1j*(2*np.pi*carrier[i]*t+phase[i]))+noise[i])
            waves.append(v.astype(np.complex64))
        waves.extend([np.roll(waves[i],late[i]-on[i]) for i in range(n)])
        targets=np.stack([np.r_[on,late],np.r_[on+dur,late+dur]],1)
        cells[name]=dict(x_sha256=au.tensor_hash(torch.from_numpy(np.stack(waves))),targets=targets.tolist())
    result=dict(cells=cells)
    factor_check(result)
    return result


@contextmanager
def data(torch,pp,sc,ep,key,seen,qr,weights,ref):
    """Ancillary metadata checked separately from derived bytes, like A3."""
    au=pp.au
    native.disk()
    d,xs=au.generate(ep,key,seen)
    name=ep+"/"+key
    base=native.design(au,d,ep,key,a3.PINS["slices"][name])
    need(len(xs)==base["members"] and all(x.waveform.shape==(8192,) and
         x.waveform.dtype.name=="complex64" for x in xs),"waveform shape")
    z=None
    if ep in (A,P):
        if key==TRAIN:
            z=au.schedule(d.examples)
            d.info["roles"]=dict(seed=au.ROLE_SEED,epochs=len(z),parents=2048,swapped_per_stratum=128,
                                 odd_is_complement=True,swapped_per_parent=20,digest=au.tensor_hash(z))
        else:
            d.info["earlier_first"]=[int(e.query_intervals[0][0]<e.query_intervals[1][0])
                                     for e in d.examples]
    with sc.banks(xs,qr,d,(C25,)) as (raw,h):
        need(not xs and set(h)=={C25},"bank inventory")
        blocks=(*raw,h[C25])
        need(sum(x.untyped_storage().nbytes() for x in blocks)==c.BITS[FULL]*len(d.examples)//4096
             and d.mask[:,92:].all() and not any(v.requires_grad for v in blocks),
             "storage, inactive H or unsealed bank")
        for field in ("ordered_members_sha256","member_order_sha256","targets_sha256","windows_sha256",
                      "mask_sha256","coord92_sha256","mask92_sha256","valid_rows"):
            d.info[field]=base[field]
        d.info["compact_raw_sha256"]=[au.tensor_hash(a) for a in raw]
        need(d.info["H_sha256"]=={C25:au.tensor_hash(blocks[3])},"C25 hash")
        if ep==T and key!=TRAIN:
            direct_metadata(au,au.isolated_coords(replace(d)),blocks[3],d.info)
        packet,inv=native.stream(au,raw,blocks[3],weights,d.coords,d.mask,inverse=(key!=TRAIN))
        d.info["packet_sha256"]=packet
        if key!=TRAIN:
            need(0<inv["relative_frobenius"]<.01,"inverse gate")
            d.info["bf16_Ut_inverse"]={C25:inv}
        pin=validate_slice(ep,key,d.info,ref)
        yield d,blocks,z,pin
        need(au.tensor_hash(d.coords)==d.info["coord_sha256"] and
             au.tensor_hash(d.mask)==d.info["mask_sha256"] and fp(d.targets)==d.info["targets_sha256"]
             and (z is None or au.tensor_hash(z)==base["role_sha256"]) and
             [au.tensor_hash(u) for u in blocks]==[*d.info["compact_raw_sha256"],d.info["H_sha256"][C25]]
             and pin==validate_slice(ep,key,d.info,ref),"mutated input")
        del blocks


def fit_one(torch,pp,f,d,blocks,weights,z,steps,progress):
    ep=f.endpoint
    check_torch(torch)
    t=time.monotonic()
    bases=pp.factored_bases(weights)
    def on_epoch(p):
        need(p["step"]==steps.done,"trajectory detached")
        progress("trajectory",point=p)
    with steps.charge():
        if f.view==DIRECT:
            model,stats=lc.direct_fit(pp.au,pp.au.isolated_coords(replace(d)),blocks[3],f.seed)
        elif f.view==FULL:
            need(ep in (T,F) and z is None,"unexpected full116 role fit")
            model,stats=pp.fit_full_v2i(ep,blocks,bases,d,seed=f.seed,progress=on_epoch)
        else:
            src,bb=lc.compact_prefix(blocks,bases)
            short=lc.prefix_meta(d)
            with lc.prefix_protocol(pp):
                if ep in (A,P):
                    model,stats=pp.fit_a_v2i(ep,src,bb,short,z,seed=f.seed,progress=on_epoch)
                else:
                    model,stats=pp.fit_full_v2i(ep,src,bb,short,seed=f.seed,progress=on_epoch)
    elapsed=time.monotonic()-t
    measured=steps.close(model)
    need(stats["total_steps"]==STEPS and math.isfinite(stats["train_final_loss"]),"fit incomplete")
    uid=reader_sha(pp.au,model)
    usage=g.current_guards()
    rec=dict(seed=f.seed,variant=C25,design=f.design,scores={},fit=stats,fit_wall_s=elapsed,
             vm_peak_so_far_bytes=usage["vm_peak_bytes"],rss_peak_so_far_bytes=usage["max_rss_bytes"],
             input_rows=c.WIDTHS[f.view],reader_sha256=uid)
    if f.view==DIRECT:
        rec["train_tokens_sha256"]=d.info["H_sha256"][C25]
    return model,rec,measured


def real(torch,pp,sc,args,index,ref,progress):
    import basis
    f=number(index)
    ep=f.endpoint
    report=dict(scope="LINUX_ONE_ARM",arm=definition(index),endpoints={},input_slices={},
                evaluation_calls={},factorial_reference=None)
    row=report["endpoints"][ep]=dict(slices={},full116={},first92={},direct={})
    steps=Steps(torch,STEPS,progress)
    seen=set()
    with steps.observe():
        progress("basis")
        qr,weights,provenance=native.load_reference(torch,pp.au,args.cache,a3.ANCHOR)
        same(provenance,ref["worker"]["report"]["reference"],"A3 basis")
        report["reference"]=provenance
        progress("train_input")
        with data(torch,pp,sc,ep,TRAIN,seen,qr,weights,ref) as bundle:
            d,blocks,z,pin=bundle
            row["slices"][TRAIN]=d.info
            report["input_slices"][TRAIN]=pin
            model,rec,measured=fit_one(torch,pp,f,d,blocks,weights,z,steps,progress)
            report["step_meter"]=measured
            row[f.view][f.tag]=rec
            del d,blocks,z,bundle
        progress("trained",reader_sha256=rec["reader_sha256"],step_meter=measured)
        gc.collect()
        for key in SPLITS[ep]:
            progress("input_"+key,reader_sha256=rec["reader_sha256"],step_meter=measured)
            with data(torch,pp,sc,ep,key,seen,qr,weights,ref) as bundle:
                d,blocks,z,pin=bundle
                row["slices"][key]=d.info
                need(z is None and d.info["seed"]!=c.DATA[TRAIN],"training role during eval")
                report["input_slices"][key]=pin
                scores,calls=checked_eval(torch,pp.au,ep,f.view,model,d,blocks,weights,d.info)
                report["evaluation_calls"][key]=calls
                if ep in (A,P):
                    for item in scores.values():
                        item["odd_bias"]=sc.odd_bias(ep,item,d.targets,rec["fit"]["train_final_loss"])
                rec["scores"][key]=scores
                bind(f,rec,key,d.info)
                if key==c.ID and f.view==DIRECT and f.seed==SEEDS[0]:
                    report["factorial_reference"]=factorial_input(pp.au)
                    meta=pp.au.isolated_coords(replace(d))
                    rec["factorial"]=pp.au.factorial(model,C25,meta.coords,meta.mask)
                    del meta
                need(reader_sha(pp.au,model)==rec["reader_sha256"],"reader drift")
                del d,blocks,bundle
            progress("scored_"+key,reader_sha256=rec["reader_sha256"],step_meter=measured,
                     completed_splits=list(rec["scores"]),scores_sha256=fp(rec["scores"]))
            gc.collect()
        basis.prehash(args.cache,c)
        need(pp.au.tensor_hash(weights[1][pp.au.RECON])==a3.spec.LINUX_U,"basis changed")
        same(steps.close(model),measured,"post-fit step drift")
        report["reader_unchanged"]=True
    return report


def artificial(torch,pp,sc,progress):
    """One disposable AdamW step on random maps, no production data or model loaders."""
    au=pp.au
    need("STAGE14_PUBLIC_CACHE_DIR" not in os.environ,"mock cannot see a cache")
    def forbidden(*_,**kw):
        raise RuntimeError("no real inputs, inherited fits or generators in mock")
    steps=Steps(torch,1,progress)
    negatives=[]
    def rejected(tag,reason,fn):
        try:
            fn()
        except ValueError as err:
            need(str(err)==reason,"wrong failure: "+tag)
            negatives.append(tag)
        else:
            raise ValueError("failed negative: "+tag)
    fixtures={}
    with ExitStack() as s:
        for mod,names in ((torch,("load",)),(pp,("_fit","fit_full_v2i","fit_a_v2i")),
                (au,("sources","banks","generate","factorial","fit")),
                (au.direct,("generate",)),(sc,("banks","_dataset")),(lc,("direct_fit","train"))):
            for name in names:
                s.enter_context(patch.object(mod,name,forbidden))
        s.enter_context(steps.observe())
        rejected("blocked_before","update outside allowance",lambda:steps.before(None))
        torch.manual_seed(740520)
        blocks=tuple(s.enter_context(au.mapped((4096,*dim))) for dim in au.DIMS)
        for block in blocks:
            block.normal_()
        ps=[(torch.randn(2560,w)/math.sqrt(w),.7) for _,w in au.DIMS[:3]]
        weights=(ps,{au.RECON:torch.randn(2560,192)/math.sqrt(192)},None)
        bases=pp.factored_bases(weights)
        coords=torch.rand(4096,116,17)
        coords[:,:92,16]=0
        coords[...,10:14]=0
        mask=torch.ones((4096,116),dtype=torch.bool)
        m=pp.new_probe(T)
        scale=pp.compute_train_only_coord_scale_factored(m,blocks,bases,coords,mask)
        m.set_coord_scale(scale["alpha"])
        with steps.charge():
            opt,_=pp.configure_v2i_probe(m,**c.CFG)
            sched=torch.optim.lr_scheduler.CosineAnnealingLR(opt,T_max=1,eta_min=.00005)
            xp=pp.factored_forward(m,[v[:128] for v in blocks],bases,coords[:128],mask[:128])
            loss=torch.nn.functional.mse_loss(xp,torch.rand_like(xp))
            loss.backward()
            torch.nn.utils.clip_grad_norm_(m.parameters(),1.,error_if_nonfinite=True)
            before=au.tensor_hash(m.tok_proj.weight)
            opt.step()
            sched.step()
            rejected("blocked_second","update outside allowance",lambda:steps.before(opt))
        need(before!=au.tensor_hash(m.tok_proj.weight),"mock update did nothing")
        measured=steps.close(m)
        m.zero_grad(set_to_none=True)
        m.eval().requires_grad_(False)
        del xp,loss
        progress("synthetic_controls")
        batch=tuple(v[:128] for v in blocks)
        mask=mask[:128]
        coords=coords[:128]
        packet,_=native.stream(au,batch[:3],batch[3],weights,coords,mask,inverse=False)
        info=dict(packet_sha256=packet,direct_packet_sha256={
            "fp32":native.bytehash(batch[3]),"bf16":native.bytehash(batch[3].bfloat16())})
        # Independent comparison to the original materialized path at the same batch boundary.
        with torch.no_grad():
            full=au.legacy.synthesize(au.PACKET,list(batch),weights,mask[:,92])
        for ep,view in ((T,FULL),(T,FIRST),(T,DIRECT),(A,FIRST)):
            if view==DIRECT:
                model=au.p.CalibratedPhase1ShallowProbe(192,2).eval().requires_grad_(False)
            elif ep==A:
                model=pp.new_probe(A).eval().requires_grad_(False)
            else:
                model=m
            xcoords=coords.clone()
            examples=[NS(query_intervals=((1,2),(4,6)) if i%2 else ((4,6),(1,2)),
                         target_value=((1 if i<64 else -1) if ep==A else (32+i,1500+i)))
                      for i in range(128)]
            if ep==A:
                xcoords[...,10:14]=torch.rand(128,116,4)
            d=au.direct.Dataset(xcoords,mask,examples,[e.target_value for e in examples],{})
            if view==DIRECT:
                x,meta=batch[3],au.isolated_coords(replace(d))
            elif view==FIRST:
                x,meta=full[:,:92],lc.prefix_meta(d)
            else:
                x,meta=full,d
            predicted,calls=checked_eval(torch,au,ep,view,model,d,batch,weights,info)
            same(predicted,au.evaluate(ep,model,x,meta),"stream/materialized disagreement")
            fixtures[ep+"/"+view]=dict(sha256=fp(predicted),calls=calls)
            if view==FULL:
                bad=dict(info,packet_sha256={FULL:dict(packet[FULL],fp32="0"*64)})
                rejected("tampered_packet","actual packet hash",
                    lambda:checked_eval(torch,au,ep,view,model,d,batch,weights,bad))
            del x,meta,model,d,predicted
        del batch,blocks,block,full
        gc.collect()
    result=dict(scope="SYNTHETIC_ONLY",historical_fits=0,historical_updates=0,checkpoint_reads=0,
                fixtures=fixtures,negative_controls=negatives,stream_equals_materialized=True,
                step_meter=measured)
    validate_mock(result)
    return result


def execute(args,inputs,ref,progress):
    need("torch" not in sys.modules and g.GUARD,"late guard")
    native.disk()
    m,verify=c.bound_sources()
    need(m["head"]==c.PIN and verify._cpu_build()==c.TORCH and "torch" not in sys.modules,
         "unexpected source/build")
    torch=load_torch()
    from research.stage14_open_signal import phase2_v2i_probe_protocol as pp
    old=a3.ANCHOR["result"]
    need(torch.backends.cpu.get_cpu_capability()==old["cpu_capability"] and
         torch.version.git_version==old["torch_git"] and
         a3.spec.sha(torch.__config__.show().encode())==old["torch_config_sha256"]
         and tuple(pp.au.DIMS)==native.DIMS and canon(pp.V2I_ABSORB_CFG)==canon(c.CFG)
         and pp.COMPACT_BYTES==c.BITS[FULL] and pp.au.SEEDS==c.DATA
         and pp.au.FIT_SEED==pp.au.ROLE_SEED==pp.au.p.PHASE2_PROBE_FIT_SEED==SEEDS[0],
         "CPU or protocol drift")
    check_torch(torch)
    if args.action=="mock":
        need(ref is None and inputs["arm"] is None,"mock reference")
        answer=artificial(torch,pp,verify.sc,progress)
    else:
        need(args.action=="arm" and ref is not None,"unauthorized role")
        i=inputs["arm"]["index"]
        answer=real(torch,pp,verify.sc,args,i,ref,progress)
        validate_payload(answer,i,ref,g.current_guards()["vm_peak_bytes"])
    check_torch(torch)
    return answer
