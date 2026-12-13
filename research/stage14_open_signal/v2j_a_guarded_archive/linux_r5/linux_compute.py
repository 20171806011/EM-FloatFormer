"""Linux-only production adapter: pinned numerics and a mandatory 13-slice prepass."""
from __future__ import annotations

from contextlib import contextmanager
from dataclasses import replace
import copy
import gc
import hashlib
import math
import os
import time
from unittest.mock import patch

from v2j_contract import (
    A,P,T,F,TRAIN,PROMO,ID,HELD,SPLITS,SEEDS,C25,PREC,CFG,TORCH,WEIGHTS,U,BETA,
    FULL,FIRST,DIRECT,BITS,WIDTHS,Fit,fits,tag,must,equal_slices,
    canonical,fingerprint,
)


from linux_guard import current_guards
from linux_smoke import check_torch
from v2j_associations import bind, ordered_members, direct_metadata


def prefix_inputs(signal, coords, mask):
    """A real shorter sequence, never zero padding behind a 116-row mask."""
    n = len(signal)
    must(signal.shape[:2]==(n,116) and coords.shape==(n,116,17) and mask.shape==(n,116),
         "input must be a complete packet")
    c = coords[:,:92,:]
    must(not c[...,16].any(), "17th prefix coordinate must be zero")
    return signal[:,:92,:], c, mask[:,:92]


def prefix_meta(d):
    n = len(d.coords)
    must(d.coords.shape==(n,116,17) and d.mask.shape==(n,116), "packet metadata mismatch")
    c,m = d.coords[:,:92,:].contiguous(), d.mask[:,:92].contiguous()
    must(not c[...,16].any(), "prefix coordinate 17 must be zero")
    return replace(d,coords=c,mask=m)


def compact_prefix(sources, bases):
    must(len(sources)==len(bases)==4 and [x.shape[1] for x in sources]==[64,24,4,24],
         "wrong compact packet partition")
    return tuple(sources[:3]), tuple(bases[:3])


def finish_scale(st_sum,sc_sum,count,width):
    must(count>0 and width>0 and all(math.isfinite(s) and s>=0 for s in (st_sum,sc_sum)),
         "invalid calibration totals")
    st,sc = (math.sqrt(s/(count*width)) for s in (st_sum,sc_sum))
    raw = 1.0 if st<=1e-8 else st/max(sc,1e-8)
    alpha = 1.0 if st<=1e-8 else min(max(raw,1e-3),10.)
    return dict(alpha=alpha,raw_alpha=raw,S_t=st,S_c=sc,alpha_min=1e-3,alpha_max=10.,
                alpha_clipped=alpha!=raw,st_zero_fallback=st<=1e-8,eps=1e-8,
                calib_split_id=TRAIN,valid_token_count=count)


@contextmanager
def prefix_protocol(pp):
    """Temporarily narrow *only* the block count, byte budget and calibration.
    The same original fit_a_v2i/fit_full_v2i loop, query guards, optimizer,
    projection, attention, and target handling service both views. Single worker.
    """
    import torch
    old = pp.TOKEN_SLICES
    must(old==(slice(0,64),slice(64,88),slice(88,92),slice(92,116))
         and pp.COMPACT_BYTES==BITS[FULL], "prefix context nested or source drift")

    @torch.no_grad()
    def calibrate(probe, sources, bases, coords, mask, *, calib_split_id=TRAIN, batch_size=256):
        n = len(coords)
        must(calib_split_id==TRAIN and batch_size==256 and len(sources)==len(bases)==3
             and coords.shape==(n,92,17) and mask.shape==(n,92) and mask.dtype==torch.bool
             and not coords[...,16].count_nonzero() and n>0, "invalid prefix calibration")
        for src, shape in zip(sources, pp.au.DIMS[:3], strict=True):
            must(src.shape==(n,*shape) and src.dtype==torch.float32 and src.device.type=="cpu",
                 "wrong first92 source")
        sums = [0.,0.]
        count = 0
        for i in range(0,n,batch_size):
            sl = slice(i,i+batch_size)
            x,c,vm = [v[sl] for v in sources],coords[sl].float(),mask[sl]
            must(all(torch.isfinite(t).all() for t in (*x,c)), "nonfinite input")
            token = pp._factored_tok_proj(probe.tok_proj.weight,None,x,bases,vm)
            must(token.shape==(len(c),92,probe.width), "unexpected train projection shape")
            for j, projected in enumerate((token,probe.coord_proj(c))):
                z = projected-projected.mean(-1,keepdim=True)
                sums[j] += float(z[vm].double().square().sum())
            count += int(vm.sum())
        return finish_scale(*sums,count,probe.width)

    with patch.object(pp,"TOKEN_SLICES",old[:3]), patch.object(pp,"COMPACT_BYTES",BITS[FIRST]), \
            patch.object(pp,"compute_train_only_coord_scale_factored",calibrate):
        yield
    must(pp.TOKEN_SLICES==old and pp.COMPACT_BYTES==BITS[FULL],"prefix context not restored")


def prefix_parity(pp, d, raw, h, weights):
    """Fresh, pre-update 128-member comparison; independent 92-row materialization."""
    import torch
    au = pp.au
    must(d.info["split"]==TRAIN and d.info["seed"]==2241000 and len(h)==128, "training prefix only")
    c,vm = d.coords[:128],d.mask[:128]
    full = au.legacy.synthesize(au.PACKET,[*raw,h],weights,vm[:,92])
    x,cc,mm = prefix_inputs(full,c,vm)
    src,bases = compact_prefix((*raw,h), pp.factored_bases(weights))
    direct = torch.cat([torch.nn.functional.linear(v,q)*b for v,(q,b) in zip(src,bases,strict=True)],1)
    au.bit_equal(x,direct)
    del direct
    xp,cp,mp = (z[:3].clone() for z in (full,c,vm))
    xp[:,92:].add_(19.0)
    cp[:,92:].sub_(23.0)
    mp[:,92:].logical_not_()
    altered = prefix_inputs(xp,cp,mp)
    for original, changed in zip((x,cc,mm),altered,strict=True):
        au.bit_equal(original[:3],changed)
    torch.manual_seed(SEEDS[1])
    ref = pp.new_probe(A)
    alt = copy.deepcopy(ref)
    with prefix_protocol(pp):
        a = pp.opt_a.compute_train_only_coord_scale(ref,x,cc,mm,calib_split_id=TRAIN)
        b = pp.compute_train_only_coord_scale_factored(alt,src,bases,cc,mm)
        must(a["valid_token_count"]==b["valid_token_count"] and a["S_c"]==b["S_c"],
             "calibration not comparable")
        diff = {k+"_rel_diff":abs(a[k]-b[k])/max(a[k],1e-12) for k in ("S_t","alpha")}
        for model in (ref,alt):
            model.set_coord_scale(a["alpha"])
        y = pp._targets(A,d.examples[:128],ref.out_dim)
        out = ref(x,cc,mm)
        fast = pp.factored_forward(alt,src,bases,cc,mm)
        diff["forward_max_abs"] = float((out.detach()-fast.detach()).abs().max())
        for result in (out,fast):
            pp.leg._compute_probe_loss(A,result,y).backward()

        def relative(a,b):
            return float((a-b).norm()/a.norm().clamp_min(1e-12))
        diff["grad_rel_l2"] = relative(*[torch.cat([p.grad.flatten() for p in model.parameters()])
                                               for model in (ref,alt)])
        diff["tok_grad_rel_l2"] = relative(ref.tok_proj.weight.grad,alt.tok_proj.weight.grad)
        diff.update(pp.check_forward_absorb(ref,alt,x,cc,mm))
        with torch.no_grad():
            for model in (ref,alt):
                for bf in (False,True):
                    a0 = x[:3].bfloat16() if bf else x[:3]
                    a1 = altered[0].bfloat16() if bf else altered[0]
                    au.bit_equal(model(a0,cc[:3],mm[:3]),model(a1,altered[1],altered[2]))
    for key,value in diff.items():
        must(0<=value<(1e-4 if "grad" in key else 1e-5),"prefix parity failed: "+key)
    return dict(endpoint=A,split=TRAIN,seed=SEEDS[1],variant=C25,batch_size=128,
                materialized_shape=list(x.shape),prefix_bitwise=True,tail_invariant=True,
                H128_sha256=au.tensor_hash(h),sha256_x=d.info["sha256_x"],passed=True,**diff)


def parity(sc, pp, qr, weights, archive):
    full = sc.startup_parity(qr,weights,dict(endpoints=archive["refs"]))
    for field,value in archive["parity"].items():
        exact("full116/parity/"+field,value,full[field])
    exact("full116/parity",archive["parity"],full)
    gc.collect()
    d,xs,_ = sc._dataset(A,TRAIN,set(),archive["refs"][A])
    del xs[128:]
    with sc.banks(xs,qr,d,(C25,)) as (raw,h):
        first = prefix_parity(pp,d,raw,h[C25],weights)
    must(first["H128_sha256"]==full["H128_sha256"] and first["sha256_x"]==full["sha256_x"],
         "parity not on same prefix")
    return {FULL:full,FIRST:first}


def direct_fit(au,d,sketch,seed):
    """Legacy calibration retained; seed passed to BOTH initialization and shuffling."""
    import torch
    must(d.info["seed"]==2241000 and d.info["split"]==TRAIN and sketch.shape==(4096,24,192)
         and d.coords.shape==(4096,24,16) and seed in SEEDS,"illegal direct fit")
    torch.manual_seed(seed)
    q = au.p.CalibratedPhase1ShallowProbe(192,2)
    calib = au.p.compute_train_only_coord_scale(q,sketch,d.coords,d.mask,calib_split_id=TRAIN)
    # The pinned fast path would otherwise retry a non-finite fit via the slow
    # path. Reject that fallback, keeping both original identity guards equal.
    def forbid_retry(*args, **kw):
        raise FloatingPointError("legacy diagnostic would have retried; no extra updates allowed")
    must(au.p.fit_opt_a_probe is au.p._ORIG_FIT_OPT_A_PROBE,"legacy source not pristine")
    with patch.object(au.p,"fit_opt_a_probe",forbid_retry), \
            patch.object(au.p,"_ORIG_FIT_OPT_A_PROBE",forbid_retry):
        probe,stats = au.p._fit_opt_a_probe_fast(endpoint=T,probe_kind="shallow",train_tokens=sketch,
            train_coords=d.coords,train_mask=d.mask,train_examples=d.examples,d_model=192,
            coord_scale=calib["alpha"],initial_state_dict=q.state_dict(),device="cpu",epochs=40,
            batch_size=128,seed=seed)
    must(stats["total_steps"]==1280 and stats["n_params"]==80706,"wrong direct fit")
    stats.update(endpoint=T,seed=seed,calib=calib,probe_kind="shallow",config="legacy_external_alpha",
                 coord_scale=float(probe.coord_scale),train_final_loss=stats["final_loss"])
    return probe.eval().requires_grad_(False),stats


def packet_hashes(chunks):
    """Streaming row-major byte hashes, never a full train matrix."""
    import torch
    dig = {v:{p:hashlib.sha256() for p in PREC} for v in (FULL,FIRST)}
    count = 0
    with torch.no_grad():
        for xyz in chunks:
            must(xyz.shape[1:]==(116,2560) and xyz.dtype==torch.float32 and len(xyz)<=64,
                 "invalid materialized packet")
            count += len(xyz)
            for name,values in (("fp32",xyz),("bf16",xyz.bfloat16())):
                must(torch.isfinite(values).all(),"nonfinite packet")
                for view in dig:
                    buf = values[:,:WIDTHS[view]].contiguous().view(torch.uint8)
                    dig[view][name].update(memoryview(buf.numpy()).cast('B'))
                    del buf
    must(count in (4096,1024),"missing packet members")
    return {k:{q:h.hexdigest() for q,h in r.items()} for k,r in dig.items()}


def digest_inputs(au,d,orig,ep,key):
    """No evaluation query/target leaves this record for training."""
    import torch
    info = d.info
    must(info["H_sha256"].keys()=={C25} and info["H_sha256"][C25]==orig["H_sha256"][C25],
         "C25 historical sketch mismatch")
    n = 4096 if key==TRAIN else 1024
    must(d.coords.shape==(n,116,17) and d.mask.shape==(n,116) and len(d.examples)==n
         and d.mask.dtype==torch.bool and not d.coords[:,:92,16].any(), "wrong packet metadata")
    base = au.leg.build_phase1_token_valid_mask(d.examples)
    must(torch.equal(d.mask[:,:92],base) and torch.equal(d.mask[:,92:],base[:,64:88]),
         "mask mismatch")
    au.bit_equal(d.coords[:,:92,:16],au.leg.build_phase1_coord_features(d.examples))
    if ep in (T,F):
        must(not d.coords[...,10:14].any(),"nonzero Design B queries")
    if ep in (A,P):
        must(info.get("roles",{})==orig.get("roles",{}),"role mismatch")
    must(not d.mask[:,92:].logical_not().any(),"expected all active historical relational slots")
    order = [(str(ex.parent_group_id),str(ex.stratum_id),str(ex.template_id)) for ex in d.examples]
    must(order[:n//2]==order[n//2:] and all(ex.member_index==int(i>=n//2)
         for i,ex in enumerate(d.examples)), "unpaired historical parent order")
    info.update(mask_sha256=au.tensor_hash(d.mask),coord92_sha256=au.tensor_hash(d.coords[:,:92]),
                mask92_sha256=au.tensor_hash(d.mask[:,:92]),member_order_sha256=fingerprint(order),
                ordered_members_sha256=ordered_members(d),
                targets_sha256=fingerprint(d.targets),valid_rows={FULL:int(d.mask.sum()),FIRST:int(base.sum())})


def train(ep,sc,pp,qr,weights,ref,row,save,admitted):
    import torch
    au = pp.au
    seen = set()
    d,xs,z = sc._dataset(ep,TRAIN,seen,ref)
    with sc.banks(xs,qr,d,(C25,)) as (raw,h):
        digest_inputs(au,d,ref["slices"][TRAIN],ep,TRAIN)
        equal_slices(ref["slices"][TRAIN],d.info)
        row["slices"][TRAIN] = d.info
        # Copy only compact source blocks. No model retains a mapped training view.
        compact = pp.clone_sources(raw,h[C25],d.mask)
    del raw,h,xs
    gc.collect()
    bases = pp.factored_bases(weights)
    def materialize():
        for i in range(0,4096,64):
            sl = slice(i,i+64)
            yield au.legacy.synthesize(au.PACKET,[a[sl] for a in compact],weights,d.mask[sl,92])
    d.info["packet_sha256"] = packet_hashes(materialize())
    compare_admitted(admitted,ep,TRAIN,d.info)
    shortened = prefix_meta(d)
    short_sources,short_bases = compact_prefix(compact,bases)
    models = {}
    for f in (v for v in fits() if v.endpoint==ep):
        must(f.tag not in row[f.view] and f.tag not in models,"fit would overwrite a record")
        def progress(point):
            save(dict(endpoint=ep,view=f.view,seed=f.seed,**point))
        start = time.perf_counter()
        check_torch(torch)
        progress(dict(step=0))
        if f.view==DIRECT:
            # Mask gate is asserted uniformly active; preserve the historical direct H bytes.
            must(au.tensor_hash(compact[3])==d.info["H_sha256"][C25],"direct H altered")
            model,stats = direct_fit(au,au.isolated_coords(replace(d)),compact[3],f.seed)
        elif f.view==FULL:
            must(ep in (T,F) and z is None,"full role evidence must be reused")
            model,stats = pp.fit_full_v2i(ep,compact,bases,d,seed=f.seed,progress=progress)
        else:
            with prefix_protocol(pp):
                if ep in (A,P):
                    model,stats = pp.fit_a_v2i(ep,short_sources,short_bases,shortened,z,seed=f.seed,progress=progress)
                else:
                    model,stats = pp.fit_full_v2i(ep,short_sources,short_bases,shortened,seed=f.seed,progress=progress)
        must(stats["total_steps"]==1280 and math.isfinite(stats["train_final_loss"]),"incomplete fit")
        must(not model.training and all(not p.requires_grad and p.device.type=="cpu"
             and p.dtype==torch.float32 for p in model.parameters()),"reader must be frozen CPU FP32")
        models[f.tag] = model
        usage=current_guards()
        record = row[f.view][f.tag] = dict(seed=f.seed,variant=C25,design=f.design,scores={},fit=stats,
                    fit_wall_s=time.perf_counter()-start,vm_peak_so_far_bytes=usage["vm_peak_bytes"],
                    rss_peak_so_far_bytes=usage["max_rss_bytes"],
                    input_rows=WIDTHS[f.view],reader_sha256=fingerprint(
                       {k:au.tensor_hash(v.reshape(-1)) for k,v in model.state_dict().items()}))
        if f.view==DIRECT:
            record["train_tokens_sha256"] = d.info["H_sha256"][C25]
        save(None)
    return models, seen


def evaluate(ep,key,sc,pp,qr,weights,ref,row,models,seen,save,admitted):
    """One 1024x116x2560 mapping. The 92-token branch sees an actual shorter tensor."""
    au = pp.au
    must(key in SPLITS[ep],"nonhistorical evaluation")
    d,xs,z = sc._dataset(ep,key,seen,ref)
    must(z is None and d.info["seed"]!=2241000,"evaluation entered training")
    with sc.banks(xs,qr,d,(C25,)) as (raw,h):
        digest_inputs(au,d,ref["slices"][key],ep,key)
        row["slices"][key] = d.info
        if ep==T:
            isolated = au.isolated_coords(replace(d))
            direct_metadata(au,isolated,h[C25],d.info)
            for s in SEEDS:
                t = tag(DIRECT,s)
                run = row[DIRECT][t]
                run["scores"][key] = au.evaluate(ep,models[t],h[C25],isolated)
                if key==ID and s==SEEDS[0]:
                    # V2F _Selected maps its *second* sketch to both legacy factorial outputs.
                    run["factorial"] = au.factorial(models[t],C25,isolated.coords,isolated.mask)
        with au.ambient_rows(au.PACKET,[*raw,h[C25]],weights,d.mask[:,92]) as buf:
            must(buf.shape==(1024,116,2560),"oversized ambient mapping")
            inv = au.round_trip(buf[:,au.REL],h[C25],weights[1][au.RECON],weights[0][1][1])
            must(0<inv["relative_frobenius"]<.01,"invalid inverse")
            d.info["bf16_Ut_inverse"] = {C25:inv}
            equal_slices(ref["slices"][key],d.info)
            d.info["packet_sha256"] = packet_hashes(buf.split(64))
            compare_admitted(admitted,ep,key,d.info)
            if ep==T:
                for s in SEEDS:
                    bind(Fit(ep,DIRECT,s),row[DIRECT][tag(DIRECT,s)],key,d.info)
            x,c,m = prefix_inputs(buf,d.coords,d.mask)
            shortened = replace(d,coords=c.contiguous(),mask=m.contiguous())
            for f in (j for j in fits() if j.endpoint==ep and j.view!=DIRECT):
                run = row[f.view][f.tag]
                signal,meta = (x,shortened) if f.view==FIRST else (buf,d)
                must(signal.shape[:2]==meta.mask.shape==meta.coords.shape[:2]==(1024,WIDTHS[f.view]),
                     "reader input length mismatch")
                scores = run["scores"][key] = au.evaluate(ep,models[f.tag],signal,meta)
                must(tuple(scores)==PREC,"missing paired precision")
                if ep in (A,P):
                    for r in scores.values():
                        r["odd_bias"] = sc.odd_bias(ep,r,d.targets,run["fit"]["train_final_loss"])
                bind(f,run,key,d.info)
                del signal,meta
            del x,c,m,shortened,buf
    save(None)


def exact(field,expected,actual):
    if canonical(expected)!=canonical(actual):
        def brief(z):
            return z if type(z) in (str,int,float,bool) else fingerprint(z)
        raise ValueError(f"historical mismatch {field} expected={brief(expected)} actual={brief(actual)}")


def compare_admitted(admitted,ep,key,info):
    must(admitted["passed"] is True and len(admitted["slices"])==13 and
         admitted["historical_updates_before_admission"]==0,"no complete pre-admission receipt")
    exact(ep+"/"+key+"/admission_repeat",admitted["slices"][ep+"/"+key],fingerprint(info))


def precheck_slice(au,sc,ep,key,seen,qr,weights,ref):
    """Recompute pre-update metadata; compare every archived overlap, never fill missing fields."""
    pin=ref["slices"][key]
    d,xs=au.generate(ep,key,seen)
    name=ep+"/"+key+"/"
    if ep in (A,P):
        if key==TRAIN:
            z=au.schedule(d.examples)
            exact(name+"role_schedule",pin["roles"]["digest"],au.tensor_hash(z))
            d.info["roles"]=dict(pin["roles"])
        else:
            d.info["earlier_first"]=[int(e.query_intervals[0][0]<e.query_intervals[1][0])
                                     for e in d.examples]
    for k,value in d.info.items():
        exact(name+k,pin[k],value)
    if key!=TRAIN:
        exact(name+"ordered_targets",pin["targets"],d.targets)
    with sc.banks(xs,qr,d,(C25,)) as (raw,h):
        exact(name+"H_sha256",pin["H_sha256"][C25],d.info["H_sha256"][C25])
        digest_inputs(au,d,pin,ep,key)
        if key==TRAIN:
            def materialize():
                for i in range(0,4096,64):
                    sl=slice(i,i+64)
                    yield au.legacy.synthesize(au.PACKET,[x[sl] for x in (*raw,h[C25])],
                                               weights,d.mask[sl,92])
            d.info["packet_sha256"]=packet_hashes(materialize())
        else:
            if ep==T:
                direct_metadata(au,au.isolated_coords(replace(d)),h[C25],d.info)
            with au.ambient_rows(au.PACKET,[*raw,h[C25]],weights,d.mask[:,92]) as buf:
                must(buf.shape==(1024,116,2560),"wrong ambient prepass")
                inv=au.round_trip(buf[:,au.REL],h[C25],weights[1][au.RECON],weights[0][1][1])
                if C25 in pin["bf16_Ut_inverse"]:
                    for k,value in pin["bf16_Ut_inverse"][C25].items():
                        exact(name+"bf16_Ut_inverse/"+k,value,inv[k])
                must(0<inv["relative_frobenius"]<.01,"invalid prepass inverse")
                d.info["bf16_Ut_inverse"]={C25:inv}
                d.info["packet_sha256"]=packet_hashes(buf.split(64))
                del buf
        equal_slices(pin,d.info)
    summary={k:d.info[k] for k in ("seed","pairs","sha256_x","coord_sha256","mask_sha256",
             "ordered_members_sha256","targets_sha256","packet_sha256","coord92_sha256","mask92_sha256")}
    summary.update(H_sha256=d.info["H_sha256"][C25],archived_fields=sorted(pin),
                   role_sha256=pin.get("roles",{}).get("digest"),
                   historical_92_reference=False,archived_training_targets=("targets" in pin and key==TRAIN))
    return fingerprint(d.info),summary


def admission(data,sc,pp,qr,weights,archive,save):
    """No optimizer step here. Exit before #1 on the first unequal historical value."""
    must(not data["endpoints"],"pre-admission after training")
    proof=data["pre_admission"]=dict(passed=False,slices={},summaries={},historical_updates_before_admission=0,
            comparison="all available archived overlaps; new 92 and unarchived train labels are repeat checks only")
    for ep,keys in SPLITS.items():
        seen=set()
        for key in (TRAIN,*keys):
            name=ep+"/"+key
            save(dict(phase="PRE_ADMISSION",endpoint=ep,split=key,historical_fits=0))
            proof["slices"][name],proof["summaries"][name]=precheck_slice(pp.au,sc,ep,key,seen,qr,weights,archive["refs"][ep])
            gc.collect()
    must(len(proof["slices"])==13 and not data["endpoints"],"incomplete pre-admission")
    save(dict(phase="PRE_ADMISSION_PARITY",historical_fits=0))
    data["factored_parity"]=parity(sc,pp,qr,weights,archive)
    proof["passed"]=True
    return proof


def prepare(data,verify,archive,save):
    import torch
    check_torch(torch)
    from research.stage14_open_signal import phase2_v2i_probe_protocol as pp
    sc,au = verify.sc,pp.au
    must(torch.__version__==TORCH and torch.version.cuda is None and torch.version.hip is None
         and torch.get_num_threads()==4 and pp.V2I_ABSORB_CFG==CFG and pp.COMPACT_BYTES==BITS[FULL],
         "worker runtime mismatch")
    src,qr,hashes,orthogonality = au.sources()
    must(hashes==WEIGHTS and all(v["passed"] and max(v["max_cross_u_error"],v["max_isometry_error"])<1e-4
         for v in orthogonality.values()), "checkpoint or basis failure")
    weights = au.bases(qr,src)
    exact("U_sha256",U,au.tensor_hash(weights[1][au.RECON]))
    exact("beta_r",BETA,weights[0][1][1])
    exact("qr.spec_proj.beta",BETA,float(qr.spec_proj.beta))
    del src
    data.update(orthogonality=orthogonality,checkpoint_sha256=hashes,U_sha256=U,beta_r=BETA)
    admitted=admission(data,sc,pp,qr,weights,archive,save)
    check_torch(torch)
    save(None)
    return sc,pp,qr,weights,admitted


def admit_only(data,verify,archive,save):
    """Never call a historical fit or instantiate an optimizer in this mode."""
    import torch
    from research.stage14_open_signal import phase2_v2i_probe_protocol as pp
    def forbidden(*args,**kwargs):
        raise RuntimeError("optimizer or fit forbidden in admission")
    with patch.object(torch.optim.Optimizer,"__init__",forbidden), \
         patch.object(torch.optim.AdamW,"step",forbidden), \
         patch.object(pp,"fit_full_v2i",forbidden),patch.object(pp,"fit_a_v2i",forbidden):
        prepare(data,verify,archive,save)
    must(not data["endpoints"] and data["pre_admission"]["passed"] is True,"unexpected fits")
    data.update(historical_fits=0,historical_updates=0,optimizer_forbidden=True)


def compute(data,verify,archive,save):
    sc,pp,qr,weights,admitted=prepare(data,verify,archive,save)
    exact("admission_proof_sha256",data["input_manifest"]["admission_proof_sha256"],fingerprint(admitted))
    for ep in SPLITS:
        row = data["endpoints"][ep] = dict(slices={},direct={},full116={},first92={})
        ref = archive["refs"][ep]
        models,seen = train(ep,sc,pp,qr,weights,ref,row,save,admitted)
        gc.collect()
        for key in SPLITS[ep]:
            evaluate(ep,key,sc,pp,qr,weights,ref,row,models,seen,save,admitted)
            gc.collect()
        if ep in (A,P):
            # Do not attach archived fits until all generated C25 fingerprints match.
            row[FULL] = archive["role"][ep]
            row["reused_confirm5"] = list(row[FULL])
        models.clear()
        save(None)
        gc.collect()
