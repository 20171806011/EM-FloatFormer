"""Synthetic, disposable resource test. No checkpoints, waveforms, archives or datasets."""
from __future__ import annotations
from contextlib import ExitStack
import gc
import math
import os
from linux_guard import need, current_guards, demonstrates_denials, LIMIT
from v2j_contract import TORCH,ENV,CFG,BITS,FULL,FIRST,T,MAPPING


def check_torch(torch):
    current_guards()
    need(torch.__version__==TORCH and torch.version.cuda is None and torch.version.hip is None
         and not torch.cuda.is_available() and torch.get_num_threads()==4
         and torch.get_num_interop_threads()==1 and torch.get_default_dtype()==torch.float32
         and torch.get_default_device().type=="cpu","torch CPU build or thread mismatch")


def load_torch():
    current_guards()
    import torch
    need(torch.__version__==TORCH and torch.version.cuda is None and torch.version.hip is None,
         "expected exact CPU torch")
    torch.set_num_threads(4)
    torch.set_num_interop_threads(1)
    check_torch(torch)
    return torch


def synthetic():
    need("STAGE14_PUBLIC_CACHE_DIR" not in os.environ,"synthetic only: no checkpoint cache")
    checks=demonstrates_denials()
    torch=load_torch()
    from research.stage14_open_signal import phase2_v2i_probe_protocol as pp
    from v2j_compute import packet_hashes,prefix_protocol
    au=pp.au
    sample={}
    def mark(key):
        check_torch(torch)
        sample[key]=current_guards()
    mark("imports")
    torch.manual_seed(7845271)
    # Synthetic isometry and synthetic compact bank, never a historical sketch or target.
    ps=[(torch.randn(2560,w)/math.sqrt(w),0.7) for _,w in au.DIMS[:3]]
    u=torch.linalg.qr(torch.randn(2560,192)).Q.contiguous()
    weights=(ps,{au.RECON:u},None)
    bases=pp.factored_bases(weights)
    coords=torch.randn(4096,116,17)
    coords[...,10:14]=0
    coords[:,:92,16]=0
    mask=torch.ones(4096,116,dtype=torch.bool)
    with ExitStack() as stack:
        rows=[stack.enter_context(au.mapped((4096,*dim))) for dim in au.DIMS]
        for x in rows:
            x.normal_()
        compact=pp.clone_sources(rows[:3],rows[3],mask)
        need(sum(t.numel()*4 for t in compact)==BITS[FULL],"compact layout")
        mark("compact_4096_mapped_and_owned")
        del rows,x
    model=pp.new_probe(T)
    cal=pp.compute_train_only_coord_scale_factored(model,compact,bases,coords,mask)
    model.set_coord_scale(cal["alpha"])
    opt,_=pp.configure_v2i_probe(model,**CFG)
    target=torch.rand(128,2)
    sl=slice(0,128)
    z=pp.factored_forward(model,[x[sl] for x in compact],bases,coords[sl],mask[sl])
    loss=torch.nn.functional.mse_loss(z,target)
    loss.backward()
    norm=float(torch.nn.utils.clip_grad_norm_(model.parameters(),1.,error_if_nonfinite=True))
    before=au.tensor_hash(model.tok_proj.weight.detach())
    opt.step()
    model.eval().requires_grad_(False)
    need(before!=au.tensor_hash(model.tok_proj.weight.detach()) and 0<norm<math.inf,"synthetic optimizer")
    mark("single_adamw_step")
    with torch.no_grad(),prefix_protocol(pp):
        shorter=pp.factored_forward(model,[x[sl] for x in compact[:3]],bases[:3],
                                    coords[sl,:92],mask[sl,:92])
        need(shorter.shape==z.shape==(128,2) and torch.isfinite(shorter).all(),"prefix shape")
    scalar_loss=float(loss.detach())
    need(0<=scalar_loss<math.inf,"synthetic loss")
    del compact,loss,opt,z,shorter
    gc.collect()
    mark("pre_mapping")
    output={}
    with ExitStack() as stack:
        rows=[stack.enter_context(au.mapped((1024,*dim))) for dim in au.DIMS]
        for x in rows:
            x.normal_()
        with au.ambient_rows(au.PACKET,rows,weights,mask[:1024,92]) as buf:
            need(buf.shape==(1024,116,2560) and buf.numel()*4==MAPPING,"ambient mapping")
            mark("one_materialized_1024")
            inv=au.round_trip(buf[:,au.REL],rows[3],u,0.7)
            need(0<inv["relative_frobenius"]<.01,"synthetic BF16 inverse")
            packets=packet_hashes(buf.split(64))
            for view,w in ((FULL,116),(FIRST,92)):
                for q in ("fp32","bf16"):
                    pred=au.predict(model,buf[:,:w],coords[:1024,:w],mask[:1024,:w],q=="bf16")
                    need(pred.shape==(1024,2) and torch.isfinite(pred).all(),"synthetic reader")
                    output[view+"/"+q]=au.tensor_hash(pred)
                    del pred
            mark("paired_eval")
            del buf
        del x,rows
    need(len(set(output.values()))==4,"synthetic evaluation coverage")
    mark("cleanup")
    return dict(scope="SYNTHETIC_ONLY",historical_fits=0,historical_updates=0,checkpoint_reads=0,
                synthetic_updates=1,maximum_mapped_packet_bytes=MAPPING,compact_bytes=BITS[FULL],
                synthetic_loss=scalar_loss,grad_norm=norm,checks=checks,resources=sample,
                synthetic_packet_sha256=packets,outputs_sha256=output,
                torch_version=TORCH,torch_intra=4,torch_interop=1)
