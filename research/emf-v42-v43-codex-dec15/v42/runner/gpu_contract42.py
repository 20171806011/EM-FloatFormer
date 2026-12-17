"""Cold seq43 CUDA contract. No tokenizer, torch, model, data, Colab or browser access on import."""
from __future__ import annotations
from dataclasses import dataclass
import hashlib
import json
import math
import os
from pathlib import Path
import re
import time

BASE_REV='060db6499f32faf8b98477b0a26969ef7d8b9987'
BASE_N=494032768
CONNECTOR_N=75264
FULL_N=BASE_N+CONNECTOR_N
VOCAB=151936
HIDDEN=896
MAIN_BYTES=14024
TRAIN_STEPS=345
MICRO_BATCH=1
ACCUM=16
WARM=16
HOST_LR=1e-5
CONNECTOR_LR=1e-4
CU_CAP=25.0
MAX_SEQ=512
FULL_STORAGE=16*FULL_N
CU_KEY=object()

@dataclass(frozen=True)
class Authority:
    token:object
    sha:str
    deadline:float

def digest_file(path):
    with Path(path).open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def verify_private_root_ticket(path,wanted):
    if not isinstance(wanted,str) or len(wanted)!=64 or digest_file(path)!=wanted:
        raise PermissionError('missing verified root ticket')
    r=json.loads(Path(path).read_text())
    exact={'kind','root_release','single_colab_session','owner_scope_seq43','cu_cap','deadline_monotonic',
           'pinned_base_revision','cu_meter_verified','release_path_verified'}
    if set(r)!=exact or r['kind']!='V42_NATIVE_BF16_GPU_PREFLIGHT' or r['cu_cap']!=CU_CAP or r['pinned_base_revision']!=BASE_REV:
        raise PermissionError('wrong method, base or resource envelope')
    if not all(r[k] is True for k in ('root_release','single_colab_session','owner_scope_seq43','cu_meter_verified','release_path_verified')):
        raise PermissionError('cannot start until root verified scope, remaining CU rate/meter and runtime termination path')
    d=float(r['deadline_monotonic'])
    if not math.isfinite(d) or time.monotonic()>=d:
        raise PermissionError('missing absolute startup/stop allocation')
    return Authority(CU_KEY,wanted,d)

def guard(ticket):
    if not isinstance(ticket,Authority) or ticket.token is not CU_KEY:
        raise PermissionError('cold contract; no accelerator access')
    if time.monotonic()>=ticket.deadline:
        raise TimeoutError('approved compute budget ended')

def lr_for(step):
    """Nonzero actual warmup step 1; endpoint never silently skips the 256th update."""
    if type(step) is not int or not 1<=step<=TRAIN_STEPS:raise ValueError('prelocked step index')
    fac=step/WARM if step<=WARM else (1+math.cos(math.pi*(step-WARM-1)/(TRAIN_STEPS-WARM)))/2
    assert fac>0
    return HOST_LR*fac,CONNECTOR_LR*fac

def check_cuda_hardware(t,ticket):
    guard(ticket)
    if t.version.cuda is None or not t.cuda.is_available() or t.cuda.device_count()!=1:
        raise ValueError('one real CUDA GPU in the exclusive Colab runtime is required')
    prop=t.cuda.get_device_properties(0)
    if prop.major<8 or not t.cuda.is_bf16_supported(including_emulation=False):
        raise ValueError('no native CUDA BF16; do not use emulation, T4, CPU fallback or FP16 retry')
    return dict(model=prop.name,compute_capability=[prop.major,prop.minor],cuda=str(t.version.cuda),
                torch=str(t.__version__),total_vram_bytes=int(prop.total_memory),
                device_count=1,precision='native CUDA BF16 autocast + FP32 master/grad/moment tensors')

def memory_report(t):
    f,n=t.cuda.mem_get_info(0)
    return dict(peak_allocated_B=int(t.cuda.max_memory_allocated(0)),peak_reserved_B=int(t.cuda.max_memory_reserved(0)),
                vm_available_B=int(f),device_total_B=int(n))

def pgroup(t,host,connector):
    hp=[('qwen.'+n,v) for n,v in host.named_parameters(remove_duplicate=True)]
    cp=[('connector.'+n,v) for n,v in connector.named_parameters(remove_duplicate=True)]
    if not (sum(p.numel() for _,p in hp)==BASE_N and sum(p.numel() for _,p in cp)==CONNECTOR_N):
        raise ValueError('Qwen and connector unique parameter mismatch')
    combined=hp+cp
    if len({id(p) for _,p in combined})!=len(combined) or len({p.data_ptr() for _,p in combined})!=len(combined):
        raise ValueError('duplicated Parameter or storage')
    if host.get_input_embeddings().weight is not host.get_output_embeddings().weight:
        raise ValueError('actual bound embedding/output must be one leaf')
    if not all(p.is_leaf and p.requires_grad and p.device.type=='cuda' and p.dtype==t.float32 and p.is_contiguous() for _,p in combined):
        raise ValueError('one CUDA FP32 master tensor per genuinely trainable coefficient')
    return hp,cp

def label_logits_loss(t,host,x,at,targets):
    # Actual selected answer-position logits project to all 151,936 words.
    # Prompt positions still participate through the whole transformer; only
    # unused numerical output rows are not constructed. No restricted options.
    if x.ndim!=3 or x.shape[0]!=1 or not 1<=x.shape[1]<=MAX_SEQ or x.shape[2]!=HIDDEN or x.device.type!='cuda':
        raise ValueError('one contiguous pretokenized training sequence under fixed cap')
    if at.ndim!=1 or at.shape!=targets.shape or not len(at) or at.max().item()>=x.shape[1] or at.min().item()<0:
        raise ValueError('teacher label/previous-token-position indexing')
    if targets.min().item()<0 or targets.max().item()>=VOCAB:
        raise ValueError('teacher target must be genuine native token')
    with t.autocast(device_type='cuda',dtype=t.bfloat16,cache_enabled=False):
        h=host.model(inputs_embeds=x,use_cache=False,return_dict=True).last_hidden_state[0]
        logits=host.get_output_embeddings()(h.index_select(0,at))
        if logits.dtype!=t.bfloat16 or logits.shape!=(len(at),VOCAB):
            raise ValueError('live native BF16 full-vocab head did not execute')
    return t.nn.functional.cross_entropy(logits.float(),targets,reduction='mean')

def digest_cuda_tensor(t,p,chunk_elements=1<<20):
    h=hashlib.sha256()
    h.update(str(tuple(p.shape)).encode());h.update(str(p.dtype).encode())
    a=p.detach().view(-1)
    for i in range(0,len(a),chunk_elements):
        cpu=a[i:i+chunk_elements].cpu().contiguous().numpy()
        h.update(memoryview(cpu).cast('B'))
    return h.hexdigest()

def block_name(n):
    if n.startswith('connector.'):return 'connector'
    a=re.fullmatch(r'qwen\.model\.layers\.(\d+)\..+',n)
    if a:return 'decoder'+a[1]
    if n=='qwen.model.embed_tokens.weight':return 'tied_input_output'
    if n=='qwen.model.norm.weight':return 'final_norm'
    raise ValueError('unexpected pinned Qwen parameter '+n)

def audit_gradients(t,named):
    d={}
    for n,p in named:
        g=p.grad
        if g is None or g.dtype!=t.float32 or g.shape!=p.shape or g.device.type!='cuda':
            raise ValueError('missing genuine FP32 grad on '+n)
        q=g.detach().reshape(-1);used=0
        for i in range(0,len(q),1<<20):
            z=q[i:i+(1<<20)]
            if not bool(t.isfinite(z).all()):raise ArithmeticError('nonfinite gradient')
            used+=int(t.count_nonzero(z))
        box=d.setdefault(block_name(n),dict(leaves=0,nonzero_leaves=0,nonzero_scalars=0,total_scalars=0))
        box['leaves']+=1;box['nonzero_leaves']+=int(bool(used));box['nonzero_scalars']+=used;box['total_scalars']+=p.numel()
    return d

def preflight_once(t,ticket,host,connector,locked_train_rows,emit):
    """One real 16-example effective batch. Caller supplies already-private frozen rows.

    locked_train_rows yields (descriptor_sha, builder); each builder creates actual
    differentiable embeddings from the sealed V39 waveform store and current host
    and connector plus teacher-forced answer targets. No browser or world access here.
    Does not run automatically. Never invoke on CPU, synthetic stub/held data.
    Failure leaves an uncommitted private state and not an eligible checkpoint.
    """
    hardware=check_cuda_hardware(t,ticket)
    started=time.monotonic()
    t.cuda.reset_peak_memory_stats(0)
    emit('hardware',dict(hardware=hardware,expected_parameters=FULL_N,fixed_FP32_param_grad_moment_bytes=FULL_STORAGE))
    hp,cp=pgroup(t,host,connector)
    names=hp+cp
    # Start under the exact declared gradient-checkpointing policy.
    host.train();connector.train()
    host.config.use_cache=False
    host.gradient_checkpointing_enable(gradient_checkpointing_kwargs={'use_reentrant':False})
    w0,w1=lr_for(1)
    opt=t.optim.AdamW([dict(params=[p for _,p in hp],lr=w0),dict(params=[p for _,p in cp],lr=w1)],
                      betas=(.9,.999),eps=1e-8,weight_decay=.01,amsgrad=False,foreach=False, fused=True)
    start={n:digest_cuda_tensor(t,p) for n,p in names}
    emit('initial_weights_hashed',memory_report(t))
    marks=[]
    qproj=host.model.layers[-1].self_attn.q_proj
    probe=qproj.register_forward_hook(lambda module, inp, out:marks.append((str(out.dtype),bool(out.is_cuda))))
    try:
        desc=[];losses=[]
        opt.zero_grad(set_to_none=True)
        measured_update_start=time.monotonic()
        for j,(fp,build) in enumerate(locked_train_rows,1):
            if j>ACCUM or not re.fullmatch(r'[0-9a-f]{64}',fp) or fp in desc:
                raise ValueError('each preflight microbatch must be one distinct locked training root')
            guard(ticket)
            desc.append(fp)
            emit('micro_start',dict(microbatch=j,memory=memory_report(t)))
            x,p,y=build(host,connector)
            loss=label_logits_loss(t,host,x,p,y)
            if not bool(t.isfinite(loss)):raise ArithmeticError('nonfinite before accumulation')
            (loss/ACCUM).backward()
            losses.append(float(loss.detach()))
            del x,p,y,loss
            t.cuda.synchronize(0)
            emit('micro_backward_complete',dict(microbatch=j,memory=memory_report(t)))
        if len(desc)!=ACCUM or not marks or any(d!='torch.bfloat16' or not gpu for d,gpu in marks):
            raise ValueError('full effective batch or proven live BF16 projection missing')
        grad=audit_gradients(t,names)
        guard(ticket)
        emit('before_valid_optimizer_update',dict(loss=sum(losses)/len(losses),memory=memory_report(t)))
        opt.step()
        t.cuda.synchronize(0)
        measured_update_s=time.monotonic()-measured_update_start
        emit('actual_adamw_update_applied_private',dict(microbatches=len(desc),training_update_wall_s=measured_update_s,memory=memory_report(t)))
        changed={}
        for n,p in names:
            guard(ticket)
            z=opt.state.get(p)
            if z is None or int(z['step'].item())!=1 or any(z[k].dtype!=t.float32 or z[k].shape!=p.shape
                   for k in ('exp_avg','exp_avg_sq')):
                raise ValueError('AdamW omitted parameter/FP32 state or skipped its step')
            h=block_name(n)
            changed[h]=changed.get(h,0)+int(digest_cuda_tensor(t,p)!=start[n])
        if set(changed)!={f'decoder{k}' for k in range(24)}|{'tied_input_output','final_norm','connector'} or any(x<=0 for x in changed.values()) or any(v['nonzero_leaves']<=0 for v in grad.values()):
            raise ValueError('at least one required block/connector did not actually change')
        opt.zero_grad(set_to_none=True)
        guard(ticket)
        r=dict(status='ACTUAL_COMPLETED_GPU_BF16_FULL_ADAMW_STEP',optimizer_steps=1,accumulation=ACCUM,microbatch=MICRO_BATCH,
               true_train_roots=len(desc),grad_leaves=len(names),Qwen_parameters=BASE_N,connector_parameters=CONNECTOR_N,
               moments_dtype='float32',host_dtype='float32',live_q_proj_output='bfloat16',host_lr=w0,connector_lr=w1,
               loss=sum(losses)/ACCUM,wall_s=time.monotonic()-started,training_update_wall_s=measured_update_s,memory=memory_report(t),hardware=hardware,
               changed_leaves_by_block=changed,finite_grad_by_block=grad,batch_content_hashes=desc,
               initial_param_hashes=start)
        emit('committed_numeric_preflight_receipt',r)
        return opt,r
    finally:
        probe.remove()
