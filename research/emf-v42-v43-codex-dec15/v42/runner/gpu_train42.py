"""Standalone Work seq43 guarded Colab producer. Import is CPU-cold.
Explicit root notebook supplies authority and existing exclusive session, frozen
dataset/evaluator modules, resource watcher and actual shutdown. No implicit GPU.
"""
from __future__ import annotations
from dataclasses import dataclass
import argparse
import gc
import importlib.util
import hashlib
import json
import math
import os
from pathlib import Path
import re
import time
from collections import Counter
import gpu_contract42 as G

REPO='Qwen/Qwen2.5-0.5B'
BASE_REV=G.BASE_REV
MODEL_FILES={'config.json':'479dcf0c5286339e41ad3992cd08ae88a467c4187587936248e2b7c96283484b',
 'model.safetensors':'88c142557820ccad55bb59756bfcfcf891de9cc6202816bd346445188a0ed342',
 'tokenizer.json':'c0382117ea329cdf097041132f6d735924b697924d6f6fc3945713e96ce87539',
 'tokenizer_config.json':'c91efca15ceff6e9ee9424db58a6f59cd41294e550a86cbd07e3c1fb500b34f9'}
CONDITIONS=('flat20','flat8','clock8','clock12','clock6','clock10','offgrid8','sweep8','pulse8')
IQ_PER_STEP=12
TEXT_PER_STEP=4
IQ_TOTAL=G.TRAIN_STEPS*IQ_PER_STEP
TEXT_TOTAL=G.TRAIN_STEPS*TEXT_PER_STEP
assert (G.TRAIN_STEPS,IQ_TOTAL,TEXT_TOTAL,IQ_TOTAL//9)==(345,4140,1380,460)
HOLD_IQ=288
HOLD_TEXT=64
HOLD_RETENTION=64
PLAN_ID='emf-v42-adamw-native-bf16-345x16-4140iq1380text'
WORLD_SHA='06be6178504c352b6d85d63031f4c687ec468a6c'
V41_SHA='00c7d0cefd079d0273605ebf3b72db4c67e6a3d8'
AUDIT_41='9c21ec61a9507ea7ffb1f32e0c3520281153501536e1af7676ae96555fa70f5e'
HASH=re.compile(r'[0-9a-f]{64}\Z')

def checked(ok,msg):
    if not ok:raise ValueError(msg)
def h(path):
    with Path(path).open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def z(obj):
    return hashlib.sha256(json.dumps(obj,sort_keys=True,allow_nan=False,separators=(',',':')).encode()).hexdigest()
def digest_rows(rows):
    return z([dict(root_sha=r['root_sha'],family=r['family'],
                   condition=r.get('condition'),bucket=r.get('bucket'),teacher_mode=r.get('teacher_mode'))
              for r in rows])

def check_science_lock(path,wanted,base):
    checked(HASH.fullmatch(wanted) and h(path)==wanted,'frozen science lock mismatch')
    r=json.loads(Path(path).read_text())
    required={'plan_id','V39','V41','V41_independent_audit','model_rev','train_steps','microbatch','accum','roots',
              'train_row_plan_sha','blind_seal_sha','split_commitments','sources','template_sha','optimizer','preapproved_stop'}
    checked(set(r)==required and r['plan_id']==PLAN_ID and r['V39']==WORLD_SHA and r['V41']==V41_SHA and r['V41_independent_audit']==AUDIT_41 and r['model_rev']==BASE_REV,
            'wrong scientific scope or pinned evidence')
    checked((r['train_steps'],r['microbatch'],r['accum'])==(G.TRAIN_STEPS,G.MICRO_BATCH,G.ACCUM)
            and r['roots']==dict(iq_train=IQ_TOTAL,text_train=TEXT_TOTAL,iq_hold=HOLD_IQ,text_hold=HOLD_TEXT,retention_hold=HOLD_RETENTION),
            'not the fixed 75:25 full root matrix')
    checked(r['optimizer']==dict(name='AdamW',base_lr=G.HOST_LR,connector_lr=G.CONNECTOR_LR,
            betas=[.9,.999],eps=1e-8,weight_decay=.01,foreach=False,fused=True,warmup=G.WARM,
            param_dtype='fp32',arithmetic='native_cuda_bf16_amp',checkpointing='nonreentrant'),
            'different training configuration')
    checked(r['preapproved_stop'] is True and all(HASH.fullmatch(r[k]) for k in ('train_row_plan_sha','blind_seal_sha','template_sha'))
            and len(set(r['split_commitments'].values()))==len(r['split_commitments']) and len(r['split_commitments'])>=4,
            'sealed distinct partitions and verified stop needed')
    b=Path(base).resolve()
    for name,sha in r['sources'].items():
        p=(b/name).resolve()
        checked(p.is_relative_to(b) and h(p)==sha,'immutable source mismatch '+name)
    checked(set(r['sources'])>={'gpu_train42.py','gpu_contract42.py','dataset42.py','eval42_gpu.py',
                                'private_drive42.py','train-bank/bank.json','held-bank/bank.json'},'incomplete producer/input lock')
    checked(r['sources']['held-bank/bank.json']==r['blind_seal_sha'],'blind preseal is not the exact locked custodian bank')
    return r

@dataclass(frozen=True)
class ForecastBound:
    """Root's live current-account conditional upper bounds, not measurements from Torch."""
    rate_upper_cuph:float
    charged_before_cu_upper:float
    server_seconds_at_pilot_start:float
    blind_two_checkpoints_s_upper:float
    saving_replay_endstop_s_upper:float
    cu_margin:float=3.0
    time_reserve_factor:float=1.30
    def after_pilot(self,measured_step_total_s,server_elapsed_s):
        a=(self.rate_upper_cuph,self.charged_before_cu_upper,self.server_seconds_at_pilot_start,
           self.blind_two_checkpoints_s_upper,self.saving_replay_endstop_s_upper,self.cu_margin,self.time_reserve_factor,
           measured_step_total_s,server_elapsed_s)
        checked(all(math.isfinite(x) and x>=0 for x in a) and self.rate_upper_cuph>0
                and self.time_reserve_factor>=1.25 and measured_step_total_s>0 and self.blind_two_checkpoints_s_upper>0
                and self.saving_replay_endstop_s_upper>0 and self.cu_margin>=3.0,'missing verified current CU upper envelope')
        sofar=max(self.server_seconds_at_pilot_start,server_elapsed_s)
        train=(G.TRAIN_STEPS-1)*measured_step_total_s*self.time_reserve_factor
        future=train+self.blind_two_checkpoints_s_upper+self.saving_replay_endstop_s_upper
        upper=self.charged_before_cu_upper+self.rate_upper_cuph*(sofar+future)/3600+self.cu_margin
        return dict(verified_rate_cuph_upper=self.rate_upper_cuph,CU_used_before_session_upper=self.charged_before_cu_upper,
                    elapsed_server_s_so_far=sofar,projected_remaining_training_s=train,reserved_blind_s=self.blind_two_checkpoints_s_upper,
                    reserved_close_s=self.saving_replay_endstop_s_upper,projected_total_CU_upper=upper,may_continue=upper<=G.CU_CAP)
    def hard_wall_deadline(self,server_elapsed_s):
        leftover=(G.CU_CAP-self.charged_before_cu_upper-self.cu_margin)*3600/self.rate_upper_cuph-server_elapsed_s
        checked(leftover>self.saving_replay_endstop_s_upper,'no safely verified remaining runtime budget')
        return time.monotonic()+leftover-self.saving_replay_endstop_s_upper

def ordinary_json_log(path):
    p=Path(path)
    f=p.open('x',encoding='utf-8')
    def emit(event,fields):
        # Provide only scalar/metadata receipts, no model, tensor, prompts,
        # target sequence, raw I/Q, seed, ephemeral account secrets or auth.
        f.write(json.dumps(dict(event=event,at_ns=time.time_ns(),**fields),sort_keys=True,allow_nan=False)+'\n')
        f.flush()
        os.fsync(f.fileno())
    return emit,f

def source_guard(ticket):
    G.guard(ticket)
    if not all(len(a)==64 for a in MODEL_FILES.values()):
        raise ValueError('missing exact public model file receipts')

def download_verified_public_base(ticket,folder,emit):
    """Network only to public Qwen repository after positive signed ticket and GPU gate."""
    source_guard(ticket)
    folder=Path(folder)
    from huggingface_hub import snapshot_download
    emit('public_exact_snapshot_start',dict(repo=REPO,revision=BASE_REV))
    snapshot_download(repo_id=REPO,revision=BASE_REV,local_dir=str(folder),token=False,
                      allow_patterns=sorted(MODEL_FILES),max_workers=2,etag_timeout=15)
    source_guard(ticket)
    for k,v in MODEL_FILES.items():
        emit('public_snapshot_file_hash_start',dict(filename=k))
        checked(h(folder/k)==v,'exact public checkpoint file SHA mismatch: '+k)
    emit('public_snapshot_verified',dict(model_files=MODEL_FILES,revision=BASE_REV))
    return folder

def load_one(ticket,folder,t,emit,trained_mode):
    source_guard(ticket)
    from transformers import AutoModelForCausalLM,AutoTokenizer
    emit('actual_CUDA_model_load_start',dict(mode=trained_mode,dtype='torch.float32'))
    host=AutoModelForCausalLM.from_pretrained(str(folder),local_files_only=True,trust_remote_code=False,
           use_safetensors=True,low_cpu_mem_usage=True,dtype=t.float32,device_map={'':'cuda:0'},attn_implementation='sdpa')
    tok=AutoTokenizer.from_pretrained(str(folder),local_files_only=True,trust_remote_code=False)
    if trained_mode=='full_joint':host.requires_grad_(True).train()
    elif trained_mode=='initial_evaluation':host.requires_grad_(False).eval()
    else:raise ValueError('unknown sole-start mode')
    host.config.use_cache=False
    conn=t.nn.Linear(83,896,device='cuda:0',dtype=t.float32)
    g=t.Generator(device='cpu').manual_seed(400127)
    x=t.empty((896,83),dtype=t.float32,device='cpu').normal_(0,.018,generator=g)
    with t.no_grad():
        conn.weight.copy_(x);conn.bias.zero_()
    conn.requires_grad_(trained_mode=='full_joint')
    checked(sum(p.numel() for p in host.parameters())==G.BASE_N and sum(p.numel() for p in conn.parameters())==G.CONNECTOR_N
            and host.get_input_embeddings().weight is host.get_output_embeddings().weight,'actual model mismatch')
    del x
    emit('actual_CUDA_model_loaded',dict(mode=trained_mode,memory=G.memory_report(t),parameters=G.FULL_N))
    return host,conn,tok

def verify_train_table(rows,manifest):
    checked(len(rows)==G.TRAIN_STEPS*G.ACCUM and all(isinstance(x,dict) and HASH.fullmatch(x.get('root_sha','')) for x in rows),
            'expected one hashed independent source root per actual update item')
    keys=[r['root_sha'] for r in rows]
    checked(len(set(keys))==len(rows),'split does not contain independent roots')
    c=Counter(r.get('condition') for r in rows if r['family']=='iq')
    checked(c=={k:460 for k in CONDITIONS},'unequal prelocked IQ condition denominators')
    for i in range(0,len(rows),G.ACCUM):
        cc=Counter(r['family'] for r in rows[i:i+G.ACCUM])
        checked(cc=={'iq':IQ_PER_STEP,'text':TEXT_PER_STEP},'not exactly 12 physical / 4 text per update')
    checked(digest_rows(rows)==manifest['train_row_plan_sha'],'different fixed train role roster')
    return rows

def receipt_checkpoint(t,host,conn,mode):
    # Stream meaningfully actual weights one bounded copy at a time; no CPU
    # full model, state_dict copy, GPU fork, or weight artifact.
    def root(model):
        d={}
        for n,p in model.named_parameters(remove_duplicate=True):
            d[n]=G.digest_cuda_tensor(t,p)
        return z(d)
    checked(mode=='initial_untrained','initial checkpoint envelope only')
    return dict(base_revision=BASE_REV,qwen_sha=root(host),connector_sha=root(conn),optimizer_steps=0,
                host_parameters=G.BASE_N,connector_parameters=G.CONNECTOR_N)

def train_remaining(t,ticket,host,conn,opt,rows,build,emit,forecast_gate,measure_stride=8):
    hp,cp=G.pgroup(t,host,conn)
    alln=hp+cp
    final_grad_summary=None
    for step in range(2,G.TRAIN_STEPS+1):
        G.guard(ticket)
        forecast_gate(stage='train',completed=step-1)
        since=time.monotonic()
        opt.zero_grad(set_to_none=True)
        g0,g1=G.lr_for(step)
        opt.param_groups[0]['lr']=g0;opt.param_groups[1]['lr']=g1
        emit('locked_update_start',dict(step=step))
        parts=[]
        for idx,r in enumerate(rows[(step-1)*G.ACCUM:step*G.ACCUM],1):
            G.guard(ticket)
            x,p,y=build(r,host,conn,t)
            loss=G.label_logits_loss(t,host,x,p,y)
            if not bool(t.isfinite(loss)):raise ArithmeticError('nonfinite; never choose earlier checkpoint')
            (loss/G.ACCUM).backward()
            parts.append(float(loss.detach()))
            del x,p,y,loss
        checked(len(parts)==G.ACCUM and all(p.grad is not None for _,p in alln),'missing actual full parameter gradients')
        # Clipping not fitted. Avoid full CUDAGrad finite masks/foreach clones.
        # Adam finite operating state is separately observed after valid final step;
        # do not mark intermediate loss-only entries as complete train results.
        for _,p in alln:
            a=p.grad.detach().view(-1)
            for j in range(0,a.numel(),1<<20):
                if not bool(t.isfinite(a[j:j+(1<<20)]).all()):raise ArithmeticError('nonfinite full gradient, do not salvage')
        if step==G.TRAIN_STEPS:final_grad_summary=G.audit_gradients(t,alln)
        opt.step()
        opt.zero_grad(set_to_none=True)
        t.cuda.synchronize(0)
        G.guard(ticket)
        if step%measure_stride==0 or step==G.TRAIN_STEPS:
            emit('completed_fixed_update',dict(step=step,mean_native_ce=sum(parts)/len(parts),
                     elapsed_s=time.monotonic()-since,memory=G.memory_report(t),base_lr=g0,connector_lr=g1))
        else:
            emit('completed_fixed_update',dict(step=step,mean_native_ce=sum(parts)/len(parts)))
    for _,p in alln:
        est=opt.state[p]
        checked(int(est['step'].item())==G.TRAIN_STEPS and est['exp_avg'].dtype==t.float32 and est['exp_avg_sq'].dtype==t.float32,
                'optimizer missed a full trainable leaf')
    return dict(optimizer_steps=G.TRAIN_STEPS,optimizer_state_leaves=len(alln),final_finite_gradient_summary=final_grad_summary)

def run(ticket_path,ticket_sha,science_path,science_sha,bundle_root,private_local_model_dir,run_jsonl,
        dataset,blind_eval,forecast,provider_guard,server_elapsed_s,shutdown,
        *,drive_private_folder,drive_owner_only_verified):
    """Called by root ONLY inside its exclusive authorized Colab GPU notebook.

    dataset.prepare_train(manifest, tokenizer) -> frozen ordered row descriptors
    dataset.build_train_row(row, host, connector, tokenizer, torch) -> (inputs_embeds, answer_positions, labels)
    blind_eval receives final or starter frozen object, checkpoint digest, and only
    the sealed independent protocol; returns scalar metadata, never tensors.
    provider_guard checks the actively verified CU resource budget; shutdown
    must request backend termination in addition to independent external waiter.
    """
    checked(callable(provider_guard) and callable(server_elapsed_s) and callable(shutdown),'verified provider hooks required')
    ticket=G.verify_private_root_ticket(ticket_path,ticket_sha)
    manifest=check_science_lock(science_path,science_sha,bundle_root)
    emit,f=ordinary_json_log(run_jsonl)
    started=time.monotonic()
    try:
        provider_guard(stage='before_import',completed=0)
        emit('root_released_and_science_manifest_verified',dict(plan=PLAN_ID,science_sha=science_sha))
        # First GPU import in whole producer, after root's active notebook launch.
        import torch as t
        emit('runtime_hardware_verified',dict(runtime=G.check_cuda_hardware(t,ticket)))
        checked(int(t.cuda.mem_get_info(0)[0])>G.FULL_STORAGE+256*2**20,
                'certified free GPU memory below even FP32 weights+grads+Adam and safety headroom')
        from private_drive42 import bound_path,final_snapshot
        checked(drive_owner_only_verified is True,'root has not verified Drive recipient audience')
        bound_path(drive_private_folder)
        t.manual_seed(420043);t.cuda.manual_seed_all(420043)
        t.backends.cuda.matmul.allow_tf32=False
        t.backends.cudnn.benchmark=False
        model_dir=download_verified_public_base(ticket,private_local_model_dir,emit)
        host,conn,tok=load_one(ticket,model_dir,t,emit,'full_joint')
        rows=verify_train_table(dataset.prepare_train(manifest,tok),manifest)
        emit('train_roles_frozen',dict(train_descriptor_sha=digest_rows(rows),roots_iq=IQ_TOTAL,roots_text=TEXT_TOTAL))
        builder=lambda r,a,b,c:dataset.build_train_row(r,a,b,tok,c)
        cursor=((r['root_sha'],lambda a,b,r=r:builder(r,a,b,t)) for r in rows[:G.ACCUM])
        pre0=time.monotonic()
        opt,receipt=G.preflight_once(t,ticket,host,conn,cursor,emit)
        elapsed=time.monotonic()-pre0
        initial_named=receipt['initial_param_hashes']
        estimate=forecast.after_pilot(receipt['training_update_wall_s'],server_elapsed_s())
        emit('stage0_cu_forecast',dict(forecast=estimate))
        if not estimate['may_continue']:
            return dict(status='RESOURCE_BLOCKED_AFTER_REAL_STAGE0',no_held=True,steps=1)
        provider_guard(stage='same_live_fit_continue',completed=1)
        checked(time.monotonic()<forecast.hard_wall_deadline(server_elapsed_s()),'clock bounds')
        final_update=train_remaining(t,ticket,host,conn,opt,rows,builder,emit,provider_guard)
        host.eval().requires_grad_(False);conn.eval().requires_grad_(False)
        del opt
        gc.collect()
        t.cuda.empty_cache()
        receipt=final_snapshot(ticket,drive_private_folder,drive_owner_only_verified,science_sha,host,conn,emit,provider_guard,
                    dict(model_rev=BASE_REV,steps=G.TRAIN_STEPS,science_sha=science_sha,plan=PLAN_ID))
        net=receipt.pop('named_final_hashes');start=initial_named
        checked(set(net)==set(start),'exact before/after Parameter roster differs')
        changed=Counter(G.block_name(n) for n in net if net[n]!=start[n])
        checked(len(changed)==27 and all(x>0 for x in changed.values()),'one required module had no net actual change')
        verification=dict(final_update,net_changed_leaves_by_block=dict(changed),
                     initial_parameter_hash_root=z(start),final_parameter_hash_root=z(net),
                     private_drive_commit_sha=receipt['private_commit_sha'],science_sha=science_sha,
                     independent_iq_train_roots=IQ_TOTAL,independent_text_train_roots=TEXT_TOTAL)
        led=Path(run_jsonl).parent/'parameter_audit.json'
        with led.open('x',encoding='utf-8') as q:
            json.dump(verification,q,sort_keys=True,allow_nan=False);q.flush();os.fsync(q.fileno())
        final=dict(base_revision=BASE_REV,qwen_sha=receipt['host_sha'],connector_sha=receipt['connector_sha'],
                   optimizer_steps=G.TRAIN_STEPS,host_parameters=G.BASE_N,connector_parameters=G.CONNECTOR_N,
                   independent_train_roots=len(rows),parameter_audit_sha=h(led))
        emit('prelocked_final_checkpoint_frozen',dict(checkpoint=final,private_checkpoint_scalar_receipt=receipt,steps=G.TRAIN_STEPS))
        provider_guard(stage='independent_blind_final',completed=G.TRAIN_STEPS)
        a=blind_eval(host,conn,tok,final,manifest,'final_locked')
        emit('independent_final_predictions_sealed',dict(blind_receipt=a))
        del host,conn,tok
        gc.collect()
        t.cuda.empty_cache()
        # Reload the public starting point only as an independent evaluation
        # baseline. It is not another fit and its scores cannot change training.
        provider_guard(stage='independent_blind_initial',completed=G.TRAIN_STEPS)
        base,cb,tok0=load_one(ticket,model_dir,t,emit,'initial_evaluation')
        initial=receipt_checkpoint(t,base,cb,'initial_untrained')
        checked(initial['qwen_sha']==z({n.removeprefix('qwen.'):v for n,v in initial_named.items() if n.startswith('qwen.')})
                and initial['connector_sha']==z({n.removeprefix('connector.'):v for n,v in initial_named.items() if n.startswith('connector.')}),
                'initial comparison reload does not equal the exact pre-optimizer checkpoint')
        b=blind_eval(base,cb,tok0,initial,manifest,'initial_untrained')
        emit('independent_initial_predictions_sealed',dict(blind_receipt=b))
        return dict(status='FROZEN_INITIAL_AND_FINAL_PREDICTIONS_SEALED',steps=G.TRAIN_STEPS,
                    initial=initial,final=final,initial_blind=b,final_blind=a,wall_s=time.monotonic()-started,
                    public_weights_exported=False,private_owner_only_checkpoint_committed=True)
    except BaseException as err:
        # Persist exceptions from inside run before the GPU can be unassigned.
        # Do not copy remote URLs, resource paths or authentication text.
        import traceback
        frames=traceback.extract_tb(err.__traceback__)
        info=[dict(file=Path(q.filename).name,line=q.lineno,fn=q.name) for q in frames[-10:]]
        msg=str(err).splitlines()[0][:220] if str(err) else ''
        if any(a in msg.lower() for a in ('http','token','authorization','password','cookie','/content')):
            msg='redacted provider/path detail; see error class and stack'
        emit('terminal_exception_before_provider_release',dict(kind=type(err).__name__,detail=msg,frames=info))
        raise
    finally:
        f.flush();os.fsync(f.fileno());f.close()
        shutdown()


def trusted_root_launch(config_file,wanted):
    """One subprocess entry; only root-signed local provider/source may execute."""
    checked(isinstance(wanted,str) and HASH.fullmatch(wanted) and h(config_file)==wanted,'root launch receipt required')
    q=json.loads(Path(config_file).read_text())
    required={'kind','bundle_root','ticket_path','ticket_sha','science_path','science_sha','local_model_dir','log_path',
              'provider_path','provider_sha','private_drive_folder','drive_owner_only_verified'}
    checked(set(q)==required and q['kind']=='V42-SINGLE-COLAB-RUN' and q['drive_owner_only_verified'] is True,
            'wrong single-runtime/private destination root scope')
    root=Path(q['bundle_root']).resolve()
    p=(root/q['provider_path']).resolve()
    checked(p.is_relative_to(root) and HASH.fullmatch(q['provider_sha']) and h(p)==q['provider_sha'],
            'trusted local notebook provider source required')
    m=check_science_lock(q['science_path'],q['science_sha'],root)
    checked(m['sources'].get(q['provider_path'])==q['provider_sha'],
            'provider must be in the same pre-data science lock')
    G.verify_private_root_ticket(q['ticket_path'],q['ticket_sha'])
    spec=importlib.util.spec_from_file_location('verified_v42_notebook_provider',p)
    checked(spec is not None and spec.loader is not None,'local provider could not load')
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
    # The verified provider module owns current account meter, dataset salt,
    # independent blind callable and real Google runtime unassign fallback.
    # It has no reason to expose those to any user-visible stdout.
    return run(q['ticket_path'],q['ticket_sha'],q['science_path'],q['science_sha'],str(root),q['local_model_dir'],
               q['log_path'],module.dataset,module.blind_eval,module.forecast,module.provider_guard,
               module.server_elapsed_s,module.shutdown,drive_private_folder=q['private_drive_folder'],
               drive_owner_only_verified=q['drive_owner_only_verified'])

if __name__=='__main__':
    a=argparse.ArgumentParser(description='Explicit Seq43 exclusive Colab GPU runner; no default action')
    a.add_argument('--launch',required=True);a.add_argument('--sha',required=True)
    v=a.parse_args()
    # stdout remains sanitized, durable JSONL is emitted by run.
    outcome=trusted_root_launch(v.launch,v.sha)
    print(json.dumps(dict(status=outcome['status'],steps=outcome['steps'])))
