"""Cold V42 CUDA native evaluator. No Torch/model/data import at module import.

The independent auditor is audit42_gpu.py. This producer emits tapes only.
A separately approved trainer callback provides loaded objects and a trusted
resource/deadline guard; it cannot run from CLI or select checkpoints.
"""
from __future__ import annotations
import copy
from collections import defaultdict
import hashlib
import json
import os
from pathlib import Path

VOCAB=151936
HIDDEN=896
HORIZON=7
PAD=151643
EOS=(151643,151645)
TEXT_STOPS=('\n','\r','.')
STAGES={'initial_untrained':'before','final_locked':'after'}
MAX_BATCH=24
MAX_CTX=512
BIND_FIELDS=('input_sha','prompt_sha','main_sha','ref_sha','append_sha')
DOMAINS=('text','wave','retention')

def canon(value):
    return json.dumps(value,sort_keys=True,separators=(',',':'),allow_nan=False).encode()

def hx(x):
    return hashlib.sha256(canon(x)).hexdigest()

def demand(ok,err):
    if not ok:raise RuntimeError(err)

def cache_hash(t,cache,mask=None):
    """Content over actual tensors, including BF16 bytes without dtype conversion."""
    m=hashlib.sha256()
    if mask is not None:
        x=mask.detach().contiguous()
        m.update(canon([list(x.shape),str(x.dtype)]))
        m.update(memoryview(x.view(t.uint8).cpu().numpy()).cast('B'))
    for layer in cache.layers:
        for v in (layer.keys,layer.values):
            x=v.detach().contiguous()
            m.update(canon([list(x.shape),str(x.dtype)]))
            m.update(memoryview(x.view(t.uint8).cpu().numpy()).cast('B'))
    return m.hexdigest()

def scope_tensor(t,x,tag):
    demand(t.is_tensor(x) and x.ndim==3 and x.shape[0]==1 and
           0<x.shape[1]<=MAX_CTX and x.shape[2]==HIDDEN and
           x.device.type=='cuda' and x.dtype in (t.float32,t.bfloat16) and
           bool(t.isfinite(x).all()),'invalid '+tag+' native embedding tensor')
    return x

def raw(tok,ids):
    use=ids[:-1] if ids and ids[-1] in EOS else ids
    return tok.decode(use,skip_special_tokens=False,clean_up_tokenization_spaces=False)

def step(t,host,cache,mask,instruction,*,inputs_are_ids=False,newmask=None,head=True,guard):
    guard()
    n=instruction.shape[1]
    rows=instruction.shape[0]
    demand(n>0 and rows>0 and mask.shape[0]==rows and
           cache.get_seq_length()==mask.shape[1] and mask.shape[1]+n<=MAX_CTX,
           'native cache or suffix violates fixed sequence envelope')
    if newmask is None:newmask=t.ones((rows,n),device=instruction.device,dtype=t.long)
    demand(newmask.shape==(rows,n),'bad append padding mask')
    full=t.cat([mask,newmask],1)
    pos=(full.cumsum(-1)-1).clamp(min=0)[:,-n:]
    kw=dict(past_key_values=cache,attention_mask=full,position_ids=pos,
            use_cache=True,return_dict=True)
    kw['input_ids' if inputs_are_ids else 'inputs_embeds']=instruction
    with t.autocast(device_type='cuda',dtype=t.bfloat16,cache_enabled=False):
        u=host.model(**kw)
        logits=host.get_output_embeddings()(u.last_hidden_state[:,-1,:]) if head else None
    demand(u.past_key_values is cache and cache.get_seq_length()==full.shape[1],
           'native fork returned inconsistent actual KV trajectory')
    if head:
        demand(logits.shape==(rows,VOCAB) and logits.device.type=='cuda' and
               logits.dtype==t.bfloat16 and bool(t.isfinite(logits).all()),
               'live full vocabulary native logits failed declared BF16/shape')
    return full,logits

def seal(t,host,x,guard):
    guard()
    x=scope_tensor(t,x,'pre-reference parent')
    seq=x.shape[1]
    mask=t.ones((1,seq),device=x.device,dtype=t.long)
    with t.autocast(device_type='cuda',dtype=t.bfloat16,cache_enabled=False):
        p=host.model(inputs_embeds=x,attention_mask=mask,use_cache=True,return_dict=True).past_key_values
    demand(p is not None and p.get_seq_length()==seq,'actual physical parent failed to seal')
    return p,mask,cache_hash(t,p,mask)

def subset(t,cache,mask,j):
    c=copy.deepcopy(cache)
    ix=t.tensor([j],dtype=t.long,device=mask.device)
    c.batch_select_indices(ix)
    return c,mask.index_select(0,ix)

def greedy(t,host,tok,immutable,mask,rows,keep,guard):
    """Exact full-vocab greedy; no candidate-ID mask or parser use.

    Logical positions ignore pads for already completed branches; all EOS
    tokens of completed live-prior branches are actually committed to cache.
    """
    n=len(rows)
    demand(0<n<=MAX_BATCH and len(keep)==n and
           all(x.shape==rows[0].shape and x.dtype==rows[0].dtype for x in rows),
           'batched exact query packing incompatible')
    c=copy.deepcopy(immutable)
    c.batch_repeat_interleave(n)
    m=mask.repeat_interleave(n,dim=0)
    x=t.cat(rows,0)
    m,s=step(t,host,c,m,x,guard=guard)
    ids=[[] for _ in rows]; stop=[None]*n
    for j in range(HORIZON):
        cand=s.argmax(-1).tolist()
        active=[v is None for v in stop]
        use=[]; flags=[]
        for q,got in enumerate(cand):
            if not active[q]:
                use.append(PAD);flags.append(0);continue
            ids[q].append(got);use.append(got);flags.append(1)
            if got in EOS:stop[q]='native_eos'
            elif any(v in raw(tok,ids[q]).lstrip(' \t\r\n') for v in TEXT_STOPS):stop[q]='native_text_end'
            elif j+1==HORIZON:stop[q]='horizon'
        alive=any(z is None for z in stop)
        if alive or any(keep):
            z=t.tensor(use,device=m.device,dtype=t.long).view(n,1)
            on=t.tensor(flags,device=m.device,dtype=t.long).view(n,1)
            m,s=step(t,host,c,m,z,inputs_are_ids=True,newmask=on,head=alive,guard=guard)
        if not alive:break
    demand(all(z is not None for z in stop),'fixed response horizon incomplete')
    out=[]
    for j,y in enumerate(ids):
        state=None
        if keep[j]:
            cc,mm=subset(t,c,m,j)
            state=(cc,mm,cache_hash(t,cc,mm))
        out.append((y,raw(tok,y),stop[j],state))
    return out

def split_parts(specs):
    grouped=defaultdict(list)
    for k,s,x in specs:
        grouped[(x.shape[1],str(x.dtype))].append((k,s,x))
    for rows in grouped.values():
        for j in range(0,len(rows),MAX_BATCH):yield rows[j:j+MAX_BATCH]

def normalize_parts(val):
    demand(type(val) is tuple and len(val)==2,'serializer must return exact (parent, suffix) embeddings')
    return val

def run_mother(t,host,connector,tok,private,public,build_eval_parts,guard):
    demand(public['domain'] in DOMAINS and type(public['trials']) is dict and public['trials'],
           'bad compiled public trial roster')
    specs=public['trials']
    active_prior={q['prior'] for q in specs.values() if q['prior'] is not None}
    demand(active_prior<=specs.keys(),'same-fork prior not in immutable intake')
    groups=defaultdict(list); revisions=defaultdict(list)
    for k,s in specs.items():
        if s['prior'] is None: groups[s['group']].append((k,s))
        else: revisions[s['prior']].append((k,s))
    tape={}; held_forks={}
    for group,g in groups.items():
        guard()
        prefix=None
        prepared=[]
        for k,s in g:
            pp,xx=normalize_parts(build_eval_parts(private,s,host,connector,tok,t,prior=None))
            pp=scope_tensor(t,pp,'ordinary parent')
            xx=scope_tensor(t,xx,'ordinary suffix')
            if prefix is None:prefix=pp
            else:
                demand(pp.shape==prefix.shape and pp.dtype==prefix.dtype and bool(t.equal(prefix,pp)),
                       'compiled same-main group has different pre-reference embeddings')
            prepared.append((k,s,xx))
        parent,mask,sha=seal(t,host,prefix,guard)
        for take in split_parts(prepared):
            batch=[x for _,_,x in take]
            keep=[k in active_prior for k,_,_ in take]
            built=greedy(t,host,tok,parent,mask,batch,keep,guard)
            for ((k,s,x),(ids,txt,stop,prior)) in zip(take,built,strict=True):
                fork_id=public['id']+'/'+k
                actual=prior[2] if prior else hx(['ordinary-native-tokens',sha,s['input_sha'],ids])
                row={key:s[key] for key in BIND_FIELDS}
                row.update(raw=txt,token_ids=ids,stop=stop,fork_id=fork_id,
                           cache_before=sha,cache_after=sha,fork_after_sha=actual,prior=None,
                           actual_live_cache=prior is not None)
                tape[k]=row
                if prior is not None:held_forks[k]=(prior,k,s,sha)
        demand(cache_hash(t,parent,mask)==sha,'immutable main physical prefix mutated by sibling')
        del prefix,parent,prepared
    for k0,branches in revisions.items():
        guard()
        demand(k0 in held_forks and k0 in tape,'no actual earlier member cache for revision')
        (pc,pm,p_hash),_,s0,sha=held_forks.pop(k0)
        a=tape[k0]; d=[]
        demand(cache_hash(t,pc,pm)==p_hash,'live earlier A1 cache receipt changed')
        for k,s in branches:
            demand(s['group']==s0['group'] and s['prompt_sha']==s0['prompt_sha'],
                   'revision changed main physical context or exact user query')
            # Prior answer IDs select lexical closure inside shared serializer.
            # Earlier answer embeddings are already present, never replayed.
            _,x=normalize_parts(build_eval_parts(private,s,host,connector,tok,t,prior=list(a['token_ids'])))
            d.append((k,s,scope_tensor(t,x,'revision append and repeated question')))
        for take in split_parts(d):
            built=greedy(t,host,tok,pc,pm,[q[2] for q in take],[False]*len(take),guard)
            for ((k,s,x),(ids,txt,stop,_)) in zip(take,built,strict=True):
                p={key:s[key] for key in BIND_FIELDS}
                p.update(raw=txt,token_ids=ids,stop=stop,fork_id=a['fork_id'],
                         cache_before=sha,cache_after=sha,
                         fork_after_sha=hx(['native-continuation',p_hash,s['input_sha'],ids]),
                         prior={key:a[key] for key in ('raw','token_ids','fork_after_sha')}|{'key':k0},
                         actual_live_cache=False)
                tape[k]=p
        demand(cache_hash(t,pc,pm)==p_hash,'one A3 branch mutated positive/sham live prior')
    demand(not held_forks and tape.keys()==specs.keys(),'native roster incomplete or unused revision cache')
    return tape

def execute(*,torch,host,connector,tok,checkpoint,manifest,stage,load_held,
            build_eval_parts,normalize_checkpoint,output_dir,guard):
    """Root-injected callback only. No truth, training numbers or outcomes opened.

    load_held returns unpacked (private_input_only, immutable_public_row) pairs.
    normalize_checkpoint associates the proven tensor hashes with this stage.
    Output is a sealed native transcript tape; not scored in this process.
    """
    guard()
    demand(stage in STAGES and callable(guard),'no authorized frozen snapshot role')
    name=STAGES[stage]
    out=Path(output_dir)
    demand(out.is_dir(),'missing private reserved output directory')
    target=out/(name+'.jsonl')
    tmp=out/(name+'.partial.jsonl')
    demand(not target.exists() and not tmp.exists(),'attempted reuse of native tape')
    s=normalize_checkpoint(checkpoint,name)
    host.eval();connector.eval()
    demand(next(host.parameters()).device.type=='cuda','strict CUDA-only native execution')
    seen=set(); bins=defaultdict(int);lines=0
    with torch.no_grad(),tmp.open('xb') as f:
        for private,public in load_held(manifest):
            guard()
            tag=(public['domain'],public['condition'],public['id'])
            demand(tag not in seen,'duplicate immutable held root')
            seen.add(tag);bins[tag[:2]]+=1
            tape=run_mother(torch,host,connector,tok,private,public,build_eval_parts,guard)
            f.write(canon(dict(domain=tag[0],condition=tag[1],id=tag[2],checkpoint=s,trials=tape))+b'\n')
            f.flush();os.fsync(f.fileno());lines+=len(tape)
        expected={('text','text'):64,('retention','retention'):64}
        for c in ('flat20','flat8','clock8','clock12','clock6','clock10','offgrid8','sweep8','pulse8'):
            expected['wave',c]=32
        demand(dict(bins)==expected,'exact text/retention/wave denominators are incomplete')
        guard()
    os.rename(tmp,target)
    with target.open('rb') as f:digest=hashlib.file_digest(f,'sha256').hexdigest()
    return dict(stage=name,path=target.name,sha256=digest,roots=len(seen),native_rows=lines,checkpoint=s)
