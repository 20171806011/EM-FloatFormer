"""Pinned Transformers 5.24 DynamicCache audit, including non-KV recurrent state."""
import copy, hashlib, json, math
import torch
from packet import require, sha

# Same-shaped execution must match exactly. Only a changed GEMM/recurrence partition
# can use these separate preregistered guardrails, not a formal FP error bound.
LIMITS={"logits":{"relative":1/32,"cosine":0.999,"max_over_ref_rms":0.5},
        "state":{"relative":1/16,"cosine":0.998,"max_over_ref_rms":1.0}}
ABS_FLOOR=2.0**-16

def digest(x):
    return hashlib.sha256(json.dumps(x,sort_keys=True,separators=(",",":"),allow_nan=False).encode()).hexdigest()

def metric(x,y,kind):
    """x is independent reference; y is partitioned result. No post-hoc threshold fitting."""
    require(x.shape==y.shape and x.dtype==y.dtype and x.numel()>0, "comparison geometry")
    a=x.detach().float().reshape(-1)
    b=y.detach().float().reshape(-1)
    require(a.isfinite().all() and b.isfinite().all(),"NaN/Inf")
    r=torch.linalg.vector_norm(a)
    n=torch.linalg.vector_norm(b)
    e=torch.linalg.vector_norm(b-a)
    peak=(a-b).abs().max()
    cos=(a@b)/(r*n).clamp_min(1e-30)
    r,n,e,peak,cos=torch.stack([r,n,e,peak,cos]).tolist()
    require(all(math.isfinite(v) for v in (r,n,e,peak,cos)),"metric overflow")
    rms=r/math.sqrt(a.numel())
    rel=e/r if r else None
    cos=max(-1.,min(1.,cos)) if r and n else None
    peakr=peak/rms if rms else None
    bound=LIMITS[kind]
    ok=(peak<=ABS_FLOOR if rms<ABS_FLOOR else
        (rel<=bound["relative"] and cos is not None and cos>=bound["cosine"] and peakr<=bound["max_over_ref_rms"]))
    out=dict(relative=rel,cosine=cos,max_abs=peak,max_over_ref_rms=peakr,ref_rms=rms,passed=ok)
    if kind=="logits":
        values=a.topk(2).values.tolist()
        gap=values[0]-values[1]
        out.update(same_argmax=int(a.argmax())==int(b.argmax()),margin=gap,margin_certified=gap>2*peak,
                   reference_token=int(a.argmax()),incremental_token=int(b.argmax()),
                   ref_sha256=sha(x),inc_sha256=sha(y))
        out["passed"]=out["passed"] and out["same_argmax"]
    return out

def tensors(cache,cfg,expected,device):
    require(type(cache).__name__=="DynamicCache" and not getattr(cache,"offloading",False),"nonstandard cache")
    require(expected>0 and int(cache.get_seq_length())==expected and len(cache.layers)==cfg.num_hidden_layers,
            "global cursor or layer count")
    visible={}
    for i,(k,l) in enumerate(zip(cfg.layer_types,cache.layers,strict=True)):
        if k=="full_attention":
            require(type(l).__name__=="DynamicLayer" and l.is_initialized and l.get_seq_length()==expected
                    and cache.get_seq_length(i)==expected,"per-layer KV cursor")
            shape=(1,cfg.num_key_value_heads,expected,cfg.head_dim)
            specs=[("keys",l.keys,shape,torch.bfloat16),("values",l.values,shape,torch.bfloat16)]
        else:
            require(k=="linear_attention" and type(l).__name__=="LinearAttentionLayer" and
                    l.number_of_states==1 and not l.record_past and l.has_previous_state=={0:True} and
                    l.is_conv_states_initialized==l.is_recurrent_states_initialized=={0:True} and
                    l.conv_kernel_size=={0:cfg.linear_conv_kernel_dim} and
                    set(l.conv_states)==set(l.recurrent_states)=={0},"DeltaNet schema")
            nk=cfg.linear_num_key_heads
            nv=cfg.linear_num_value_heads
            dk=cfg.linear_key_head_dim
            dv=cfg.linear_value_head_dim
            specs=[("conv",l.conv_states[0],(1,2*nk*dk+nv*dv,cfg.linear_conv_kernel_dim),torch.bfloat16),
                   ("recurrent",l.recurrent_states[0],(1,nv,dk,dv),torch.float32)]
        for name,t,shape,dtype in specs:
            require(torch.is_tensor(t) and tuple(t.shape)==shape and t.device==device and t.dtype==dtype and
                    not t.requires_grad and t.isfinite().all(),f"bad state {i}.{name}")
            visible[f"{i}.{name}"]=t
    return visible

def view(cache,cfg,expected,device):
    items=tensors(cache,cfg,expected,device)
    rows,seen={},set()
    for key,x in items.items():
        storage=x.untyped_storage()
        addr=(x.device,storage.data_ptr())
        n=0 if addr in seen else storage.nbytes()
        seen.add(addr)
        rows[key]=dict(shape=list(x.shape),stride=list(x.stride()),dtype=str(x.dtype),sha256=sha(x),
            logical_bytes=x.numel()*x.element_size(),unique_bytes=n,
            cursor=expected,cursor_source="own_kv_length" if key.split(".")[1] in ("keys","values")
            else "global_nonKV_has_no_own_cursor")
    core=dict(cursor=expected,tensors=rows)
    return dict(**core,sha256=digest(core),logical_bytes=sum(z["logical_bytes"] for z in rows.values()),
                unique_bytes=sum(z["unique_bytes"] for z in rows.values()))

def validate_clone(a,b,cfg,cursor,device):
    aa,bb=(tensors(c,cfg,cursor,device) for c in (a,b))
    require(a is not b and a.layers is not b.layers,"shallow cache copy")
    for left,right in zip(a.layers,b.layers,strict=True):
        require(left is not right,"shared layer")
        for k,v in vars(left).items():
            if isinstance(v,(list,dict)):
                require(v is not getattr(right,k),"shared state map")
    def addr(values):
        return {v.untyped_storage().data_ptr() for v in values.values()}
    require(addr(aa).isdisjoint(addr(bb)),"shared backing storage")
    require(aa.keys()==bb.keys() and all(sha(aa[k])==sha(bb[k]) for k in aa),"clone differs")
    return b

def isolated_clone(root,cfg,cursor,device):
    return validate_clone(root,copy.deepcopy(root),cfg,cursor,device)

def compare_states(ref,inc,cfg,cursor,device):
    a,b=(tensors(t,cfg,cursor,device) for t in (ref,inc))
    require(a.keys()==b.keys(),"state fields")
    by_tensor={k:metric(a[k],b[k],"state") for k in a}
    return dict(passed=all(v["passed"] for v in by_tensor.values()),tensors=by_tensor)

