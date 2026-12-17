"""One post-observation diagnostic on the 116-row fixture and the second question only."""
import os
os.environ.update(HF_HUB_OFFLINE="1",HF_HUB_DISABLE_TELEMETRY="1",CUDA_VISIBLE_DEVICES="")
import copy,json,math
import torch
from fixture_host import random_host
from packet import Packet,signal,SEED,require,sha

def compare(a,b):
    require(a.keys()==b.keys(),"diagnostic trace schema")
    out={}
    for k,x in a.items():
        y=b[k]
        require(x.shape==y.shape,"diagnostic trace shape")
        e=(x.float()-y.float()).abs()
        den=x.float().norm().item()
        out[k]=dict(equal_bytes=sha(x)==sha(y),rel_l2=e.norm().item()/den if den else None,
                    max_abs=e.max().item())
    return out

def summarize(a,b):
    values=compare(a,b)
    return dict(first_unequal=next((k for k,v in values.items() if not v["equal_bytes"]),None),rows=values)

@torch.no_grad()
def inspect(m,p,q):
    d=next(m.parameters()).dtype
    p=p.to(dtype=d)
    prompt=m.get_input_embeddings()(q)
    rows={}
    handles=[]
    def hook(k):
        def grab(mod,args,out):
            if isinstance(out,tuple):
                out=out[0]
            rows[k]=out.detach().clone()
        return grab
    from transformers.models.qwen3_5 import modeling_qwen3_5 as q35
    original=q35.torch_chunk_gated_delta_rule
    substitute=None
    def capture(q0,k0,v0,*args,**kwargs):
        i=sum(k.endswith(".kernel_in_q") for k in rows)
        offset=0 if q0.shape[1]==p.shape[1] else p.shape[1]
        sl=slice(offset,offset+q0.shape[1])
        if i==0 and substitute in ("0.g","0.g.prefix","0.g.suffix"):
            if substitute=="0.g" or (offset==0)==(substitute=="0.g.prefix"):
                kwargs["g"]=whole["0.kernel_in_g"][:,sl].contiguous().clone()
        for name,z in (("q",q0),("k",k0),("v",v0),("g",kwargs["g"]),("beta",kwargs["beta"])):
            rows[f"{i}.kernel_in_{name}"]=z.detach().clone()
        val=original(q0,k0,v0,*args,**kwargs)
        if i==0 and substitute=="0.output":
            val=(whole["0.kernel_out"][:,sl].contiguous().clone(),val[1])
        rows[f"{i}.kernel_out"]=val[0].detach().clone()
        return val
    q35.torch_chunk_gated_delta_rule=capture
    for i,layer in enumerate(m.model.language_model.layers):
        for name in ("input_layernorm","linear_attn.in_proj_qkv","linear_attn.in_proj_z","linear_attn.in_proj_b","linear_attn.in_proj_a","linear_attn","self_attn",
                     "post_attention_layernorm","mlp",""):
            child=layer
            for piece in name.split(".") if name else ():
                child=getattr(child,piece,None)
            if child is not None:
                handles.append(child.register_forward_hook(hook(f"{i}."+(name or "residual_out"))))
    def run(x,cache=None,cached=True):
        rows.clear()
        n=0 if cache is None else int(cache.get_seq_length())
        end=n+x.shape[1]
        inp={"input_ids" if x.ndim==2 else "inputs_embeds":x}
        y=m(**inp,cache=cache,position_ids=torch.arange(n,end)[None],
            attention_mask=torch.ones(1,end,dtype=torch.long),use_cache=cached,logits_to_keep=1)
        return y.cache,dict(rows,logits=y.logits.detach().clone())
    def last(v):
        return {k:x[:,-q.shape[1]:].clone() for k,x in v.items()}
    try:
        both=torch.cat((p,prompt),1)
        _,whole=run(both)
        _,whole2=run(both)
        _,nocache=run(both,cached=False)
        root,base=run(p)
        _,split=run(q,copy.deepcopy(root))
        _,clone_again=run(q,copy.deepcopy(root))
        independent,_=run(p)
        _,no_share=run(q,independent)
        independent,_=run(p)
        _,embeds=run(prompt,independent)
        prefix_whole={k:v[:,:p.shape[1]] for k,v in whole.items() if k!="logits"}
        prefix_solo={k:v for k,v in base.items() if k!="logits"}
        trials={
            "prefix_segment_full_vs_prefix_only":summarize(prefix_whole,prefix_solo),
            "suffix_full_vs_split":summarize(last(whole),split),
            "same_split_clone_vs_fresh_unshared":summarize(split,no_share),
            "same_split_ids_vs_embeds":summarize(split,embeds),
            "same_split_two_clones":summarize(split,clone_again),
            "same_full_repeat":summarize(whole,whole2),
            "full_allocated_vs_cacheless":summarize(whole,nocache)}
        for name in ("same_split_clone_vs_fresh_unshared","same_split_ids_vs_embeds",
                     "same_split_two_clones","same_full_repeat"):
            require(trials[name]["first_unequal"] is None,"nondeterministic "+name)
        ablations={}
        if d==torch.bfloat16:
            for substitute in ("0.g","0.g.prefix","0.g.suffix","0.output"):
                trialbase,_=run(p)
                _,trial=run(q,trialbase)
                ablations[substitute]=summarize(last(whole),trial)
        return dict(dtype=str(d),trials=trials,first_layer_counterfactuals=ablations,ref_argmax=int(whole["logits"].argmax()),
                    split_argmax=int(split["logits"].argmax()),ref_logits_sha256=sha(whole["logits"]),
                    split_logits_sha256=sha(split["logits"]))
    finally:
        q35.torch_chunk_gated_delta_rule=original
        for h in handles:
            h.remove()

if __name__=="__main__":
    require(torch.version.cuda is None and str(torch.__version__)=="2.14.1+cpu","CPU-only diagnostic")
    torch.set_num_threads(1)
    torch.manual_seed(SEED)
    m=random_host()
    p=Packet()(signal()).detach()
    q=torch.tensor([[10,11,12,13,14,15]])
    result=dict(real_4b=False,synthetic_ABI=True,post_hoc=True,stage_C="NOT_EVALUATED",
                setup="Same already-rounded weights/prefix upcast for FP32; no new training or checkpoint.",
                prefix_sha256=sha(p),bf16=inspect(m,p,q),fp32_upcast=inspect(m.float(),p,q))
    print(json.dumps(result,sort_keys=False,indent=2,allow_nan=False))

