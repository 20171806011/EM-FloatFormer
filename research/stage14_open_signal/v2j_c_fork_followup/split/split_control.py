"""C auxiliary split control. Offline, one calibration fixture and one new seed only."""
import os,sys
os.environ.update(CUDA_VISIBLE_DEVICES="", HF_HUB_OFFLINE="1", HF_HUB_DISABLE_TELEMETRY="1",
                  HF_HUB_DISABLE_IMPLICIT_TOKEN="1", OMP_NUM_THREADS="1", MKL_NUM_THREADS="1",
                  OPENBLAS_NUM_THREADS="1", PYTHONDONTWRITEBYTECODE="1")
sys.dont_write_bytecode=True
from pathlib import Path
import hashlib,json,math,inspect

HERE=Path(__file__).resolve().parent
PREREG="7d0102bda8e55dfa97f73a743dcb231c98df3962fc89951b7355bbbadb1073be"

def check(condition,msg):
    if not condition: raise RuntimeError(msg)

def h(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

check(len(sys.argv)==3,"usage: python -B split_control.py PATH_TO_PARENT_RELEASE NEW_RESULT.json")
BASE=Path(sys.argv[1]).resolve()
OUT=Path(sys.argv[2])
check(h(HERE/"prereg.json")==PREREG,"frozen design")
spec=json.loads((HERE/"prereg.json").read_text())
check(h(BASE/"SHA256SUMS")==spec["parent_sha256sums"],"parent identity")
for row in (BASE/"SHA256SUMS").read_text().splitlines():
    digest,path=row.split("  ",1)
    check(h(BASE/path)==digest,"parent payload: "+path)
historical=json.loads((BASE/"partition.json").read_text())
sys.path.insert(0,str(BASE))

import torch
from packet import Packet,signal,sha
from fixture_host import random_host
from cache_audit import view,isolated_clone,validate_clone,metric,LIMITS
from run import software
from transformers.models.qwen3_5 import modeling_qwen3_5 as impl

def delta(a,b):
    check(a.shape==b.shape and a.dtype==b.dtype and a.isfinite().all() and b.isfinite().all(),"tensor geometry")
    x=a.float().reshape(-1)
    z=b.float().reshape(-1)
    d=(x-z).abs()
    norm=x.norm().item()
    return dict(shape=list(a.shape),dtype=str(a.dtype),equal_bytes=sha(a)==sha(b),ref_sha256=sha(a),
       alternate_sha256=sha(b),rel_l2=d.norm().item()/norm if norm else None,max_abs=d.max().item(),
       unequal_values=int((x!=z).sum()))

def logit(a,b):
    result=delta(a,b)
    result.update(ref_top1=int(a.argmax()),arm_top1=int(b.argmax()))
    top2=a.reshape(-1).float().topk(2).values
    result["ref_margin"]=float(top2[0]-top2[1])
    result["margin_sufficient"]=result["ref_margin"]>2*result["max_abs"]
    result["legacy_engineering_annotation_only"]=metric(a,b,"logits")["passed"]
    return result

def invoke(model,x,cache=None):
    start=0 if cache is None else int(cache.get_seq_length())
    end=start+x.shape[1]
    mask=torch.ones((1,end),dtype=torch.long)
    pos=torch.arange(start,end)[None]
    y=model(inputs_embeds=x,attention_mask=mask,position_ids=pos,cache=cache,use_cache=True,logits_to_keep=1)
    check(y.logits.isfinite().all() and int(y.cache.get_seq_length())==end,"nonfinite or cursor")
    return y,dict(x=sha(x),position=sha(pos),mask=sha(mask),cursor=end)

def signature(model,out):
    y,info=out
    return dict(**info,cache=view(y.cache,model.config.text_config,info["cursor"],torch.device("cpu"))["sha256"],
                logits=sha(y.logits))

def compare_ownership(model,prompt,prefix):
    cfg=model.config.text_config
    dev=torch.device("cpu")
    n=prefix.shape[1]
    # Build independent R without touching any shared branch object.
    unshared=invoke(model,prefix)
    before=signature(model,unshared)
    solo=invoke(model,prompt,unshared[0].cache)
    one=signature(model,solo)
    fresh=invoke(model,prefix)
    root=fresh[0].cache
    check(signature(model,fresh)==before,"different matched prefills")
    a,b,other=[isolated_clone(root,cfg,n,dev) for _ in range(3)]
    for i,j in ((a,b),(a,other),(b,other)):
        validate_clone(i,j,cfg,n,dev)
    def frozen(c):
        return view(c,cfg,n,dev)["sha256"]
    def unchanged(label,siblings):
        check(signature(model,fresh)==before,"root mutation after "+label)
        check(all(frozen(c)==before["cache"] for c in siblings),"sibling mutation after "+label)
    probe=invoke(model,prompt,a)
    check(signature(model,probe)==one,"cloned branch != independent matched R")
    unchanged("first",[b,other])
    distract=model.get_input_embeddings()(torch.tensor([[5,6,7,8,9]]))
    noise=invoke(model,distract,other)
    unchanged("distractor",[b])
    noise_before=signature(model,noise)
    check(signature(model,probe)==one,"finished branch mutated")
    second=invoke(model,prompt,b)
    unchanged("second",[])
    check(signature(model,second)==one and signature(model,probe)==one and signature(model,noise)==noise_before,
          "late branch mutated or contaminated")
    return solo[0],dict(prefill=before,reference=one,interleaved=noise_before,branch_1=signature(model,probe),
                         branch_2=signature(model,second),root_and_siblings_after_each=True,
                         storage_disjoint=True,identical_matched_reconstruction=True)

def one_call(model,x,cut):
    """Keep host graph as one 122-position call; split just layer-0 recurrence."""
    check(x.shape[1]==122 and cut in (None,64,116),"arm")
    original=impl.torch_chunk_gated_delta_rule
    visits=[]
    obs={}
    def tap(query,key,value,*args,**kw):
        i=len(visits)
        visits.append(i)
        if i:
            return original(query,key,value,*args,**kw)
        check(not args and kw["initial_state"] is None and kw["output_final_state"] and
              kw["use_qk_l2norm_in_kernel"] and kw.get("chunk_size",64)==64 and
              kw.get("cu_seqlens") is None,"kernel flags")
        rest={k:v for k,v in kw.items() if k not in ("g","beta","initial_state","output_final_state")}
        check(not any(torch.is_tensor(v) for v in rest.values()),"unexpected per-token extra in kernel")
        args5=(query,key,value,kw["g"],kw["beta"])
        check(all(z.shape[1]==122 and z.isfinite().all() for z in args5),"input size")
        obs["kernel_inputs"]={k:sha(z) for k,z in zip(("q","k","v","g","beta"),args5)}
        if cut is None:
            y,state=original(query,key,value,**kw)
        else:
            # Same operator, valid contiguous-index slices, same global visible mask.
            # No refilling activations; the first segment computes all of its own state.
            chunks=[]
            state=None
            for lo,hi in ((0,cut),(cut,122)):
                a,b,c,g,beta=[z[:,lo:hi] for z in args5]
                part,state=original(a,b,c,g=g,beta=beta,initial_state=state,output_final_state=True,**rest)
                check(state.dtype==torch.float32 and state.isfinite().all(),"carry dtype or finiteness")
                chunks.append(part)
            y=torch.cat(chunks,1)
        obs.update(kernel_out=y.detach().clone(),state=state.detach().clone())
        return y,state
    impl.torch_chunk_gated_delta_rule=tap
    try:
        out,info=invoke(model,x)
        check(visits==[0,1,2],"must touch three linear layers")
        check(sha(out.cache.layers[0].recurrent_states[0])==sha(obs["state"]),"cache mismatch")
        obs.update(logits=out.logits.clone(),host_inputs=info)
        return obs
    finally:
        impl.torch_chunk_gated_delta_rule=original

def analyze(model,prefix,prompt,natural=None):
    x=torch.cat((prefix,prompt),1)
    ref=one_call(model,x,None)
    out=dict(kernel_inputs=ref["kernel_inputs"],host_inputs=ref["host_inputs"],
             ref_logits_sha256=sha(ref["logits"]),arms={})
    if natural is not None:
        out["natural_split"]=dict(logits=logit(ref["logits"],natural.logits),layer0_state=delta(
           ref["state"],natural.cache.layers[0].recurrent_states[0]))
    for cut in (64,116):
        arm=one_call(model,x,cut)
        check(arm["kernel_inputs"]==ref["kernel_inputs"] and arm["host_inputs"]==ref["host_inputs"],
              "non-intervened input changed")
        out["arms"][str(cut)]=dict(same_inputs=True,layer0_output=delta(ref["kernel_out"],arm["kernel_out"]),
             layer0_recurrent=delta(ref["state"],arm["state"]),logits=logit(ref["logits"],arm["logits"]))
    return out

@torch.no_grad()
def run():
    check(str(torch.__version__)=="2.14.1+cpu" and torch.version.cuda is None,"CPU only")
    torch.set_num_threads(1)
    soft=software(False)
    source=Path(inspect.getfile(impl))
    info=dict(scope="one new CPU seed; not real 4B or C acceptance",real_4b=False,stage_C="NOT_EVALUATED",
       synthetic_ABI=True,experiment_sha256=h(Path(__file__)),prereg_sha256=PREREG,modeling_sha256=h(source),
       observed_software=soft,untouched_limits=LIMITS)
    torch.manual_seed(613)
    m=random_host()
    p=Packet()(signal()).detach()
    check(sha(p)==historical["prefix_sha256"],"prefix changed")
    ids=torch.tensor([spec["inputs"]["question_tokens"]],dtype=torch.long)
    q=m.get_input_embeddings()(ids)
    info.update(packet_sha256=sha(p),prompt_ids=ids.tolist()[0],seed613_BF16=analyze(m,p,q))
    a=info["seed613_BF16"]
    check(a["ref_logits_sha256"]==historical["bf16"]["ref_logits_sha256"],"old monolithic anchor changed")
    prior=historical["bf16"]["split_logits_sha256"]
    info["prior_613_split_logits_sha256"]=prior
    del m,q
    torch.manual_seed(614)
    m=random_host()
    q=m.get_input_embeddings()(ids)
    natural,owner=compare_ownership(m,q,p)
    info["ownership_614"]=owner
    b=analyze(m,p,q,natural)
    info["seed614_BF16"]=b
    m=m.float()
    p=p.float()
    q=q.float()
    fresh,_=invoke(m,p)
    sf,_=invoke(m,q,fresh.cache)
    f=analyze(m,p,q,sf)
    info["seed614_FP32_upcast"]=f
    def aligned(z):return z["arms"]["64"]["logits"]["equal_bytes"]
    def shifted(z):return z["arms"]["116"]["logits"]["alternate_sha256"]
    info["hypotheses"]=dict(
        H1=aligned(a) and aligned(b),
        H2=shifted(a)==prior,
        H3=(not b["arms"]["116"]["logits"]["equal_bytes"] and
            shifted(b)==b["natural_split"]["logits"]["alternate_sha256"]),
        H4=f["natural_split"]["logits"]["rel_l2"]<b["natural_split"]["logits"]["rel_l2"])
    return info

if __name__=="__main__":
    check(not OUT.exists(),"a fresh result filename is required")
    with OUT.open("x") as out:
        result=run()
        json.dump(result,out,indent=2,sort_keys=True,allow_nan=False)
        out.write("\n")
    print(json.dumps(result["hypotheses"]))
    for name in ("seed613_BF16","seed614_BF16","seed614_FP32_upcast"):
        z=result[name]
        print(name,"natural",z.get("natural_split",{}).get("logits",{}).get("rel_l2"))
        for k,v in z["arms"].items():
            print(" cut",k,"out",v["layer0_output"]["rel_l2"],"state",v["layer0_recurrent"]["rel_l2"],
                  "logits",v["logits"]["rel_l2"],"equal",v["logits"]["equal_bytes"])

