"""Only a CPU synthetic ABI rehearsal. No model load, download, GPU or grant path."""
import hashlib,os,sys,json,resource,copy
from pathlib import Path
resource.setrlimit(resource.RLIMIT_AS,(2999984128,2999984128))
os.environ.update(HF_HUB_OFFLINE="1",HF_HUB_DISABLE_IMPLICIT_TOKEN="1",
                  HF_HUB_DISABLE_TELEMETRY="1",TOKENIZERS_PARALLELISM="false",
                  CUDA_VISIBLE_DEVICES="",OMP_NUM_THREADS="1",MKL_NUM_THREADS="1",
                  OPENBLAS_NUM_THREADS="1",MALLOC_ARENA_MAX="2")
def need(ok,key):
    if not ok: raise RuntimeError(key)
def hashfile(p):
    with open(p,"rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()
here=Path(__file__).resolve().parent
need(len(sys.argv)==4,"fixture.py previous-host previous-layout new-empty-directory")
host,layout,out=(Path(p).resolve() for p in sys.argv[1:])
out.mkdir(exist_ok=False)
os.environ["TORCHINDUCTOR_CACHE_DIR"]=str(out/"torch-cache")
need(hashfile(host/"SHA256SUMS")=="0ec122c097e76579e440e96c2f24a2452d50d11e56c85dc317fc67d39fb8ca30","original host hash")
for row in (host/"SHA256SUMS").read_text().splitlines():
    sha,name=row.split("  ",1)
    need(hashfile(host/name)==sha,"host payload "+name)
need(hashfile(layout/"strict_schema.py")=="83d00ad48326247acbfef6e2f82c4ab2373cd50041b1e634f85c9ea937224cce","layout hash")
sys.path[:0]=[str(here),str(host),str(layout)]
import torch
import run
from transformers import Qwen3_5Config,Qwen3_5ForConditionalGeneration
import transformers.models.qwen3_5.modeling_qwen3_5 as m
from packet import Packet, SEED, signal
from paired import Paired,disjoint
from cache_audit import digest
need(torch.__version__=="2.14.1+cpu" and torch.version.cuda is None,"CPU only")
torch.set_num_threads(1)
torch.manual_seed(SEED)
info=run.software(False)
cfg=Qwen3_5Config(text_config=dict(hidden_size=2560, intermediate_size=16, num_hidden_layers=32,
    num_attention_heads=2, num_key_value_heads=1, head_dim=16, linear_conv_kernel_dim=4,
    linear_num_key_heads=1,linear_num_value_heads=1,linear_key_head_dim=8,linear_value_head_dim=8,
    layer_types=(["linear_attention"]*3+["full_attention"])*8, max_position_embeddings=4096,
    vocab_size=97,rope_parameters=dict(rope_type="default",rope_theta=10000.,partial_rotary_factor=0.5,
    mrope_interleaved=True,mrope_section=[1,1,2])), vision_config=dict(depth=1,hidden_size=32,
    intermediate_size=64,num_heads=4,out_hidden_size=2560,num_position_embeddings=16,deepstack_visual_indexes=[]),
    image_token_id=94,video_token_id=93,vision_start_token_id=95,vision_end_token_id=96)
cfg._attn_implementation="sdpa"
model=Qwen3_5ForConditionalGeneration(cfg).eval().to(dtype=torch.bfloat16).requires_grad_(False)
prompts=[[1,2,3,4],list(range(5,10)),list(range(10,20))]
a=Paired(model,Packet(),prompts,[20,21])
receipt=dict(RLIMIT_AS=resource.getrlimit(resource.RLIMIT_AS),scope="CPU synthetic 32 thin layers, not Qwen 4B or checkpoint C25",real_4b=False,
             stage_C="NOT_EVALUATED",gpu_used=False,optimizer_steps=0,seed=SEED,software=info,
             parameters=model.num_parameters(),prompts=prompts,forced=list(a.forced),
             paired_sha256=hashfile(here/"paired.py"),fixture_sha256=hashfile(here/"fixture.py"))
def checkpoint(x):
    receipt["trace"]=x
    tmp=out/"private-trace.part"
    tmp.write_text(json.dumps(receipt,allow_nan=False,separators=(',',':'))+'\n')
    tmp.replace(out/"private-trace.json")
    print("profiles",len(x["profiles"]),"calls",a.calls,flush=True)
def faultcheck():
    with torch.no_grad():
        c=a.invoke(a.q[0])[0].cache
        n=a.q[0].shape[-1]
        b=copy.deepcopy(c)
        d=copy.deepcopy(c)
        def catch(name,op,why):
            try:op()
            except (RuntimeError,ValueError) as e:
                need(why in str(e),name+" unexpected rejection "+str(e));return name
            raise AssertionError("accepted "+name)
        def inject(effect):
            x=copy.deepcopy(b)
            effect(x)
            disjoint([(c,n),(x,n)],a.c,a.d)
            a.state(x,n)
        bad=[]
        bad.append(catch("hidden-field",lambda:inject(lambda x:setattr(x.layers[30],"hidden",1)),"schema"))
        bad.append(catch("foreign-cross-layer-view",lambda:inject(lambda x:setattr(x.layers[31],
                         "keys",c.layers[3].keys.view_as(c.layers[3].keys))),"intersecting storage"))
        bad.append(catch("shared-state-map",lambda:inject(lambda x:setattr(x.layers[30],
                         "has_previous_state",c.layers[0].has_previous_state)),"shared mutable"))
        bad.append(catch("late-key-truncation",lambda:inject(lambda x:setattr(x.layers[31],
                         "keys",x.layers[31].keys[:,:,:-1,:])),"KV cursor"))
        bad.append(catch("bad-rec-dtype",lambda:inject(lambda x:x.layers[30].recurrent_states.update(
                         {0:x.layers[30].recurrent_states[0].bfloat16()})),"invalid 30.recurrent"))
        bad.append(catch("NaN",lambda:inject(lambda x:x.layers[31].values.fill_(float('nan'))),"bad state"))
        for key,obj in (("root",c),("not-yet-started",b),("already-finished",d)):
            def transient():
                with a.holding((c,n),(b,n),(d,n)):
                    t=obj.layers[30].recurrent_states[0]
                    saved=t.clone()
                    try:
                        t.zero_()
                        a.guard()
                    finally:
                        t.copy_(saved)
            bad.append(catch("set-restore-"+key,transient,"inactive state changed"))
        return bad
receipt["faults"]=faultcheck()
with torch.no_grad():
    z=torch.zeros((1,8192),dtype=torch.complex64)
    zero=a.p(z)
    need(zero is not None and tuple(zero.shape)==(1,116,2560),"visible zeros silently dropped")
    receipt["visible_zero_slots"]=zero.size(1)
a.calls=0
a.timings=[]
pages=(1,4,8,16)
result=a.smoke(pages,checkpoint)
summary={k:v for k,v in receipt.items() if k!="trace"}
summary.update(absent_dark_equal=True,control_modes=sorted(result["controls"]),status="OFFLINE_REHEARSAL_ONLY",frozen=result["after"]==result["before"],
               forwards=result["forwards"],profiles=[],elapsed_s=result["elapsed_s"],
               maxrss_KiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
               trace_sha256=hashfile(out/"private-trace.json"))
for x in result["profiles"]:
    p=x["paired"]
    tags=p["trace_hashes"]
    refs=p["references"]
    for q in (1,2):
        for key in [f"Rprime{q}",f"S{q}",f"AB.{q}",f"BA.{q}",f"ATB.{q}",f"N{q}"]:
            need(tags[key]==digest(refs[q]),"baseline comparison")
    obs=[r for v in p["N"].values() for r in v]
    need(len(obs)==6 and all(len(r["states"])==64 for r in obs),"numeric coverage")
    summary["profiles"].append(dict(pages=x["pages"],slots=x["pages"]*116,encoding_calls=x["forward_prefixes"],
        root_sha256=p["root"]["sha256"],prefills=p["prefill_count"],paths=tags,
        cache_check_boundaries=p["boundaries"],protected_state_rechecks=p["protected_checks"],
        max_checked_simultaneous_state_bytes=p["max_checked_simultaneous_state_bytes"],ownership=p["ownership"],
        grad_norm=x["gradient"]["grad_norm"],gradient_nonzero=x["gradient"]["grad_nonzero"],
        N_free=p["N_free"],N_no_cache_logits=[r["uncached"] for r in obs],
        N_same_argmax=sum(r["whole"]["same_argmax"] for r in obs),
        N_certified=sum(r["whole"]["margin_certified"] for r in obs),
        N_exact=sum(r["whole"]["first_byte_zero_based"] is None for r in obs),
        N_slots_with_diff=sum(v["first_byte_zero_based"] is not None for r in obs for v in r["states"].values()),
        N_per_step_first_different_slot=[r["first_different_slot"] for r in obs],
        N_slots_compared=sum(len(r["states"]) for r in obs),N_logits=[r["whole"] for r in obs]))
(out/"summary.json").write_text(json.dumps(summary,sort_keys=True,indent=2,allow_nan=False)+"\n")
print("OFFLINE_REHEARSAL_ONLY",summary["forwards"],summary["maxrss_KiB"],flush=True)

