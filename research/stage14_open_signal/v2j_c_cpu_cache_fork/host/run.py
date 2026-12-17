"""Offline by default. Does not allocate a runtime, authenticate, download models, spend or train."""
import argparse, hashlib, importlib.metadata as md, importlib.util, json, os, sys, time
from pathlib import Path
os.environ.update(HF_HUB_OFFLINE="1",HF_HUB_DISABLE_IMPLICIT_TOKEN="1",HF_HUB_DISABLE_TELEMETRY="1",
                  TOKENIZERS_PARALLELISM="false")
import torch
from audit import Audit, measured
from packet import Packet, SEED, ROOT, require, filehash

LOCK="4633b6970e981e4a05767ca69fceeb784a907d85e3e75af5cb709a1041bf9945"
require(filehash(ROOT/"qwen.lock.json")==LOCK,"unreviewed snapshot manifest")
PINS=json.loads((ROOT/"qwen.lock.json").read_text())
FIXTURE_PROMPTS=[[1,2,3,4],[5,6,7,8,9],[10,11,12,13,14,15]]
TEXT=["Read the signal.","Which burst was stronger?","What was the relative phase between the two bursts?"]

def pin_tree(entries):
    h=hashlib.sha256()
    for k,v in sorted(entries.items()):
        h.update(k.encode()+b"\0"+bytes.fromhex(v))
    return h.hexdigest()

def check_file(p,r):
    require(p.is_file() and p.stat().st_size==r["bytes"],"missing or wrong size: "+p.name)
    if "sha256" in r:
        value=filehash(p)
        require(value==r["sha256"],"SHA256 mismatch: "+p.name)
    else:
        require(r["bytes"]<10_000_000 and not p.name.endswith(".safetensors"),"weak weight pin")
        b=p.read_bytes()
        require(hashlib.sha1(f"blob {len(b)}\0".encode()+b).hexdigest()==r["git_blob"],"Git blob mismatch: "+p.name)
        value=hashlib.sha256(b).hexdigest()
    return value

def verify_snapshot(path):
    require(path.name==PINS["revision"] and path.is_dir(),"exact snapshot revision required")
    require({p.name for p in path.iterdir()}==set(PINS["files"]),"use an isolated snapshot of only the pinned files")
    digests={n:check_file(path/n,r) for n,r in PINS["files"].items()}
    w=pin_tree({n:v for n,v in digests.items() if n.endswith(".safetensors")})
    require(w==PINS["weights_tree_sha256"],"weights tree mismatch")
    config=pin_tree({n:v for n,v in digests.items() if not n.endswith(".safetensors")})
    return dict(weights=w,tokenizer_config_measured=config,file_sha256=digests)

def software(native):
    import transformers
    base=Path(transformers.__file__).parent
    t=pin_tree({p.relative_to(base).as_posix():filehash(p) for p in base.rglob("*.py")})
    require(t==PINS["transformers_py_sha256"],"Transformers code hash")
    if native:
        expected=PINS["native_versions"]
    else:
        expected={"torch":"2.14.1+cpu","transformers":"5.24.0","numpy":"2.3.5"}
    versions={k:md.version(k) for k in expected}
    require(versions==expected and str(torch.__version__)==versions["torch"],"software pin mismatch")
    require(not importlib.util.find_spec("causal_conv1d"),"unreviewed conv kernel")
    return dict(python=sys.version.split()[0],versions=versions,transformers_sha256=t)

def hardware():
    # Call only inside an already allocated, explicitly authorized Colab L4 worker.
    require(importlib.util.find_spec("google") is not None and importlib.util.find_spec("google.colab") is not None,
            "provisioned Colab only")
    require(torch.version.cuda=="13.0" and torch.cuda.device_count()==1,"exact CUDA / single card")
    p=torch.cuda.get_device_properties(0)
    require(p.name in ("L4","NVIDIA L4") and (p.major,p.minor)==(8,9)
            and 21*2**30<=p.total_memory<=24*2**30,"wrong GPU")
    require(torch.cuda.is_bf16_supported(including_emulation=False),"native BF16 mandatory")
    mat=torch.backends.cuda.matmul
    mat.allow_tf32=False
    torch.backends.cudnn.allow_tf32=False
    mat.allow_bf16_reduced_precision_reduction=False
    flags=[mat.allow_tf32,torch.backends.cudnn.allow_tf32,mat.allow_bf16_reduced_precision_reduction]
    require(not any(flags),"precision flags")
    free,total=torch.cuda.mem_get_info()
    require(free>=18*2**30,"insufficient free VRAM")
    return dict(name=p.name,sm=89,total_bytes=total,free_initial=free,cuda=torch.version.cuda,
                flags=flags,native_bf16=True)

def native_host(path):
    from transformers import Qwen3_5ForConditionalGeneration,AutoTokenizer
    tok=AutoTokenizer.from_pretrained(str(path),local_files_only=True,trust_remote_code=False,token=False)
    prompts=[tok(x,add_special_tokens=False)["input_ids"] for x in TEXT]
    host,info=Qwen3_5ForConditionalGeneration.from_pretrained(
        str(path),dtype=torch.bfloat16,local_files_only=True,token=False,use_safetensors=True,
        trust_remote_code=False,attn_implementation="sdpa",output_loading_info=True)
    require(not any(info.get(k) for k in ("missing_keys","unexpected_keys","mismatched_keys","error_msgs")),
            "missing or unexpected checkpoint tensor")
    host=host.to("cuda").requires_grad_(False).eval()
    cfg=host.config.text_config
    require((cfg.num_hidden_layers,cfg.hidden_size,cfg.vocab_size)==(32,2560,248320)
            and list(cfg.layer_types)==(["linear_attention"]*3+["full_attention"])*8
            and cfg._attn_implementation=="sdpa","wrong Qwen layout")
    require(all(b.device.type=="cuda" for b in host.buffers()) and
            all(p.device.type=="cuda" and p.dtype==torch.bfloat16 for p in host.parameters())
            and not getattr(host,"hf_device_map",None),"offloaded or wrong dtype")
    return host,prompts

def arguments(argv):
    ap=argparse.ArgumentParser()
    ap.add_argument("mode",choices=["offline","native"])
    ap.add_argument("--output",type=Path,required=True)
    ap.add_argument("--snapshot",type=Path)
    ap.add_argument("--provisioned-l4-smoke-only",action="store_true")
    opt=ap.parse_args(argv)
    if opt.mode=="native" and not (opt.snapshot and opt.provisioned_l4_smoke_only):
        ap.error("native smoke requires a provisioned, authorized L4 and an isolated pinned local snapshot")
    if opt.mode=="offline" and (opt.snapshot or opt.provisioned_l4_smoke_only):
        ap.error("offline mode cannot accept a checkpoint or native options")
    return opt

def main(argv=None):
    opt=arguments(argv)
    native=opt.mode=="native"
    # Never silently reuse an output or run a native fallback after a failure.
    with opt.output.open("x") as f:
        f.write('{"status":"INITIALIZING"}\n')
    t0=time.monotonic()
    summary=dict(schema="V2J-C-A2-engineering-v1",status="INCOMPLETE",stage_C="NOT_EVALUATED",
                 requested_native=native,real_4b=False,synthetic_ABI=True,checkpoint_bound_frontend=False,
                 project_ref=PINS["project_ref"],lock_sha256=LOCK,
                 seed=SEED,selected_arm=None,phase3a_admitted=False,optimizer_steps=0)
    def save(data=None):
        if data is not None:
            summary["measurements"]=data
        summary["elapsed_s"]=time.monotonic()-t0
        tmp=opt.output.with_name(opt.output.name+".part")
        with tmp.open("x") as f:
            json.dump(summary,f,indent=2,sort_keys=True,allow_nan=False)
            f.write("\n")
        tmp.replace(opt.output)
    try:
        if not native:
            require(torch.version.cuda is None,"CPU-only build required for an offline run")
        summary["software"]=software(native)
        if native:
            summary["hardware"]=hardware()
            summary["model_sha256"]=verify_snapshot(opt.snapshot)
            save()
        else:
            summary["hardware"]=dict(device="cpu",native_bf16_tested=False,gpu_used=False)
        torch.set_num_threads(1)
        torch.manual_seed(SEED)
        if native:
            (host,prompts),summary["load_cost"]=measured(lambda:native_host(opt.snapshot),torch.device("cuda:0"))
            summary.update(real_4b=True,model=PINS["model"],revision=PINS["revision"])
        else:
            from fixture_host import random_host
            host,prompts=random_host(),FIXTURE_PROMPTS
            summary.update(model="random_small_Qwen3_5ForConditionalGeneration",revision=None)
        adapter=Packet().to(next(host.parameters()).device)
        summary.update(model_class=type(host).__name__,params=host.num_parameters(),
                       layer_types=list(host.config.text_config.layer_types))
        a=Audit(host,adapter,prompts)
        s=a.run(save)
        summary["status"]="ENGINEERING_OBSERVATIONS_ONLY"
        summary["threshold_scope"]="local engineering guardrails, not preregistered project C criteria"
        save(s)
        print(json.dumps({k:summary[k] for k in ("status","real_4b","synthetic_ABI","stage_C","params")}))
        return 0 if s["cross_partition_passed"] else 2
    except BaseException as e:
        summary.update(status="INCOMPLETE_STOP",error_type=type(e).__name__)
        save()
        raise

if __name__=="__main__":
    sys.exit(main())

