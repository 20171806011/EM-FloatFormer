"""Only config and DynamicCache API. No from_pretrained or model construction."""
import os,sys,copy,json,hashlib,resource,inspect
from pathlib import Path
os.environ.update(CUDA_VISIBLE_DEVICES="",HF_HUB_OFFLINE="1",HF_HUB_DISABLE_TELEMETRY="1",
                  HF_HUB_DISABLE_IMPLICIT_TOKEN="1",OMP_NUM_THREADS="1",MKL_NUM_THREADS="1",OPENBLAS_NUM_THREADS="1")
sys.dont_write_bytecode=True
from layout import geometry,costs,load,expect,file_sha,HERE,FROZEN
raw,pins=load()
expect(len(sys.argv)==3,"python -B probe.py PREVIOUS_RELEASE NEW_OUTPUT.json")
base=Path(sys.argv[1]).resolve()
out=Path(sys.argv[2])
expect(not out.exists(),"new output file required")
expect(file_sha(base/"SHA256SUMS")=="0ec122c097e76579e440e96c2f24a2452d50d11e56c85dc317fc67d39fb8ca30","old seal")
for line in (base/"SHA256SUMS").read_text().splitlines():
    sha,rel=line.split("  ",1)
    expect(file_sha(base/rel)==sha,"old payload "+rel)
expect(file_sha(base/"cache_audit.py")==pins["cache_source_sha256"],"old guard")
import torch,transformers
from transformers import Qwen3_5TextConfig
from transformers.cache_utils import DynamicCache
from strict_schema import inspect_cache
expect(str(torch.__version__)=="2.14.1+cpu" and torch.version.cuda is None and
       transformers.__version__=="5.24.0","offline CPU only")
torch.set_num_threads(1)
cache_hash=file_sha(Path(inspect.getfile(DynamicCache)))
config_hash=file_sha(Path(inspect.getfile(Qwen3_5TextConfig)))
expect(cache_hash=="29651e0d89cc34d1af4b7d5d7f2c5dd81b584c8c5336f15652218640ea8465e5","Transformers cache source")
expect(config_hash=="8124bf8c60552159339ea35d6f1e5ca46743473e83bd68a4311684c9e4f68178","Transformers config source")
# Import only the old snapshot helper; no Packet or model instances are built.
sys.path.insert(0,str(base))
from cache_audit import view
cfg=Qwen3_5TextConfig.from_dict(raw)
g=geometry(raw)
meta=torch.device("meta")
cpu=torch.device("cpu")
expect(cfg.layer_types==raw["layer_types"] and cfg.hidden_size==2560,"text architecture")

def populate(cache,cfg,T,device):
    # Meta tensors hold no actual payload. Refuse any attempt to allocate a 4B-scale CPU cache.
    expect(device==meta or (device==cpu and T==4 and cfg.head_dim==1 and
           cfg.linear_key_head_dim==cfg.linear_value_head_dim==cfg.linear_num_key_heads==
           cfg.linear_num_value_heads==cfg.num_key_value_heads==1),"forbidden shape allocation")
    def z(*shape,dtype=torch.bfloat16):
        return torch.ones(shape,dtype=dtype,device=device)
    for i,kind in enumerate(cfg.layer_types):
        if kind=="full_attention":
            shape=(1,cfg.num_key_value_heads,T,cfg.head_dim)
            cache.update(z(*shape),z(*shape),i)
        else:
            channels=2*cfg.linear_num_key_heads*cfg.linear_key_head_dim+cfg.linear_num_value_heads*cfg.linear_value_head_dim
            cache.update_conv_state(z(1,channels,T),i,conv_kernel_size=cfg.linear_conv_kernel_dim)
            cache.update_recurrent_state(z(1,cfg.linear_num_value_heads,cfg.linear_key_head_dim,
                                          cfg.linear_value_head_dim,dtype=torch.float32),i)
    return cache

def census(c,T):
    xs=inspect_cache(c,cfg,T,meta)
    layers=[]
    groups={"keys":0,"values":0,"conv":0,"recurrent":0}
    for i,ly in enumerate(c.layers):
        try:cur=c.get_seq_length(i)
        except ValueError:cur=None
        source="own_K" if i in g["full"] else ("fallback_to_first_KV" if i==0 else "none")
        expect(cur==(T if source!="none" else None),"cursor semantics")
        items={}
        for path,v in xs.items():
            j,k=path.split(".")
            if int(j)!=i:continue
            expect(v.is_meta and not v.requires_grad,"not meta")
            groups[k]+=v.numel()*v.element_size()
            items[k]=dict(shape=list(v.shape),dtype=str(v.dtype),logical_bytes=v.numel()*v.element_size())
        layers.append(dict(index=i,kind=cfg.layer_types[i],cache_cls=type(ly).__name__,cursor_api=cur,
                           cursor_source=source,states=items))
    return dict(cursor=c.get_seq_length(),logical_bytes=sum(groups.values()),groups=groups,layers=layers)

def reject(fn):
    try:fn()
    except (ValueError,RuntimeError) as e:return {"rejected":True,"reason":str(e)}
    return {"rejected":False,"reason":None}

def faults():
    small=copy.deepcopy(cfg)
    small.num_key_value_heads=small.head_dim=small.linear_num_key_heads=small.linear_num_value_heads=1
    small.linear_key_head_dim=small.linear_value_head_dim=1
    c=populate(DynamicCache(config=small),small,4,cpu)
    def old(x):return view(x,small,4,cpu)
    def new(x):return inspect_cache(x,small,4,cpu)
    expected=old(c)
    clean_new=new(c)
    expect(len(clean_new)==len(expected["tensors"])==64,"not a clean calibration")
    kv=copy.deepcopy(c)
    for name in ("keys","values"):
        setattr(kv.layers[31],name,getattr(kv.layers[31],name)[:,:,:3,:])
    badkv=dict(default_cursor=kv.get_seq_length(),own_cursor31=kv.get_seq_length(31),
               old=reject(lambda:old(kv)),new=reject(lambda:new(kv)))
    ext=copy.deepcopy(c)
    ext.layers[30].shadow_state=torch.ones(1,dtype=torch.float32)
    before=old(ext)["sha256"]
    ext.layers[30].shadow_state.fill_(2.)
    after=old(ext)["sha256"]
    unknown=dict(injected_not_official=True,clean_digest=expected["sha256"],added_digest=before,
                 changed_digest=after,old_digest_unchanged=expected["sha256"]==before==after,
                 new=reject(lambda:new(ext)))
    return dict(cpu_tiny_payload_bytes=expected["logical_bytes"],known_layer_count=len(c.layers),
                kv31_truncated=badkv,unknown_tensor30=unknown)

def run():
    profiles=[]
    for p in pins["pages"]:
        v=costs(raw,p)
        T=v["T"]
        c=populate(DynamicCache(config=cfg),cfg,T,meta)
        row=census(c,T)
        expect(row["logical_bytes"]==v["root_bytes"] and row["groups"]["keys"]+row["groups"]["values"]==v["kv_bytes"]
              and row["groups"]["recurrent"]==v["recurrent_bytes"] and row["groups"]["conv"]==v["conv_bytes"],
              "geometry != abstract cache")
        # Additional one-position check of actual DynamicCache API, not a host/decode pass.
        plus=census(populate(c,cfg,1,meta),T+1)
        expect(plus["logical_bytes"]-row["logical_bytes"]==g["K"],"unexpected extra position cost")
        profiles.append(dict(geometry=v,meta=row,one_more_position=dict(cursor=plus["cursor"],
            logical_bytes=plus["logical_bytes"],groups=plus["groups"])))
    f=faults()
    k=f["kv31_truncated"];u=f["unknown_tensor30"]
    return dict(scope="CPU shape metadata and tiny fault injection only",real_4b=False,model_constructed=False,
                checkpoint_io=False,cuda_used=False,gpu_peak_bytes=None,prereg_sha256=FROZEN,
                config_sha256=pins["config_sha256"],cache_source_sha256=cache_hash,
                config_class_sha256=config_hash,geometry=g,profiles=profiles,faults=f,
                max_cpu_rss_linux_KiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
                hypotheses={"H1":g["K"]==32768 and g["F"]==51904512 and g["full"]==list(range(3,32,4))
                            and len(g["linear"])==24 and all(sum(len(x["states"]) for x in r["meta"]["layers"])==64
                                                           for r in profiles),
                            "H2":k["default_cursor"]==4 and k["own_cursor31"]==3 and k["old"]["rejected"]
                            and k["new"]["rejected"] and u["old_digest_unchanged"] and u["new"]["rejected"]})
if __name__=="__main__":
    result=run()
    with out.open("x") as f:
        json.dump(result,f,indent=2,sort_keys=True,allow_nan=False)
        f.write("\n")
    print(result["hypotheses"],result["geometry"],result["faults"],result["max_cpu_rss_linux_KiB"])

