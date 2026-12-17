"""Read-only stdlib cross-check. No transformers import, model or checkpoint."""
import json,math
from layout import HERE,load,file_sha,expect,costs,FROZEN
cfg,pins=load()
obs=json.loads((HERE/"observations.json").read_text())
expect(file_sha(HERE/"observations.json")=="b8bb683775298ec784b6f7b1438426fe2a64f1863fab0b08f8ce4933d2c8a2c5","observations")
expect(obs["prereg_sha256"]==FROZEN and obs["config_sha256"]==pins["config_sha256"],"experiment inputs")
expect(not any(obs[k] for k in ("real_4b","model_constructed","checkpoint_io","cuda_used"))
       and obs["gpu_peak_bytes"] is None,"scope")
expect(len(cfg["layer_types"])==32 and cfg["layer_types"]==(["linear_attention"]*3+["full_attention"])*8,
       "official ordering")
F=51904512
K=32768
M=1048576
data=[]
for p,item in zip((1,4,8,16),obs["profiles"],strict=True):
    t=p*116
    row=item["meta"]
    expect(item["geometry"]==costs(cfg,p) and row["cursor"]==t,"fixture")
    seen={"keys":0,"values":0,"conv":0,"recurrent":0}
    for i,layer in zip(range(32),row["layers"],strict=True):
        full=(i%4==3)
        expect(layer["index"]==i and layer["kind"]==cfg["layer_types"][i],"ordered table")
        expect(layer["cursor_api"]==(t if full or i==0 else None),"cursor API")
        want_source="own_K" if full else ("fallback_to_first_KV" if i==0 else "none")
        expect(layer["cursor_source"]==want_source,"cursor source")
        shapes=({"keys":[1,4,t,256],"values":[1,4,t,256]} if full else
                {"conv":[1,8192,4],"recurrent":[1,32,128,128]})
        expect(set(layer["states"])==set(shapes),"slot coverage")
        for name,x in layer["states"].items():
            expect(x["shape"]==shapes[name],"geometry")
            expect(x["dtype"]==("torch.float32" if name=="recurrent" else "torch.bfloat16"),"dtype")
            n=math.prod(x["shape"])*(4 if name=="recurrent" else 2)
            expect(n==x["logical_bytes"],"tensor arithmetic")
            seen[name]+=n
    expect(seen==row["groups"] and sum(seen.values())==row["logical_bytes"]==F+K*t,"aggregate")
    nxt=item["one_more_position"]
    expect(nxt["cursor"]==t+1 and nxt["logical_bytes"]==row["logical_bytes"]+K,"increment")
    expect(all(nxt["groups"][k]-seen[k]==(16384 if k in ("keys","values") else 0) for k in seen),
           "increment split")
    # A simple integer identity including shared special tokens and uneven ingested suffixes.
    x=costs(cfg,p,prior_shared_text=3,appended=(5,7))
    expect(x["root_plus_exclusive_branches_bytes"]==3*(F+K*(t+3))+12*K,"exclusive")
    expect(x["ideal_shared_immutable_KV_private_linear_bytes"]==3*F+K*(t+3+12),"shared")
    data.append({"pages":p,"expected_MiB":(F+K*t)/M,
                 "hypothetical_2_to_4_byte_components_MiB":[25.5+t/32,51+t/16]})
k=obs["faults"]["kv31_truncated"]
u=obs["faults"]["unknown_tensor30"]
expect(k["default_cursor"]==4 and k["own_cursor31"]==3 and k["old"]["rejected"] and k["new"]["rejected"],
       "layer-31 truncation")
expect(u["injected_not_official"] and u["new"]["rejected"] and
       u["clean_digest"]==u["added_digest"]==u["changed_digest"],"extra tensor visibility")
expect(obs["hypotheses"]=={"H1":True,"H2":True},"claims")
print(json.dumps(dict(structural_only=True,official_architecture_cache_slots=64,model_forward_calls=0,
                      gpu_peak_bytes=None,profiles=data),indent=2))

