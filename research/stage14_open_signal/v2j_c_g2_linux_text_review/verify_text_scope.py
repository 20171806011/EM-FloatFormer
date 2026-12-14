"""Independently check scope of B's small CPU receipt, never fetch or run a model."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

PINS={
    "header1.json":"f46b4aa8c303583fedfb3780fd2a3b981300ee9cad9bc624999bac343e799fd7",
    "header2.json":"270d6faae3bc0e1642498e5ef12d222429a666c781022fb891302e42361b9d66",
    "stream.receipt.json":"8ff5cc96de5a17688e2753c858c70ac97791b6bb3d29e00d63dca53f946952b0",
    "qwen.complete.lock.json":"878db28c8d38b9e2fa1489d408ea3e86ba1f9ed8494e65eb4136958d122041b1",
}
REV="851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a"
KEYS=(
    "model.language_model.layers.0.linear_attn.conv1d.weight",
    "model.language_model.layers.0.linear_attn.in_proj_b.weight",
    "model.language_model.layers.3.self_attn.k_proj.weight",
)
INPUT_SHAPES=([1,8192,5],[1,4,2560],[1,4,2560])
OUTPUT_SHAPES=([1,8192,5],[1,4,32],[1,4,1024])
KERNELS=("pinned_transformers.causal_conv1d_fn",
         "pinned_Qwen_leaf.torch.nn.Linear","pinned_Qwen_leaf.torch.nn.Linear")


def need(ok,label):
    if not ok:
        raise ValueError(label)


def h(x):
    return type(x) is str and re.fullmatch("[a-f0-9]{64}",x) is not None


def raw_pins(e1):
    v={}
    for f,s in PINS.items():
        data=(e1/f).read_bytes()
        need(sha256(data).hexdigest()==s,"anchored source or inventory changed")
        v[f]=(json.loads(data),len(data))
    return v


def audit(e1,raw):
    data=raw_pins(e1)
    report=json.loads(raw)
    need(report["revision"]==REV and report["device"]=="cpu"
         and report["stage_C"]=="NOT_EVALUATED"
         and report["loaded_723"] is report["exact_4b_text_forward"] is
             report["actual_vocab_projection"] is False
         and type(report["completed_real_decoder_layers"]) is int and
             report["completed_real_decoder_layers"]==report["real_vision_weights"]==
             report["real_mtp_weights"]==report["training_steps"]==0, "wrong recorded method scope")
    recorded=report["observations"]
    ordered=[r["key"] for r in recorded]
    need(ordered==list(KEYS[:len(recorded)]) and
         len(recorded)==report["completed_real_tensors"]
         and report["status"]==("REAL_OFFICIAL_TENSORS_LEAF_OPERATORS_ONLY"
                                if len(recorded)==3 else "STOPPED"),
         "leaf schedule or completion overclaim")
    lock=data["qwen.complete.lock.json"][0]
    stream=data["stream.receipt.json"][0]
    need(lock["revision"]==stream["revision"]==REV,"anchor revision")
    target={}
    for i in (1,2):
        shard=f"model.safetensors-{i:05d}-of-00002.safetensors"
        header,length=data[f"header{i}.json"]
        header.pop("__metadata__",None)
        archive=stream["shards"][shard]
        need(archive["whole_file_sha256"]==lock["files"][shard]["sha256"],"full shard anchor")
        for key,source in zip(sorted(header),archive["per_key_sha256"],strict=True):
            if key in KEYS:
                r=header[key]
                a,b=r["data_offsets"]
                need(r["dtype"]=="BF16" and key not in target,"leaf source dtype or duplicate")
                target[key]=(shard,a+length+8,b+length+8,source,r["shape"])
    need(set(target)==set(KEYS),"full bounded leaf list")
    net=report["network"]
    need(sum(r["received_bytes"] for r in net)==report["received_with_redirect_bodies"],"HTTP body accounting")
    received_total=sum(r["expected_bytes"] for r in net)
    config=lock["files"]["config.json"]
    potential=config["bytes"]+sum(b-a for _,a,b,_,_ in target.values())
    need(type(report["payload_limit"]) is int and received_total<=report["payload_limit"]<=potential,
         "network payload envelope")
    config_pin=report.get("actual_config_sha256")
    if config_pin is not None:
        need(config_pin==config["sha256"] and any(r["file"]=="config.json" and r["http"]==200 and
              r["start"]==0 and r["end"]==config["bytes"] and r["body_verified_to_transport"] is True
              for r in net),"physical config receipt did not match anchor")
    measured=[]
    for i,obs in enumerate(recorded):
        shard,a,b,src,shape=target[KEYS[i]]
        need(obs["source_sha256"]==obs["deployed_sha256"]==src and obs["raw_bytes"]==b-a
             and obs["offsets"]==[a,b] and obs["source_file"]==shard and obs["weight_shape"]==shape
             and obs["kernel"]==KERNELS[i] and obs["shape_in"]==INPUT_SHAPES[i]
             and obs["shape_out"]==OUTPUT_SHAPES[i]
             and obs["finite"] is obs["text_operator_only"] is True
             and obs["device"]=="cpu" and obs["dtype"]=="bfloat16"
             and h(obs["input"]) and h(obs["output"]), "wrong CPU leaf identity or shape")
        evidence=[r for r in net if r["file"]==shard and (r["start"],r["end"])==(a,b)
                  and r["body_verified_to_transport"] is True]
        need(len(evidence)==1 and evidence[0]["http"]==206 and evidence[0]["curl_exit"]==0
             and evidence[0]["expected_bytes"]==b-a, "matching verified transport not recorded")
        measured.append(dict(text_leaf=KEYS[i],verified_BF16_weight_bytes=b-a,
                             output_shape=OUTPUT_SHAPES[i],kernel=KERNELS[i]))
    return dict(scope="INDEPENDENT_OFFLINE_CHECK_OF_RECORDED_CPU_LEAVES", receipt_sha256=sha256(raw).hexdigest(),
                actual_official_config_verified=config_pin is not None, measured_cpu_leaves=measured,
                completed_decoder_layers=0, actual_full_text_forward=False, ordinary_4B_loaded=False,
                authenticated_physical_rerun_by_this_entry=False,
                independent_additional_network_bytes=0, stage_C="NOT_EVALUATED")


if __name__=="__main__":
    ap=argparse.ArgumentParser(allow_abbrev=False,description=__doc__)
    ap.add_argument("e1",type=Path)
    ap.add_argument("receipt",type=Path)
    opt=ap.parse_args()
    print(json.dumps(audit(opt.e1,opt.receipt.read_bytes()),sort_keys=True,indent=2))
