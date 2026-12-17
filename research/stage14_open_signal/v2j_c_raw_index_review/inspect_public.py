"""Static CPU review of a *published* inventory. No model, network or allocator.
Default: verify the frozen arithmetic only. --sources: compare public inputs too.
The only model files opened are the nine non-weight files pinned by the parent.
"""
import argparse, ast, hashlib, json, re
from collections import Counter
from pathlib import Path

ROOT=Path(__file__).resolve().parent
REV="851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a"
MODEL="Qwen/Qwen3.5-4B"
AGGREGATE={"parameters":{"BF16":4659861248,"F32":3840},"total":4659865088}
PAYLOAD=9319737856
SHARDS=(5329398688,3990429408)
TF_HASH="49bd692e1af4fe3c8e8824b6561ffa37c222d7bf31973e7a9cc4307b9980442b"
QWEN_PY="c4d847b7e809ed2a49611e5afcea8bd0db39de597b67b57ce9753fb65f550de2"
LOAD_PY="13cfe87b11350fd7f7397130ab72246513ed95615db04086dc2ae9807636e9e4"
PINS="878db28c8d38b9e2fa1489d408ea3e86ba1f9ed8494e65eb4136958d122041b1"
TOKENS="af7841ba08f670e9b5298413eb79699162c91905e7a6515330c944eecee9393d"
WHEELS="159d04a17ea97f090011c4db5e7291ed58c8d9d46fd7a508ee3cd3b980ea4e6f"
CONFIG="d7f9ba0ac35765754232776356555c59f131b2cc18b066f75c7bfed2c5a4082d"
RULE=r"^mtp.*"


def need(cond,text):
    if not cond:
        raise ValueError(text)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def checked(path,digest):
    need(path.is_file() and not path.is_symlink(),"regular public file required: "+path.name)
    b=path.read_bytes()
    need(sha(b)==digest,"file mismatch: "+path.name)
    return b


def lines(rows):
    return sha(b"".join(k.encode()+b"\0"+bytes.fromhex(v) for k,v in sorted(rows.items())))


def key_digest(names):
    return sha(("\n".join(sorted(names))+"\n").encode())


def names():
    # Independent name grammar; not tensor headers or evidence of parameter load.
    common={"input_layernorm.weight","post_attention_layernorm.weight",
            "mlp.down_proj.weight","mlp.gate_proj.weight","mlp.up_proj.weight"}
    kv={"self_attn."+s+".weight" for s in ("k_norm","q_norm","q_proj","k_proj","v_proj","o_proj")}
    delta={"linear_attn."+s for s in ("A_log","dt_bias","conv1d.weight","norm.weight",
           "in_proj_a.weight","in_proj_b.weight","in_proj_qkv.weight","in_proj_z.weight","out_proj.weight")}
    text={"model.language_model.embed_tokens.weight","model.language_model.norm.weight"}
    for i in range(32):
        text.update(f"model.language_model.layers.{i}."+s for s in common|(kv if i%4==3 else delta))
    vision={"model.visual.pos_embed.weight"}
    def pair(s):
        for k in ("bias","weight"):vision.add("model.visual."+s+"."+k)
    for s in ("merger.linear_fc1","merger.linear_fc2","merger.norm","patch_embed.proj"):pair(s)
    for i in range(24):
        for s in ("attn.proj","attn.qkv","mlp.linear_fc1","mlp.linear_fc2","norm1","norm2"):
            pair(f"blocks.{i}."+s)
    mtp={"mtp.layers.0."+s for s in common|kv}
    mtp.update("mtp."+s+".weight" for s in ("fc","norm","pre_fc_norm_embedding","pre_fc_norm_hidden"))
    need((len(text),len(vision),len(mtp))==(426,297,15),"section sizes")
    need(key_digest(mtp)=="fa921b4ef5962df86c078b5d60ae862c58afddb819fe919876350a2297a47ef0","MTP inventory")
    need(key_digest(text|vision|mtp)=="ab39b40a3c83c1c80dfd606d7585f35956e036d1994a01460fcb02e58026868b","full index names")
    return text,vision,mtp


def witness():
    text,vision,mtp=names()
    keys=text|vision|mtp
    excluded={k for k in keys if re.search(RULE,k)}
    need(excluded==mtp,"ignore filter")
    # Illustrative regression: an exact-name guard notices a swap; the prefix filter does not.
    changed=(keys-{"mtp.fc.weight"})|{"mtp_not_in_index.weight"}
    keep=lambda ks:{k for k in ks if not re.search(RULE,k)}
    need(keep(changed)==keep(keys) and changed!=keys and len(changed)==len(keys),"contrast")
    p=AGGREGATE["parameters"]
    need(p["BF16"]+p["F32"]==AGGREGATE["total"] and
         2*p["BF16"]+4*p["F32"]==PAYLOAD,"dtype arithmetic")
    # Two of the many arithmetic possibilities: each of 24 linear blocks has
    # a 128-vector gate norm, and A_log and dt_bias are interchangeable in SIZE ONLY.
    groups={"norm.weight":128,"A_log":32,"dt_bias":32}
    for pat in groups:
        need(sum(k.endswith(".linear_attn."+pat) for k in text)==24,"shape class count")
    need(24*(groups["norm.weight"]+groups["A_log"])==24*(groups["norm.weight"]+groups["dt_bias"])==p["F32"],
         "non-identifiability by counts")
    core=24*(8192*4*2+32*128*128*4)
    slope=8*2*4*256*2
    profile={}
    for k in (1,4,8,16):
        n=116*k
        profile[k]=dict(prefix=n,logical_root_B=core+slope*n,
             A_cursors=[n+5,n+6,n+7],B_cursors=[n+10,n+11,n+12])
    return dict(verdict="NO_LAUNCH",stage_C="NOT_EVALUATED",status="STATIC_PUBLIC_ONLY",
        model=MODEL,revision=REV,metadata=AGGREGATE,raw_index_entries=len(keys),
        text=len(text),vision=len(vision),mtp_names=sorted(mtp),index_name_sha256=key_digest(keys),
        mtp_ignore_pattern=RULE,after_filter_sha256=key_digest(keep(keys)),
        name_mutation_visible_after_ignore=False,payload_B=PAYLOAD,
        all_BF16_hypothesis_short_B=PAYLOAD-2*AGGREGATE["total"],
        expected_shard_file_B=sum(SHARDS),non_payload_difference_B=sum(SHARDS)-PAYLOAD,
        count_only_ambiguity_profiles_on_24_layers=2**24,logical_schedule=profile,
        parameter_loading_verified=False,real_Qwen_forward=False,runtime_allocated=False,
        rate_measured=None,review_CU=0)


def sources(config,meta,tf,paired):
    p=json.loads(checked(paired/"qwen.complete.lock.json",PINS))
    t=json.loads(checked(paired/"tokens.json",TOKENS))
    wheels=json.loads(checked(paired/"wheels.candidate.json",WHEELS))["wheels"]
    need((len(wheels),sum(len(v["active_requirements"]) for v in wheels.values()))==(60,86),"candidate graph")
    need([len(row) for row in t["ids"]]==[4,5,10,1,1] and t["ids"][-2:]==[[799],[1330]],"token plan")
    need((p["revision"],p["model"],p["transformers_py_sha256"])==(REV,MODEL,TF_HASH),"pins")
    # API envelope fields such as downloads change. Compare the actual pinned facts.
    hf=json.loads(meta.read_bytes())
    need((hf["id"],hf["sha"],hf["safetensors"])==(MODEL,REV,AGGREGATE),"metadata fields")
    files=p["files"]
    raw=[k for k in sorted(files) if k.endswith(".safetensors")]
    need(tuple(files[k]["bytes"] for k in raw)==SHARDS,"LFS sizes")
    seen={}
    for k in set(files)-set(raw):
        data=checked(config/k,files[k]["sha256"])
        need(len(data)==files[k]["bytes"],"public length")
        seen[k]=sha(data)
    need(len(seen)==9 and lines(seen)==CONFIG,"public config")
    config_doc=json.loads((config/"config.json").read_bytes())
    c=config_doc["text_config"]
    need(config_doc["architectures"]==["Qwen3_5ForConditionalGeneration"] and c["tie_word_embeddings"]
         and c["layer_types"]==(["linear_attention"]*3+["full_attention"])*8,"layout")
    need(tuple(c[k] for k in ("num_key_value_heads","head_dim","linear_num_key_heads",
         "linear_key_head_dim","linear_num_value_heads","linear_value_head_dim","linear_conv_kernel_dim"))
         ==(4,256,16,128,32,128,4),"state geometry")
    idx=json.loads((config/"model.safetensors.index.json").read_bytes())
    weight=idx["weight_map"]
    need(idx["metadata"]["total_size"]==PAYLOAD and set(weight)==set.union(*names()),"exact raw index")
    need(Counter(weight.values())==Counter(dict(zip(raw,(87,651)))),"shard membership")
    for k,f in weight.items():
        if k.endswith((".linear_attn.A_log",".linear_attn.dt_bias",".linear_attn.norm.weight")):
            need(f==raw[1],"same shard")
    need(lines({f.relative_to(tf).as_posix():sha(f.read_bytes()) for f in tf.rglob("*.py")})==TF_HASH,
         "Transformers .py tree")
    src=checked(tf/"models/qwen3_5/modeling_qwen3_5.py",QWEN_PY).decode()
    load=checked(tf/"modeling_utils.py",LOAD_PY).decode()
    cl={x.name:x for x in ast.parse(src).body if isinstance(x,ast.ClassDef)}
    def fields(cls):
        return {k.id:v.value for v in cl[cls].body if isinstance(v,ast.Assign)
                for k in v.targets if isinstance(k,ast.Name)}
    attr="_keys_to_ignore_on_load_unexpected"
    parent="Qwen3_5PreTrainedModel"
    final="Qwen3_5ForConditionalGeneration"
    need(ast.literal_eval(fields(parent)[attr])==[RULE] and attr not in fields(final)
         and cl[final].bases[0].id==parent,"inherited ignore")
    need(ast.literal_eval(fields(final)["_tied_weights_keys"])==
         {"lm_head.weight":"model.language_model.embed_tokens.weight"},"tied projection")
    need(load.index("loading_info = cls._finalize_model_loading(model, load_config, loading_info)") <
         load.index("return model, loading_info.to_dict()") and
         "model._adjust_missing_and_unexpected_keys(loading_info)" in load and
         "if ignore_unexpected_regex.search(key) is None" in load,"cleanup present")


if __name__=="__main__":
    arg=argparse.ArgumentParser(description=__doc__)
    arg.add_argument("--sources",type=Path,nargs=4,metavar=("PUBLIC_CONFIG","HF_METADATA","TRANSFORMERS_SRC","PAIRED_DIR"))
    opt=arg.parse_args()
    if opt.sources:sources(*opt.sources)
    print(json.dumps(witness(),sort_keys=True,indent=2))

