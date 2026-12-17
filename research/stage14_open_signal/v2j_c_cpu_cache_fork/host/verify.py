"""Standard-library, read-only verification of the CPU fixture evidence."""
import hashlib,json,math,sys
from pathlib import Path

def check(x,key):
    if not x: raise ValueError(key)

def load(name):
    return json.loads(Path(name).read_text())

def digest(v):
    return hashlib.sha256(json.dumps(v,sort_keys=True,separators=(",",":"),allow_nan=False).encode()).hexdigest()

def sig(row,n):
    state=row["cache"]
    check(state["cursor"]==n and state["logical_bytes"]==4608+128*n,"cache shape")
    check(len(state["tensors"])==8,"hybrid state count")
    for i in range(4):
        for k in (("keys","values") if i==3 else ("conv","recurrent")):
            t=state["tensors"][f"{i}.{k}"]
            check(t["cursor"]==n and len(t["sha256"])==64,"layer cursor or hash")
    check(digest(dict(cursor=n,tensors=state["tensors"]))==state["sha256"],"cache checksum")
    check(digest({k:v for k,v in row.items() if k not in ("sha256","input")})==row["sha256"],"trace checksum")

def verify(cpu,diag):
    check(cpu["real_4b"] is False and cpu["synthetic_ABI"] is True and not cpu["checkpoint_bound_frontend"]
          and cpu["stage_C"]=="NOT_EVALUATED" and cpu["params"]==3608464,"scope")
    check(cpu["status"]=="ENGINEERING_OBSERVATIONS_ONLY" and cpu["optimizer_steps"]==0,"status")
    check(cpu["hardware"]["gpu_used"] is False and cpu["model_class"]=="Qwen3_5ForConditionalGeneration","host")
    check(cpu["layer_types"]==["linear_attention"]*3+["full_attention"],"layout")
    check(cpu["lock_sha256"]=="4633b6970e981e4a05767ca69fceeb784a907d85e3e75af5cb709a1041bf9945","snapshot lock")
    m=cpu["measurements"]
    check(m["host_and_packet_before"]==m["host_and_packet_after"] and m["forward_calls"]==106,"state drift")
    clean=m["clean"]
    for i,row in enumerate(clean["plain"]):sig(row,i+4)
    for key in ("absent","all_dark"):
        z=clean[key]
        check(z["steps"]==[r["sha256"] for r in clean["plain"]] and z["inserted_slots"]==z["encoder_calls"]==0,
              "not clean bypass")
    for name in ("power_only","metadata_only","sham"):
        z=m["controls"][name]
        check(len(set(z["source_sha256"]))==2 and len(set(z["packet_sha256"]))==1 and
            z["encoder_calls"]==0 and z["logit_cache_mask_position_bytes_identical"],"cut")
        for i,row in enumerate(z["trace"]):sig(row,120+i)
    check(len(set(m["controls"]["full"]["cache_sha256"]))==2,"ignored packet")
    check([p["pages"] for p in m["profiles"]]==[1,4,8,16],"counts")
    records=[]
    for p in m["profiles"]:
        n=p["pages"]*116
        g=p["backward"]
        check(p["encode_once"] and g["params"]==43520 and math.isfinite(g["grad_norm"]) and g["grad_norm"]>0
              and g["host_grads"]==g["non_W_packet_grads"]==g["optimizer_steps"]==0,"backward")
        eb=p["ebq"]
        check(eb["root_prefill_count"]==1 and eb["order"]==[1,2,2,1] and eb["interleaved_plain"],"EBQ")
        sig(eb["root"],n)
        for k in ("1","2"):
            branch=eb["paths"][k]
            check(branch["reverse_order_equal"],"repeat")
            for i,step in enumerate(("question","decode")):
                sig(branch[step],n+len(m["prompts"][int(k)])+i)
                r=branch["recomputed"][i]
                check(len(r["states"]["tensors"])==8,"state replay")
                y=r["full_replay"]
                check(y["inc_sha256"]==branch[step]["logits"] and y["ref_sha256"]==r["no_cache_replay"]["ref_sha256"],
                      "oracle")
                check(y["same_argmax"]==(y["reference_token"]==y["incremental_token"]),"argmax")
                records.append(y)
    z=m["profiles"][0]["ebq"]["paths"]["2"]["recomputed"][0]["full_replay"]
    check(not diag["real_4b"] and diag["post_hoc"] and diag["stage_C"]=="NOT_EVALUATED","diagnostic scope")
    check(diag["prefix_sha256"]==m["profiles"][0]["packet_sha256"],"matched prefix")
    check(z["inc_sha256"]==diag["bf16"]["split_logits_sha256"] and z["ref_sha256"]==diag["bf16"]["ref_logits_sha256"],
          "diagnostic and main trace not matched")
    for name in ("bf16","fp32_upcast"):
        for control in ("same_split_clone_vs_fresh_unshared","same_split_ids_vs_embeds","same_split_two_clones",
                        "same_full_repeat","full_allocated_vs_cacheless"):
            check(diag[name]["trials"][control]["first_unequal"] is None,"diagnostic controls")
    interventions=diag["bf16"]["first_layer_counterfactuals"]
    return dict(real_4b=False,stage_C="NOT_EVALUATED",count=len(records),
           logit_bytes_equal=sum(v["ref_sha256"]==v["inc_sha256"] for v in records),
           same_argmax=sum(v["same_argmax"] for v in records),
           strict_margin_certificate=sum(v["margin_certified"] for v in records),
           max_logit_relative_l2=max(v["relative"] for v in records),
           one_page_q2_fp32_relative_l2=diag["fp32_upcast"]["trials"]["suffix_full_vs_split"]["rows"]["logits"]["rel_l2"],
           interventions={k:v["rows"]["logits"]["rel_l2"] for k,v in interventions.items()})

if __name__=="__main__":
    a,b=sys.argv[1:] or ["cpu.json","partition.json"]
    print(json.dumps(verify(load(a),load(b)),indent=2))

