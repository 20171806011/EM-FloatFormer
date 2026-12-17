"""Verify this particular CPU archive. No Torch, provider or credentials."""
import ast
from collections import Counter
import hashlib
import json
import math
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
from provenance import pinset,require,sha

def dig(x):
    return hashlib.sha256(json.dumps(x,sort_keys=True,separators=(",",":"),allow_nan=False).encode()).hexdigest()

def snapshot(row,n):
    obj=dict(row)
    h=obj.pop("sha256")
    require(h==dig(obj),"record digest")
    c=obj["cache"]
    require(c["sha256"]==dig(dict(cursor=n,tensors=c["tensors"])) and c["cursor"]==n,"cursor")
    require(len(c["tensors"])==64,"slot count")
    for i in range(32):
        for key in (("keys","values") if i%4==3 else ("conv","recurrent")):
            x=c["tensors"][f"{i}.{key}"]
            shape=[1,1,n,16] if i%4==3 else ([1,24,4] if key=="conv" else [1,1,8,8])
            require(x["shape"]==shape and x["cursor"]==n,"geometry")
            require(x["dtype"]==("torch.float32" if key=="recurrent" else "torch.bfloat16"),"dtype")
            require(x["logical_bytes"]==math.prod(shape)*(4 if key=="recurrent" else 2),"payload")
            require(x["unique_bytes"]>=x["logical_bytes"],"shared storage")
    require(c["logical_bytes"]==24*(24*4*2+8*8*4)+8*2*n*16*2,"thin model memory")
    return h

def check(t,isolated=False):
    require(t["real_4b"] is t["gpu_used"] is False and t["stage_C"]=="NOT_EVALUATED","scope")
    require(t["parameters"]==10204976 and t["optimizer_steps"]==0 and t["seed"]==613,
            "random host")
    require(t["RLIMIT_AS"]==[2999984128]*2 and t["visible_zero_slots"]==116,"protocol")
    require(t["paired_sha256"]==sha(ROOT/"paired.py") and t["fixture_sha256"]==sha(ROOT/"fixture.py"),
            "replay code")
    require(len(t["faults"])==len(set(t["faults"]))==9,"fault census")
    if isolated:
        require(t["followup_sha256"]==sha(ROOT/"single16.py"),"follow-up")
        require(t["before"]==t["after_EBQ"] and len(t["before"])==2,"isolated forward freeze")
        require(t["status"] in ("W_ENOMEM_STOP","ISOLATED_W_ONLY"),"follow-up end state")
        if t["status"]=="W_ENOMEM_STOP":
            require(t["gradient"] is None and t["after"] is None and "Error code 12" in t["error"],"second stop")
        else:
            require(t["after"]==t["before"],"isolated post-W freeze")
        return profiles((16,),[t],0,isolated)
    trace=t["trace"]
    require("after" not in trace and "forwards" not in trace and len(trace["before"])==2,"do not close serial stop")
    require(len(trace["baseline_and_control_timing"])==26,"baseline+controls")
    plain=trace["baseline"]["plain"]
    require(len(plain)==4,"pure text")
    for name in ("absent","all_dark"):
        b=trace["baseline"][name]
        require(b["inserted_slots"]==b["encoder_calls"]==0 and
                b["steps"]==[r["sha256"] for r in plain],"bypass")
    for mode in ("power_only","metadata_only","sham"):
        b=trace["controls"][mode]
        require(b["encoder_calls"]==0 and len(set(b["packet_sha256"]))==1 and
                len(set(b["source_sha256"]))==2 and b["logit_cache_mask_position_bytes_identical"] is True,
                "control "+mode)
    pos=trace["controls"]["full"]
    require(len(set(pos["cache_sha256"]))==len(set(pos["packet_sha256"]))==2,"positive")
    return profiles((1,4,8),trace["profiles"],26,False)

def profiles(sizes,entries,calls,isolated):
    rows=[]
    for page,x in zip(sizes,entries,strict=True):
        require(x["pages"]==page and x["forward_prefixes"]==1,"encode")
        p=x["paired"];n=116*page
        require(p["prefill_count"]==11 and p["ownership"]=="EXACT_ON_TESTED_SCHEDULES","schedule")
        snapshot(p["root"],n)
        require(p["boundaries"]>=320 and p["protected_checks"]>=600,"observer coverage")
        require(len(p["trace_hashes"])==13,"path count")
        costs=p["costs"]
        if isolated and x["gradient"] is not None:
            require(costs[-1]==dict(path="W",operation="forward",start=0,end=n+5,cache=False,
                    outer_backward_measurement=True) and x["backward"]["GPU"] is None,"outer W call")
            costs=costs[:-1]
        ops=Counter(cost["operation"] for cost in costs)
        require(ops["clone"]==22 and all(cost["GPU"] is None for cost in costs),"clones/CPU")
        calls+=int(x["gradient"] is not None)+ops["forward"]
        if isolated:require(x["forwards_before_W"]==ops["forward"],"separate 16 forward count")
        g=x["gradient"]
        if g is not None:require(g["params"]==43520 and 0<g["grad_nonzero"]<=43520 and math.isfinite(g["grad_norm"])
                and g["grad_norm"]>0 and g["optimizer_steps"]==g["host_grads"]==g["non_W_packet_grads"]==0
                and g["cache"] is False,"W-only")
        counts=Counter()
        maximum=0.
        for q,length in (("1",5),("2",10)):
            rec=p["references"][q]
            for r,d in zip(rec,(0,1,2,1,2),strict=True):snapshot(r,n+length+d)
            for phase in ("Rprime","S","AB.","BA.","ATB.","N"):
                require(p["trace_hashes"][phase+q]==dig(rec),"branch "+phase)
            for j,a in zip(range(3),p["N"][q],strict=True):
                require(a["end"]==n+length+j and set(a["states"])==set(rec[j]["cache"]["tensors"]),"N layout")
                for mode in ("whole","uncached"):
                    r=a[mode]
                    require(r["inc_sha256"]==rec[j]["logits"] and r["incremental_token"]==rec[j]["token"],
                            "wrong N compare")
                    require(r["margin_certified"]==(r["margin"]>2*r["max_abs"]) and
                            r["same_argmax"]==(r["incremental_token"]==r["reference_token"]),"margin")
                    require((r["first_byte_zero_based"] is None)==(r["inc_sha256"]==r["ref_sha256"]),"byte check")
                require(a["whole"]==a["uncached"],"different independent N oracles")
                r=a["whole"]
                counts["same_argmax"]+=r["same_argmax"]
                counts["certified"]+=r["margin_certified"]
                counts["exact"]+=r["first_byte_zero_based"] is None
                counts["slot_differences"]+=sum(s["first_byte_zero_based"] is not None for s in a["states"].values())
                counts["logit_alarms"]+=int(r["legacy_alarm"])
                counts["state_alarms"]+=sum(z["legacy_alarm"] for z in a["states"].values())
                maximum=max(maximum,r["relative"])
            free=p["N_free"][q]
            require(free["split"]==[rec[i]["token"] for i in (0,3,4)],"split generation")
            diff=next((i for i,v in enumerate(zip(free["split"],free["joint"],free["no_cache"]))
                       if len(set(v))>1),None)
            require(diff==free["first_argmax_difference"] and
                    len(free["joint"])==len(free["no_cache"])==(diff+1 if diff is not None else 3),
                    "free trajectory")
            counts["free_divergences"]+=int(diff is not None)
        rows.append(dict(page=page,scope="ISOLATED" if isolated else "BEFORE_SERIAL_STOP",max_rel=maximum,
                         grad_norm=g["grad_norm"] if g else None,boundaries=p["boundaries"],rechecks=p["protected_checks"],
                         free=p["N_free"],**counts))
    require(isolated or calls==338,"serial checkpoint count")
    return dict(recorded_forwards=calls,profiles=rows)

def read_trace(name):
    import gzip
    return json.loads(gzip.decompress((ROOT/name).read_bytes()))
def result():
    pinset()
    for name,expected in {
        "serial.synthetic.json.gz":"62801ba4451322040da87a03e175ea68be8b06247243c90e0f6f9317700639a2",
        "single16.synthetic.json.gz":"119a60e59609bb632faade00ffdf26e30710b64ade73fd33ce7653b7cfbe9e13",
        "serial.stop.txt":"3b830b49b69ecdfa94a9ef53600683e1fff9ca0c1fcd465f4476023cb8a67330",
        "preflight.json":"5b9adfeb0bea5cdd185c0782ff7f0d8d0c05cbd99ea8eb75a967a41a2213c07a",
        "tokens.json":"af7841ba08f670e9b5298413eb79699162c91905e7a6515330c944eecee9393d",
    }.items():
        require(sha(ROOT/name)==expected,"archive identity: "+name)
    from candidate import controls
    controls()
    for file in ROOT.glob("*.py"):ast.parse(file.read_text())
    base=read_trace("serial.synthetic.json.gz")
    single=read_trace("single16.synthetic.json.gz")
    require(base["trace"]["before"]==single["before"],"different initial weights")
    for key in ("seed","software","paired_sha256","fixture_sha256","prompts","forced","faults"):
        require(base[key]==single[key],"different diagnostic "+key)
    log=(ROOT/"serial.stop.txt").read_text()
    require("19056640 bytes" in log and "Error code 12" in log and "profiles 3 calls 338" in log,"stop record")
    serial=check(base)
    isolated=check(single,True)
    p8=serial["profiles"][-1]
    require(p8["same_argmax"]==p8["certified"]==6 and p8["logit_alarms"]==p8["state_alarms"]==0,"8-page witness")
    require(p8["free"]["1"]==dict(split=[49,77,18],joint=[49,77,22],no_cache=[49,77,22],
            first_argmax_difference=2),"greedy branch witness")
    return dict(scope="CPU_SYNTHETIC_ONLY",stage_C="NOT_EVALUATED",GPU=False,model_parameters=base["parameters"],
                faults=base["faults"],RLIMIT_AS=base["RLIMIT_AS"],serial_status="STOPPED_16_W_FORWARD_ENOMEM",
                serial_final_freeze=None,serial=serial,isolated_status=single["status"],
                isolated_maxrss_KiB=single["maxrss_KiB"],isolated=isolated)
if __name__=="__main__":
    doc=result()
    require(doc==json.loads((ROOT/"summary.json").read_text()),"summary")
    print(json.dumps(doc,sort_keys=True,indent=2))
