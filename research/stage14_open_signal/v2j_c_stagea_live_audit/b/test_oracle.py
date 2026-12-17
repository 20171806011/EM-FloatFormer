#!/usr/bin/env python3
"""Offline stdlib checks: stand-alone shape and boundary fixtures, no host."""
from copy import deepcopy
from hashlib import sha256
import json
import math
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import oracle as o

ZERO = "0"*64
ONE = "1"*64


def toy_clock(n,start):
    """Metadata-only. Construct independently from the 8 + 24 layout formula."""
    slots = {}
    for i in range(32):
        group = [("keys",[1,4,n,256]),("values",[1,4,n,256])] if (i+1)%4==0 else [
            ("conv",[1,8192,4]),("recurrent",[1,32,128,128])]
        for role,shape in group:
            rec = role == "recurrent"
            size = math.prod(shape)*(4 if rec else 2)
            slots[f"{i}.{role}"] = dict(shape=shape,stride=[math.prod(shape[j+1:]) for j in range(len(shape))],
                sha256=ONE,logical_bytes=size,storage_bytes=size,
                dtype="torch.float32" if rec else "torch.bfloat16",
                cursor_source="own_kv_length" if role in ("keys","values") else "global_only")
    return dict(start=start,cursor=n,mask_sha256=o.ints([1]*n),position_sha256=o.ints(range(start,n)),
                input_sha256=ZERO,logits_sha256=ONE,token=248319,slots=slots,cache_sha256=o.digest(slots))


def reject(fn,tag,labels):
    try:
        fn()
    except (ValueError,KeyError,TypeError,IndexError):
        labels.append(tag)
        return
    raise AssertionError("missed: "+tag)


def basic():
    labels = []
    roots = {}
    checked = 0
    for p in (1,4,8,16):
        n = 116*p
        for k in (0,5,6,7,10,11,12):
            start = 0 if not k else n if k in (5,10) else n+k-1
            rec = toy_clock(n+k,start)
            size = o.clock(rec,start,n+k,ZERO)
            o.must(size == 51904512+32768*(n+k) and len(rec["slots"])==64, "bytes")
            if not k:
                roots[str(p)] = size
            checked += 1
    for label,key,value in (("bool_token","token",True),("oob_token","token",248320),
                            ("wrong_cursor","cursor",122),("shared_position_bug","position_sha256",ZERO),
                            ("shared_mask_bug","mask_sha256",ONE),("wrong_input","input_sha256",ONE),
                            ("extra_clock","unknown",True)):
        m = toy_clock(121,116)
        m[key] = value
        reject(lambda:o.clock(m,116,121,ZERO),label,labels)
    for label,slot,key,val in (
        ("late_K_cursor","31.keys","shape",[1,4,120,256]),
        ("late_V_dtype","31.values","dtype","torch.float32"),
        ("early_conv","0.conv","dtype","torch.float32"),
        ("DeltaNet_lossy","30.recurrent","dtype","torch.bfloat16"),
        ("fake_local_DeltaNet_cursor","10.conv","cursor_source","own_kv_length"),
        ("overlap","3.keys","stride",[1,1,1,1]),
        ("storage_extent","15.keys","stride",[9999999,9999999,256,1]),
        ("bool_dimension","0.conv","shape",[True,8192,4]),
        ("bad_commitment","9.conv","sha256","not-a-digest"),
        ("missing_layer","27.values",None,None)):
        m = toy_clock(121,116)
        if key is None:
            del m["slots"][slot]
        else:
            m["slots"][slot][key] = val
        m["cache_sha256"] = o.digest(m["slots"])
        reject(lambda:o.clock(m,116,121,ZERO),label,labels)
    for raw in ('{"a":1,"a":2}','{"r":1e999}','[NaN]','[-Infinity]'):
        reject(lambda:o.read_json(raw),"json_"+str(len(labels)),labels)
    for name,sm in (("NVIDIA A100-SXM4-80GB",[8,0]),("NVIDIA H100 80GB HBM3",[9,0]),("NVIDIA L4",[8,9])):
        family = name.split()[1][:4]
        total = 22 if family=="L4" else 80
        data = dict(card=name,compute_capability=sm,total=total*2**30,free_before_load=19*2**30,
                    native_bf16=True,versions=o.VERSIONS,transformers_sha256=o.TRANSFORMERS_SHA)
        o.must(o._platform(data,family)==family,"card")
        reject(lambda:o._platform(data,"A100" if family != "A100" else "H100"),family+"_pooling",labels)
        reject(lambda:o._platform(dict(data,compute_capability=[7,5]),family),family+"_SM",labels)
        reject(lambda:o._platform(dict(data,native_bf16=False),family),family+"_bf16",labels)
    for name in ("NVIDIA L40S","NVIDIA H100 MIG","NVIDIA A100 or NVIDIA L4","T4","H100_SIM"):
        reject(lambda:o._platform(dict(data,card=name),None),"card_"+name,labels)
    reject(lambda:o._platform(dict(data,free_before_load=17*2**30),"L4"),"L4_minimum",labels)
    # Unit tests of comparator inequalities; tuples are abstract predicates,
    # not fabricated tensors, frames or measured logits.
    alarm = dict(first_byte=63,exact=False,ref_rms=1.,relative_l2=1/16,cosine=.998,
                 max_abs=1.,peak_over_ref_rms=1.,diagnostic_pass=True)
    o.must(o._metric(alarm,64,ZERO,ref_sha=ONE),"state equality")
    for key,val in (("relative_l2",math.nextafter(1/16,1)), ("cosine",math.nextafter(.998,0)),
                    ("first_byte",64), ("first_byte",True), ("max_abs",float("nan"))):
        reject(lambda:o._metric(dict(alarm,**{key:val}),64,ZERO,ref_sha=ONE),
               "state_"+key+"_"+str(len(labels)),labels)
    signed = dict(alarm,first_byte=1,ref_rms=0.,peak_over_ref_rms=None,relative_l2=None,
                  cosine=None,max_abs=0.)
    o.must(o._metric(signed,2,ZERO,ref_sha=ONE),"signed zero not byte-exact")
    reject(lambda:o._metric(signed,2,ZERO,ref_sha=ZERO),"equal_hash_wrong_drift",labels)
    floor = 2**-16
    o.must(o._metric(dict(signed,max_abs=floor),2,ZERO,ref_sha=ONE),"floor equality")
    reject(lambda:o._metric(dict(signed,max_abs=math.nextafter(floor,1)),2,ZERO,ref_sha=ONE),
           "above_floor",labels)
    reject(lambda:o._metric(dict(alarm,ref_rms=floor,max_abs=floor/4,peak_over_ref_rms=.25,
                                 relative_l2=.1),64,ZERO,ref_sha=ONE),"exact_floor_uses_relative",labels)
    lg = dict(alarm,relative_l2=1/32,cosine=.999,max_abs=.5,peak_over_ref_rms=.5,margin=1.,
              split_tied=False,reference_tied=False,same_argmax=True,split_token=1,reference_token=1,
              split_sha256=ZERO,reference_sha256=ONE,strict_margin=False)
    o.must(o._metric(lg,64,ZERO,split_token=1),"logit equality")
    for key,val in (("relative_l2",math.nextafter(1/32,1)), ("cosine",math.nextafter(.999,0)),
                    ("strict_margin",True),("split_token",2),("reference_tied",True)):
        reject(lambda:o._metric(dict(lg,**{key:val}),64,ZERO,split_token=1),
               "logit_"+key,labels)
    include = json.loads((HERE/"expected_ledger.json").read_bytes())
    o.must(include["ledger_sha256"] == o.LEDGER_SHA and include["scope"]=="EXPECTED_ONLY_NOT_LOADED",
           "ledger pin")
    o.must(len(labels)==len(set(labels)), "duplicate fault")
    return dict(scope="METADATA_AND_PREDICATE_TEST_ONLY",**o.NO_AUTH,
                expected_root_logical_bytes=roots,geometry_checks=checked,
                rejections=len(labels),rejected=labels)


if __name__=="__main__":
    print(json.dumps(basic(),sort_keys=True,indent=2))
