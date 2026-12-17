"""C scope only: structural checks over untrusted JSON, never native authorization."""
from hashlib import sha256
import json
import math
import re
import struct

SCHEMA = "emff-stagea-controls/v1"
ORIGIN = "prebound_local_C25__metadata_alias_v2"
G2 = ("full","power_only","metadata_only")
MODES = ("power_only","metadata_only","sham","full")
PAGES = (1,4,8,16)
U = "ab776b5f4bae0c3230434aeedca46ee0f85dbd1f7d01f9f5cac74fe5dda6a9ea"
BETA = 0.6570129990577698
STAGE14B = "ba4822a0dcffb81cfbb2cbc70f59f27290e7f55ea99bb367537f738dad2fe698"
SOURCE = "a203f56aa7b822976cc71f3b0c6013399ee47479cb7c03e71d6ec4f9a098053e"


def need(ok, label):
    if not ok:
        raise ValueError(label)


def canonical(obj):
    return json.dumps(obj,allow_nan=False,sort_keys=True,separators=(",",":")).encode()


def same(a,b):
    # Avoid JSON booleans standing in for integers or floats.
    return canonical(a) == canonical(b)


def hashed(h):
    return type(h) is str and re.fullmatch("[0-9a-f]{64}",h) is not None


def digest(obj):
    return sha256(canonical(obj)).hexdigest()


def plan_check(plan):
    need(type(plan) is tuple and all(type(p) is int for p in plan) and
         plan in ((1,),PAGES), "plan must be independently supplied")


def check_refs(refs, w_hash):
    need(type(refs) is dict and set(refs)==set(G2), "original reference set")
    for mode in G2:
        r = refs[mode]
        inner = "meta_only" if mode=="metadata_only" else mode
        need(r["outer_mode"]==mode and r["inner_mode"]==inner and r["variant"]=="v2f_ext_c_g025"
             and r["U_sha256"]==U and r["beta"]==BETA and type(r["orth"]) is float
             and 0<=r["orth"]<1e-4 and r["device"]=="cuda:0" and hashed(r["W_sha256"])
             and r["stage14b"]==STAGE14B and r["source"]==SOURCE, "G2 historical contract")
    need(refs["full"]["W_sha256"] == w_hash, "different live W")


def mask_sha(p):
    return sha256(b"\x01"*(8192*p)).hexdigest()


def check_parity(row,p):
    need(type(p) is int and p in PAGES and same(row["pages"],p) and hashed(row["source_sha256"])
         and row["mask_sha256"]==mask_sha(p) and set(row["rows"])==set(G2)
         and same(row["counts"],dict(full=2,power_only=0,metadata_only=0,ref_W=1,live_W=1)),
         "parity scale/counters")
    for r in row["rows"].values():
        need(hashed(r["reference_sha256"]) and r["reference_sha256"]==r["bound_sha256"],
             "G2 reference mismatch")


def _state(row):
    return {k:r["sha256"] for k,r in row["slots"].items()}


def check_twins(records,p):
    # B's independent 32-layer verifier, never the synthetic E4 verifier.
    from b.oracle import clock
    need(type(p) is int and p in PAGES and set(records)==set(MODES), "control set")
    for mode in MODES:
        data = records[mode]
        full = mode=="full"
        steps = 1 if full else 2
        twins = data["twins"]
        need(type(twins) is list and len(twins)==2 and same(data["encoder_calls"],2 if full else 0)
             and same(data["observed_forwards"],steps*2), "control counts")
        forbidden = []
        if mode in ("power_only","metadata_only"):
            stop = 64 if mode=="power_only" else 88
            forbidden = [sha256(bytes(p*n*2560*2)).hexdigest() for n in (stop,24)]
        for row in twins:
            need(row["mask_sha256"]==mask_sha(p) and row["forbidden_sha256"]==forbidden and
                 all(hashed(row[k+"_sha256"]) for k in ("source","packet","power")),
                 "control mask, cut or hash")
            trace = row["trace"]
            need(type(trace) is list and len(trace)==steps,"control steps")
            n = 116*p+4
            clock(trace[0],0,n)
            if not full:
                clock(trace[1],n,n+1,sha256(struct.pack("<q",trace[0]["token"])).hexdigest())
        a,b = twins
        need(a["source_sha256"]!=b["source_sha256"] and
             (a["power_sha256"]==b["power_sha256"]) == (mode!="metadata_only"),"twin stimulus")
        if full:
            # No requirement that positive-control logits differ. Storage or stride
            # changes alone are NOT a cache response: physical state bytes must differ.
            x,y = a["trace"][0],b["trace"][0]
            need(a["packet_sha256"]!=b["packet_sha256"] and x["input_sha256"]!=y["input_sha256"]
                 and _state(x)!=_state(y), "positive-control response absent")
        else:
            need(a["packet_sha256"]==b["packet_sha256"] and same(a["trace"],b["trace"]),
                 "negative-control leak")
    def stim(m,i):
        row = records[m]["twins"][i]
        return row["source_sha256"],row["power_sha256"]
    need(len({stim(m,0) for m in MODES})==1 and
         stim("power_only",1)==stim("sham",1)==stim("full",1), "cross-control twin mismatch")


def check_gradient(g,p):
    need(same(g["W_grad_shape"],[2560,17]) and g["W_grad_dtype"]=="torch.float32"
         and g["cache"] is False and g["loss_kind"]=="A.final_logits.fp32.square.mean"
         and all(same(g[k],0) for k in ("host_grads","non_W_grads","optimizer_steps"))
         and type(g["grad_nonzero"]) is int and 0<g["grad_nonzero"]<=43520
         and type(g["grad_l2"]) is float and math.isfinite(g["grad_l2"]) and g["grad_l2"]>0
         and type(g["loss"]) is float and math.isfinite(g["loss"]) and g["loss"]>=0
         and hashed(g["grad_sha256"]) and g["grad_events"]==[g["grad_sha256"]],
         "W-only observation")
    for key,op in (("forward","uncached_forward"),("backward","backward_once")):
        r = g[key]
        need(r["operation"]==op and r["path"]==f"p{p}.W" and
             type(r["elapsed_ns"]) is int and r["elapsed_ns"]>0, "W interval")

