#!/usr/bin/env python3
"""Read-only A2 evidence sidecar. No imports from the original release or numerical code."""
from __future__ import annotations
from hashlib import sha256
from pathlib import Path
import argparse
import json
import math
import re
import sys

MANIFEST="4d61988eb1f0f524da7fc8010d85cc81e3c0ba36ca9a3a2e073dc7a31a09f5b4"
TRACE="5afed26f8a544a0b7a6da9cedfb145ba81c6478103f7cb3bfe934832deb90f89"
R5="3f454bffa0909bb69ce85051eddca124db06007087d7ba40ed700564821cdaac"
HIST="ab776b5f4bae0c3230434aeedca46ee0f85dbd1f7d01f9f5cac74fe5dda6a9ea"
RECON="global_recon_only"
INPUTS=("q_perp","raw_u_weight")
GROUPS=(("loaded_inputs",INPUTS),("reduced_qr",("Q","R")),("diagonal",("diag_R",)),
        ("column_signs",("diag_sign",)),("corrected_Q",("Q_corrected",)),
        ("matmul",("U_matmul",)),("contiguous",("U_contiguous",)))
STAGES=tuple(k for _,ks in GROUPS for k in ks)
COMMON=dict(schema="v2j_a2_strict_sidecar_v2",frozen_manifest_sha256=MANIFEST,
    frozen_linux_sha256=TRACE,prior_linux_U=R5,prior_windows_U=HIST,
    historical_mismatch_unchanged=True,r5_outcome="ADMISSION_BLOCKED",decision="NO_GO",
    new_admission=False,cause="UNKNOWN",numerical_correctness_attested=False,
    peer_identity_or_guard_attested=False,first_observed_byte_group=None,
    joint_ieee_no_ftz_daz_attested=False,inverse_q_sign_mapping_checked=False,
    inverse_q_sign_limitation="NO_JOINT_PER_THREAD_FLOATING_CONTROL_EVIDENCE",
    first_different_stage_digests=None,pairwise_stage_evidence=False)


class Invalid(ValueError):
    pass


def need(ok):
    if not ok:
        raise Invalid("invalid evidence")


def hx(s,n=64):
    need(type(s) is str and re.fullmatch(r"[a-f0-9]{"+str(n)+"}",s) is not None)


def data(path,expected):
    hx(expected)
    p=Path(path)
    need(p.is_file() and not p.is_symlink() and p.stat().st_size<=262144)
    with p.open("rb") as f:
        raw=f.read(262145)
    need(len(raw)<=262144 and sha256(raw).hexdigest()==expected)
    return raw


def decode(raw):
    def pairs(kv):
        obj=dict(kv)
        need(len(obj)==len(kv))
        return obj
    def unexpected(_):
        raise Invalid("only integer numerical fields accepted in result objects")
    return json.loads(raw.decode("utf8"),object_pairs_hook=pairs,
                      parse_float=unexpected,parse_constant=unexpected)


def archived(folder):
    p=Path(folder)
    need(p.is_dir() and not p.is_symlink())
    manifest=data(p/"SHA256SUMS",MANIFEST).decode("ascii").splitlines()
    need(len(manifest)==12)
    receipt=None
    for row in manifest:
        h,name=row.split("  ")
        need(re.fullmatch("[A-Za-z0-9_.-]+",name) is not None)
        blob=data(p/name,h)
        if name=="trace_linux.json":
            need(h==TRACE)
            # This complete, byte-pinned envelope contains a fractional wall time.
            receipt=json.loads(blob)
    need(receipt and receipt["exit_code"]==0 and receipt["action"]=="trace"
         and receipt["prior_r5"]["actual"]==R5!=HIST==receipt["prior_r5"]["expected"]
         and receipt["policy"]["decision"]=="NO_GO")
    ref=receipt["result"]
    need(ref["platform"]=="linux" and ref["original_au_bases_sha256"]==R5
         and set(ref["stages"])==set(STAGES))
    init=ref["provenance"]["init_recon"]
    for name,width in (("q_r",307),("q_s",271),("q_m",64),("q_block",642)):
        t=init[name]
        need(t["shape"]==[2560,width] and t["dtype"]=="float32-le"
             and t["device"]=="cpu" and t["nbytes"]==2560*width*4)
    validate(ref,ref)
    return ref


def exact(a,b):
    """Python bool must not impersonate an int."""
    need(type(a) is type(b))
    if type(a) is dict:
        need(set(a)==set(b))
        for k,v in a.items():
            exact(v,b[k])
    elif type(a) is list:
        need(len(a)==len(b))
        for v,w in zip(a,b):
            exact(v,w)
    else:
        need(a==b)


def fixed(peer,ref,free):
    need(type(peer) is dict and set(peer)==set(ref))
    for k in set(ref)-set(free):
        exact(peer[k],ref[k])


def tensors(d,template):
    need(type(d) is dict and set(d)==set(template))
    for name,t in d.items():
        ref=template[name]
        fixed(t,ref,{"sha256","stride","storage_offset","is_contiguous"})
        hx(t["sha256"])
        st=t["stride"]
        need(type(st) is list and len(st)==len(t["shape"]) and
             all(type(v) is int and 0<v<=10**8 for v in st) and
             type(t["storage_offset"]) is int and 0<=t["storage_offset"]<=10**8)
        need(t["is_contiguous"] is (st==[math.prod(t["shape"][i+1:]) for i in range(len(st))]))
        # All recorded 2-D tensors are ordinary non-overlapping dense or strided views.
        if len(st)==2:
            g=math.gcd(*st)
            need(st[1]//g>=t["shape"][0] or st[0]//g>=t["shape"][1])


def validate(x,ref):
    fixed(x,ref,{"stages","provenance","signs","original_au_bases_sha256",
                 "platform","torch_git","torch_config_sha256","cpu_capability"})
    need(x["platform"] in ("linux","win32") and type(x["cpu_capability"]) is str
         and re.fullmatch("[A-Za-z0-9_. -]{1,64}",x["cpu_capability"]) is not None)
    hx(x["torch_git"],40)
    hx(x["torch_config_sha256"])
    z=x["signs"]
    need(type(z) is dict and set(z)==set(ref["signs"])
         and all(type(v) is int and 0<=v<=192 for v in z.values())
         and z["positive"]+z["negative"]==192 and z["exact_zero_on_diagonal"]<=z["positive"])
    s=x["stages"]
    tensors(s,ref["stages"])
    need(s["U_contiguous"]["is_contiguous"] and
         s["U_contiguous"]["sha256"]==s["U_matmul"]["sha256"]==x["original_au_bases_sha256"])
    need(s["diag_R"]["stride"]==[sum(s["R"]["stride"])] and
         s["diag_R"]["storage_offset"]==s["R"]["storage_offset"])
    if s["U_matmul"]["is_contiguous"]:
        need(s["U_matmul"]["storage_offset"]==s["U_contiguous"]["storage_offset"])
    else:
        need(s["U_contiguous"]["storage_offset"]==0)
    p=x["provenance"]
    pp=ref["provenance"]
    fixed(p,pp,{"arms","init_recon"})
    tensors(p["init_recon"],pp["init_recon"])
    need(type(p["arms"]) is dict and set(p["arms"])==set(pp["arms"]))
    for key,val in p["arms"].items():
        r=pp["arms"][key]
        # Same frozen files + loader: require this actual branch, not a hypothetical fallback.
        fixed(val,r,{"initial","checkpoint","effective"})
        for part in ("initial","checkpoint","effective"):
            tensors(val[part],r[part])
        for k in INPUTS:
            need(val["effective"][k]["sha256"]==val["checkpoint"][k]["sha256"])
            if key==RECON:
                exact(val["effective"][k],s[k])
                need(val["initial"][k]["sha256"]==p["init_recon"][k]["sha256"])


def conflicts(a,b):
    """Check only observation identities and declared common pointwise arithmetic.

    QR and GEMM are intentionally not constrained to bitwise deterministic results.
    This is a comparability rule, not detection of a specific arithmetic cause.
    """
    bad=[]
    def rule(test,name):
        if not test:
            bad.append(name)
    def equal(d,e,k):
        return d[k]["sha256"]==e[k]["sha256"]
    s,t=a["stages"],b["stages"]
    same=lambda k:equal(s,t,k)
    v,w=a["signs"],b["signs"]
    if same("R"):
        rule(same("diag_R"),"R_TO_DIAGONAL_VIEW")
    if same("R") or same("diag_R"):
        rule(v["exact_zero_on_diagonal"]==w["exact_zero_on_diagonal"],
             "DIAGONAL_TO_EXACT_ZERO_COUNT")
        rule(same("diag_sign"),"DIAGONAL_TO_SIGN_MASK")
    if same("diag_sign") or same("diag_R") or same("R"):
        rule((v["positive"],v["negative"])==(w["positive"],w["negative"]),
             "SIGN_MASK_TO_COUNTS")
    if same("Q") and same("diag_sign"):
        rule(same("Q_corrected"),"Q_AND_SIGN_TO_CORRECTED_Q")
    p=a["provenance"]["init_recon"]
    q=b["provenance"]["init_recon"]
    init=lambda k:equal(p,q,k)
    # Fixed CPU FP32 row-major canonical bytes. With 307, 271 and 64 columns
    # the three component byte sequences are recovered by splitting EACH row.
    # No numerical operation or inversion of QR is involved.
    components_match=all(init(k) for k in ("q_r","q_s","q_m"))
    if components_match:
        rule(init("q_block"),"INIT_CONCAT")
    if init("q_block"):
        rule(components_match,"INIT_FIXED_COLUMN_SPLIT")
    if init("q_full"):
        rule(init("q_perp"),"INIT_COMPLEMENT_SLICE")
    if init("R_init"):
        rule(init("init_diag_sign"),"INIT_R_TO_SIGN_MASK")
    if init("Q_init") and init("init_diag_sign"):
        rule(init("raw_u_weight"),"INIT_Q_AND_SIGN_TO_RAW")
    return bad


def compare(ref,peer=None):
    out=dict(COMMON)
    if peer is None:
        return dict(out,status="MISSING_SECOND_TRACE",constraints_checked=False)
    validate(peer,ref)
    bad=conflicts(ref,peer)
    if bad:
        return dict(out,status="BLOCKED_INCOMPATIBLE_EVIDENCE",constraints_checked=True,
                    incompatible_rules=bad)
    s=ref["stages"]
    t=peer["stages"]
    delta=[k for k in STAGES if s[k]["sha256"]!=t[k]["sha256"]]
    for label,group in GROUPS:
        here=[k for k in group if k in delta]
        if here:
            out.update(first_observed_byte_group=label,first_different_stage_digests=here)
            break
    out.update(status="CONSISTENT_METADATA_ONLY",constraints_checked=True,
               pairwise_stage_evidence=True,different_stage_digests=delta,
               different_layouts=[k for k in STAGES if any(s[k][m]!=t[k][m] for m in
                                   ("stride","is_contiguous","storage_offset"))],
               different_constructor_digests=sorted(k for k in ref["provenance"]["init_recon"]
                     if ref["provenance"]["init_recon"][k]["sha256"]!=
                        peer["provenance"]["init_recon"][k]["sha256"]),
               same_matmul_operand_digests=not {"q_perp","Q_corrected"}.intersection(delta),
               final_digest_equal="U_contiguous" not in delta,
               inverse_q_sign_pattern_unresolved=("Q" in delta and
                     not {"diag_sign","Q_corrected"}.intersection(delta)),
               peer_claims_windows=peer["platform"]=="win32",
               peer_matches_historical_U=peer["original_au_bases_sha256"]==HIST)
    return out


def main(argv=None):
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--release",type=Path,required=True)
    cli.add_argument("--other",type=Path)
    cli.add_argument("--other-sha256")
    a=cli.parse_args(argv)
    try:
        ref=archived(a.release)
        need((a.other is None)==(a.other_sha256 is None))
        if a.other is not None:
            need(a.other.suffix.lower()==".json")
            peer=decode(data(a.other,a.other_sha256))
            need(type(peer) is dict)
        else:
            peer=None
        report=compare(ref,peer)
        report.update(peer_file_sha256=a.other_sha256)
    except (ValueError,TypeError,OSError,KeyError,IndexError,OverflowError,RecursionError):
        report=dict(COMMON,status="BLOCKED_INVALID_OR_UNBOUND_EVIDENCE",constraints_checked=False)
    print(json.dumps(report,ensure_ascii=True,sort_keys=True,indent=2))
    return 2 if report["status"].startswith("BLOCKED_") else 0


if __name__=="__main__":
    sys.exit(main())

