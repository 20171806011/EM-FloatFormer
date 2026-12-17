"""Validate sealed A2 receipts and compare digest-only records. No Torch or weights."""
from __future__ import annotations
from hashlib import sha256
from pathlib import Path
import argparse
import json
import math
import re
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import basis as b

FROZEN={"trace_linux.json":"5afed26f8a544a0b7a6da9cedfb145ba81c6478103f7cb3bfe934832deb90f89",
        "synthetic.json":"1cbd6a89c2e0151a7af2a0529c38819ccdd78b44d6abf7e04562e1a09beb2777"}
BPF="4b7fdc5847b2e9dee5237ab3a400d48468fae8f1512e9aca394007cc27e5a090"
FORMAT="SHA256(detach.contiguous.numpy raw bytes; little-endian FP32; no header)"
P=(2560,1918)
W=(1918,192)
R=(192,192)
S=(192,)
U=(2560,192)
SHAPES=dict(q_perp=P,raw_u_weight=W,Q=W,R=R,diag_R=S,diag_sign=S,Q_corrected=W,
            U_matmul=U,U_contiguous=U, q_r=(2560,307),q_s=(2560,271),q_m=(2560,64),
            q_block=(2560,642),q_full=(2560,2560),seed_mat=W,Q_init=W,R_init=R,init_diag_sign=S)
GROUPS=(("loaded_inputs",b.INPUTS),("reduced_qr",("Q","R")),("diagonal",("diag_R",)),
        ("column_signs",("diag_sign",)),("corrected_Q",("Q_corrected",)),
        ("matmul",("U_matmul",)),("contiguous",("U_contiguous",)))
BRANCH={"constructor_only":None,"orth_proj_state_dict":1171,
        "phase2_frontend_state_dict.orth_proj.*":1169,"frontend_state_dict.orth_proj.*":1169}


def check(test):
    if not test:
        raise ValueError("invalid, unbound or incomplete evidence")


def strict(raw):
    def items(pairs):
        d=dict(pairs)
        check(len(d)==len(pairs))
        return d
    def reject(s):
        raise ValueError("not a finite JSON number")
    def number(s):
        n=float(s)
        check(math.isfinite(n))
        return n
    return json.loads(raw,object_pairs_hook=items,parse_constant=reject,parse_float=number)


def read_bound(path,expected):
    h=Path(path)
    check(h.is_file() and not h.is_symlink() and h.stat().st_size<=262144)
    data=h.read_bytes()
    check(sha256(data).hexdigest()==expected)
    return strict(data)


def hx(s,n=64):
    check(isinstance(s,str) and re.fullmatch("[a-f0-9]{"+str(n)+"}",s) is not None)


def same(a,b):
    def canon(x):
        return json.dumps(x,sort_keys=True,allow_nan=False,separators=(",",":"))
    return canon(a)==canon(b)


def tensors(d,names):
    check(type(d) is dict and set(d)==set(names))
    for k,t in d.items():
        check(set(t)=={"sha256","device","dtype","shape","stride","is_contiguous",
                       "nbytes","storage_offset"})
        hx(t["sha256"])
        shape=SHAPES[k]
        check(t["device"]=="cpu" and t["dtype"]=="float32-le"
              and same(t["shape"],list(shape)) and type(t["stride"]) is list
              and len(t["stride"])==len(shape) and all(type(s) is int and 0<s<=10**8
                    for s in t["stride"])
              and type(t["storage_offset"]) is int and 0<=t["storage_offset"]<=10**8
              and type(t["nbytes"]) is int and t["nbytes"]==4*math.prod(shape))
        canonical=[math.prod(shape[i+1:]) for i in range(len(shape))]
        check(t["is_contiguous"] is (t["stride"]==canonical))


def validate(r):
    fixed=dict(schema="v2j_a2_basis_trace_v1",public_head=b.HEAD,numerical_pin=b.PIN,
         source_manifest_sha256=b.MANIFEST,arm=b.RECON,checkpoint_sha256=b.SHA,byte_format=FORMAT,
         threads=4,interop_threads=1,bitwise_equal_uninstrumented=True,hash_agreement_all_stages=True,
         torch_version="2.12.1+cpu")
    check(type(r) is dict and set(r)==set(fixed)|{"provenance","stages","signs",
          "original_au_bases_sha256","torch_git","torch_config_sha256","platform","cpu_capability"})
    check(same({k:r[k] for k in fixed},fixed) and r["platform"] in ("linux","win32"))
    hx(r["torch_git"],40)
    hx(r["torch_config_sha256"])
    check(re.fullmatch("[A-Za-z0-9_. -]{1,64}",r["cpu_capability"]) is not None)
    stages=r["stages"]
    tensors(stages,b.STAGES)
    check(stages["U_contiguous"]["is_contiguous"] and
        stages["U_matmul"]["sha256"]==stages["U_contiguous"]["sha256"]==r["original_au_bases_sha256"])
    s=r["signs"]
    check(set(s)=={"positive","negative","exact_zero_on_diagonal"}
         and all(type(v) is int and 0<=v<=192 for v in s.values())
         and s["positive"]+s["negative"]==192 and s["exact_zero_on_diagonal"]<=s["positive"])
    p=r["provenance"]
    check(set(p)=={"arms","init_recon","safe_load_sequence","original_orthogonality_passed"}
          and set(p["arms"])==set(b.ARMS) and p["original_orthogonality_passed"] is True
          and p["safe_load_sequence"]==[k for arm in b.ARMS for k in (arm,"stage14b")])
    tensors(p["init_recon"],b.INIT)
    for arm,rec in p["arms"].items():
        check(set(rec)=={"initial","checkpoint","effective","branch","strict_load_line"}
              and rec["branch"] in BRANCH and same(rec["strict_load_line"],BRANCH[rec["branch"]]))
        tensors(rec["initial"],b.INPUTS)
        tensors(rec["effective"],b.INPUTS)
        check((rec["checkpoint"] is None)==(rec["branch"]=="constructor_only"))
        if rec["checkpoint"] is not None:
            tensors(rec["checkpoint"],b.INPUTS)
        selected=rec["checkpoint"] or rec["initial"]
        check(all(selected[k]["sha256"]==rec["effective"][k]["sha256"] for k in b.INPUTS))
        if arm==b.RECON:
            check(all(rec["effective"][k]==stages[k] and
                  rec["initial"][k]["sha256"]==p["init_recon"][k]["sha256"] for k in b.INPUTS))


def archived():
    d=read_bound(HERE/"trace_linux.json",FROZEN["trace_linux.json"])
    s=read_bound(HERE/"synthetic.json",FROZEN["synthetic.json"])
    for rec,act in ((d,"trace"),(s,"synthetic")):
        g=rec["guard"]
        check(rec["schema"]=="v2j_a2_linux_diagnostic_v1" and rec["action"]==act
              and rec["exit_code"]==0 and 0<rec["worker_wall_s"]<=rec["wall_cap_s"]==150
              and same(rec["policy"],b.POLICY) and g["seccomp_bpf_sha256"]==BPF
              and g["rlimit_as_soft_bytes"]==g["rlimit_as_hard_bytes"]==b.LIMIT
              and all(g[k] is True for k in ("parent_verified","threads_only","tsync",
                  "preimport_guard","seccomp_filter","kill_on_parent_exit"))
              and 0<g["native_peak"]["vm_peak_bytes"]<=b.LIMIT and g["no_child_checks"]>0
              and 0<rec["parent_children_max_rss_bytes"]<=b.LIMIT
              and rec["tool_sha256"]=={f:b.file_digest(HERE/f) for f in ("basis.py","linux_trace.py")}
              and rec["prior_r5"]==dict(summary_sha256=b.NEGATIVE,expected=b.EXPECTED,
                  actual=b.R5,outcome="ADMISSION_BLOCKED",unchanged=True))
    check(s["result"]["synthetic_bitwise_equal"] is True and s["result"]["checkpoints_read"]==0
          and s["result"]["denials"]["fork_errno"]==1
          and s["result"]["denials"]["thread_inherits_guard"] is True
          and s["result"]["denials"]["oversize_mmap_errno"]==12
          and s["environment"]==d["environment"] and s["bound_runtime_sha256"]==d["bound_runtime_sha256"]
          and d["synthetic_proof_sha256"]==FROZEN["synthetic.json"])
    r=d["result"]
    validate(r)
    check(r["platform"]=="linux" and r["original_au_bases_sha256"]==b.R5!=b.EXPECTED)
    for a in r["provenance"]["arms"].values():
        check(a["branch"]=="orth_proj_state_dict" and a["strict_load_line"]==1171
              and a["checkpoint"]==a["effective"] and all(
                  a["initial"][k]["sha256"]!=a["effective"][k]["sha256"] and
                  a["effective"][k]==r["stages"][k] for k in b.INPUTS))
    return r


def compare(left,other=None):
    validate(left)
    report=dict(decision="NO_GO",cause="UNKNOWN",r5_outcome="ADMISSION_BLOCKED",
        prior_windows_U=b.EXPECTED,prior_linux_U=b.R5,
        left_repeats_r5_U=left["original_au_bases_sha256"]==b.R5,
        historical_mismatch_unchanged=True, first_observed_byte_group=None,
        first_different_stage_digests=None, inferred_magnitudes=None, new_admission=False)
    if other is None:
        return dict(**report,status="MISSING_SECOND_TRACE", pairwise_stage_evidence=False)
    validate(other)
    inconsistent=[]
    for k in ("diag_sign",):
        if left["stages"][k]["sha256"]==other["stages"][k]["sha256"]:
            fields=("negative","positive") if k=="diag_sign" else tuple(left["signs"])
            if any(left["signs"][j]!=other["signs"][j] for j in fields):
                inconsistent.append(k)
    check(not inconsistent)
    a,c=left["stages"],other["stages"]
    diff=[k for k in b.STAGES if a[k]["sha256"]!=c[k]["sha256"]]
    if "R" not in diff:
        check("diag_R" not in diff)
    for name,group in GROUPS:
        if any(k in diff for k in group):
            report["first_observed_byte_group"]=name
            report["first_different_stage_digests"]=[k for k in group if k in diff]
            break
    source=left["provenance"]["arms"][b.RECON]
    target=other["provenance"]["arms"][b.RECON]
    report.update(status="DIGEST_COMPARISON_ONLY",pairwise_stage_evidence=True,
       different_stage_digests=diff,
       different_layouts=[k for k in b.STAGES if any(a[k][f]!=c[k][f] for f in
                         ("stride","storage_offset","is_contiguous"))],
       different_constructor_digests=[k for k in b.INIT if
            left["provenance"]["init_recon"][k]["sha256"]!=other["provenance"]["init_recon"][k]["sha256"]],
       same_loader_branch=source["branch"]==target["branch"],
       loaded_input_sha256_equal=not set(b.INPUTS).intersection(diff),
       immediate_matmul_operand_sha256_equal=not {"q_perp","Q_corrected"}.intersection(diff),
       final_output_equal="U_contiguous" not in diff,
       other_claims_windows=other["platform"]=="win32",
       other_matches_archived_windows_U=other["original_au_bases_sha256"]==b.EXPECTED,
       other_platform_identity_attested_by_comparator=False,
       other_native_guard_attested_by_comparator=False,
       different_build_or_execution_fields=[k for k in ("torch_git","torch_config_sha256",
            "cpu_capability","platform") if other[k]!=left[k]])
    return report


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--other",type=Path,help="second result object only (no raw tensors)")
    parser.add_argument("--other-sha256",help="separately established hash for second record")
    parser.add_argument("--archived-negative",type=Path,help="optional public R5 negative JSON")
    args=parser.parse_args()
    check((args.other is None)==(args.other_sha256 is None))
    left=archived()
    if args.archived_negative is not None:
        old=read_bound(args.archived_negative,b.NEGATIVE)
        check(old["first_mismatch"]==dict(actual=b.R5,expected=b.EXPECTED,field="U_sha256")
              and old["worker_exit_code"]==1 and old["outcome"]=="ADMISSION_BLOCKED"
              and old["historical_fits"]==old["historical_updates"]==0)
    right=read_bound(args.other,args.other_sha256) if args.other else None
    out=compare(left,right)
    out.update(sealed_linux_sha256=FROZEN["trace_linux.json"],
               supplied_second_record_sha256=args.other_sha256,
               original_negative_bytes_rechecked=args.archived_negative is not None)
    print(json.dumps(out,sort_keys=True,indent=2))


if __name__=="__main__":
    main()

