"""Optional read-only comparison with the published Stage A2 Linux trace."""
from argparse import ArgumentParser
from pathlib import Path
from hashlib import sha256
import json

A2_REF = "36f4b5a93e40e9df96e95db9e083abde9941d343"
A2_SHA = "5afed26f8a544a0b7a6da9cedfb145ba81c6478103f7cb3bfe934832deb90f89"
A2_FILE = "research/stage14_open_signal/v2j_a2_cpu_continuous/basis/trace_linux.json"
LOCAL_SHA = "ce8dfbcce63b41372e9f26d97f87804df9e34656d8fa85725e050359e1eb6de7"


def confirm(a,b):
    if sha256(a).hexdigest()!=A2_SHA or sha256(b).hexdigest()!=LOCAL_SHA:
        raise ValueError("wrong comparison input")
    old=json.loads(a)["result"]
    new=json.loads(b)
    s=old["stages"]
    e=old["provenance"]["arms"]["global_recon_only"]["effective"]
    m=dict(q_perp=e["q_perp"],raw_u_weight=e["raw_u_weight"],qr_Q=s["Q"],qr_R=s["R"],
           diag_R=s["diag_R"],diag_sign=s["diag_sign"],Q_after_sign=s["Q_corrected"],
           u_from_original_function=s["U_matmul"],u_used_by_g2=s["U_contiguous"])
    match={}
    for role,row in new["generation"].items():
        if set(row)!=set(m):
            raise ValueError("generation keys")
        match[role]=sum(all(row[k][f]==m[k][f] for f in ("sha256","shape","stride","storage_offset"))
                        for k in m)
    if match!={"full":9,"metadata_only":9,"power_only":9}:
        raise ValueError("not byte/geometry identical to published Linux trace")
    return dict(status="SCOPED_LINUX_DIAGNOSTIC_TRACE_MATCH",stage_C="NOT_EVALUATED",
                a2_source_commit=A2_REF,a2_source_file=A2_FILE,a2_sha256=A2_SHA,
                prior_torch=old["torch_version"],current_torch=new["versions"]["torch"],
                source_qr_and_projection_stages=len(m),matching_per_mode=match,
                windows_stage_comparison=False,production_binding=False)


if __name__=="__main__":
    p=ArgumentParser(allow_abbrev=False)
    p.add_argument("--a2-trace",type=Path,required=True)
    p.add_argument("--cpu",type=Path,default=Path(__file__).resolve().with_name("CPU.json"))
    a=p.parse_args()
    print(json.dumps(confirm(a.a2_trace.read_bytes(),a.cpu.read_bytes()),indent=2,sort_keys=True))
