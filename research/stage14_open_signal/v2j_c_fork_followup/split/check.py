"""Read-only structural and digest checker; never runs the model."""
import hashlib,json,sys
from pathlib import Path

HERE=Path(__file__).resolve().parent
def h(x):
    return hashlib.sha256(x.read_bytes()).hexdigest()
def check(c,k):
    if not c:raise ValueError(k)
def load(k):return json.loads((HERE/k).read_text())

pre=load("prereg.json")
z=load("observations.json")
check(h(HERE/"prereg.json")==z["prereg_sha256"]=="7d0102bda8e55dfa97f73a743dcb231c98df3962fc89951b7355bbbadb1073be","prereg")
check(h(HERE/"split_control.py")==z["experiment_sha256"],"experiment")
check(h(HERE/"observations.json")=="0f86e6d0cd8a6efd3a288e35d4ff966788bc4e71b6d97732f8a6610fae18b17b","observations")
check(z["real_4b"] is False and z["stage_C"]=="NOT_EVALUATED" and z["synthetic_ABI"],"scope")
check(z["prompt_ids"]==pre["inputs"]["question_tokens"],"question")
r=z["ownership_614"]
check(r["branch_1"]==r["branch_2"]==r["reference"] and r["root_and_siblings_after_each"]
      and r["storage_disjoint"] and r["identical_matched_reconstruction"],"ownership")
a,b,f=[z[k] for k in ("seed613_BF16","seed614_BF16","seed614_FP32_upcast")]
check(r["reference"]["logits"]==b["natural_split"]["logits"]["alternate_sha256"],"R baseline")
for loc in (a,b,f):
    check(loc["host_inputs"]["cursor"]==122 and set(loc["kernel_inputs"])=={"q","k","v","g","beta"},
          "kernel inputs")
    for key in ("64","116"):
        arm=loc["arms"][key]
        check(arm["same_inputs"] and arm["logits"]["ref_sha256"]==loc["ref_logits_sha256"],"paired arms")
        for k in ("logits","layer0_output","layer0_recurrent"):
            v=arm[k]
            check(v["equal_bytes"]==(v["alternate_sha256"]==v["ref_sha256"]),"byte check")
        v=arm["logits"]
        check(v["margin_sufficient"]==(v["ref_margin"]>2*v["max_abs"]),"margin")
check(a["host_inputs"]["position"]==b["host_inputs"]["position"]==f["host_inputs"]["position"],"positions")
check(a["host_inputs"]["mask"]==b["host_inputs"]["mask"]==f["host_inputs"]["mask"],"mask")
def l(d,k):return d["arms"][k]["logits"]
observed=dict(H1=all(l(t,"64")["equal_bytes"] for t in (a,b)),
    H2=l(a,"116")["alternate_sha256"]==z["prior_613_split_logits_sha256"],
    H3=not l(b,"116")["equal_bytes"] and l(b,"116")["alternate_sha256"]==b["natural_split"]["logits"]["alternate_sha256"],
    H4=f["natural_split"]["logits"]["rel_l2"]<b["natural_split"]["logits"]["rel_l2"])
check(observed==z["hypotheses"],"preregistered claims")
if len(sys.argv)>1:
    base=Path(sys.argv[1])
    check(h(base/"SHA256SUMS")==pre["parent_sha256sums"],"parent changed")
    for row in (base/"SHA256SUMS").read_text().splitlines():
        sha,path=row.split("  ",1)
        check(h(base/path)==sha,"parent file changed: "+path)
    old=json.loads((base/"partition.json").read_text())
    check(a["ref_logits_sha256"]==old["bf16"]["ref_logits_sha256"] and
          z["prior_613_split_logits_sha256"]==old["bf16"]["split_logits_sha256"] and
          z["packet_sha256"]==old["prefix_sha256"],"same old fixture")
print(json.dumps(dict(real_4b=False,stage_C="NOT_EVALUATED",verified=observed,verified_parent=len(sys.argv)>1,
                      seed614_rel_BF16=b["natural_split"]["logits"]["rel_l2"],
                      seed614_rel_FP32=f["natural_split"]["logits"]["rel_l2"]),indent=2))

