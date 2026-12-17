"""Static consistency check of the safe summary, not a rerun or admission."""
from pathlib import Path
from hashlib import sha256
import json
import sys

HERE=Path(__file__).resolve().parent
d=json.loads((HERE/"MAIN.json").read_bytes())

def check(ok,msg):
    if not ok: raise ValueError(msg)

check(d["prefreeze_sha256"]==sha256((HERE/"PREFREEZE.md").read_bytes()).hexdigest(),"scope")
check(d["status"]=="SEALED_PUBLIC_ABI_OBSERVED" and d["stage_C"]=="NOT_EVALUATED"
      and d["real_4b"] is d["gpu"] is False and d["CU"]==d["training_steps"]==0,"no launch")
check(d["raw_case_count"]==d["encoder_calls"]==d["total_primary_and_stress_decoders"]==14
      and d["primary_encodes_per_wave"]==1 and d["clean_cases"]==d["isolated_clean_decoders"]==12
      and d["late_questions_per_case"]==21 and d["final_packet_B"]==116*2560*2,"one encode, fixed wire")
want=dict(order=12,support=24,relative=24,contains=120,clock=72)
check(d["clean_answers"]=={k:dict(correct=v,wrong=0,unknown=0) for k,v in want.items()}
      and sum(want.values())==12*21,"clean answers")
check(d["clock_relations"]==dict(equivalent_reference=24,shift_257=24)
      and d["contains_observed"]=={"true":28,"false":92},"late reference and windows")
check(d["paired_equal_power_raw"]==len(d["paired_records"])==6 and
      all(p["same_full"] is False and p["same_legacy_metadata_rows"] is True
          and 0<p["differing_full_bytes"]<d["final_packet_B"] for p in d["paired_records"]),
      "paired scope")
check(d["distinct_packet_pairs"]==d["intra_clean_pairs"]==66 and
      d["equal_full_packet_pairs"]==d["same_packet_same_question_different_truth_pairs"]==0,"collision scope")
check({k:v["status"] for k,v in d["stress"].items()}==dict(gain_perturb="UNKNOWN",shift_perturb="UNKNOWN")
      and all(v["independent_raw_truth_valid"] for v in d["stress"].values()),"stress epistemic scope")
check(len(d["negative_controls"])==6 and d["public_raw_or_packet_exports"]==0
      and not d["decoder_uses_private_projection"],"data boundary")
print(json.dumps(dict(status="STATIC_SUMMARY_CONSISTENT",answers=sum(want.values()),controls=6,
                      exact_collision_in_test=False,stage_C="NOT_EVALUATED"),sort_keys=True))
