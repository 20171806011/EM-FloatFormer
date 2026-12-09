"""Matched aggregate certificate from three pinned public inputs only."""
import argparse
import hashlib
import json
from collections import Counter
from decimal import Decimal
from pathlib import Path

BLOBS={
    "gpu-pairs":"9f2502631fd0583f0c7841b0f7191faad4a3d3e8",
    "gpu-report":"f870f0a27bfa00cba7912e08b1d8bb2afc7dc527",
    "cpu-report":"4f86ee840c44bef1512a3a9ac5cd5b16c2edb79b",
}
FULL="Wrows19_factorized"
ROUTED="Wrows19_slots_15_18_only_acute"
UNROUTED="Wrows19_slots_0_14_only_acute"

def get(path,sha):
    raw=Path(path).read_bytes()
    assert hashlib.sha1(f"blob {len(raw)}".encode()+bytes(1)+raw).hexdigest()==sha
    return json.loads(raw,parse_float=Decimal)

def count(x,n):
    y=x*n
    assert y==int(y) and 0<=y<=n
    return int(y)

def main():
    ap=argparse.ArgumentParser()
    for key in BLOBS:
        ap.add_argument(key.replace("-","_"))
    args=ap.parse_args()
    pairs,gpu,cpu=[get(getattr(args,k.replace("-","_")),v) for k,v in BLOBS.items()]
    assert gpu["checkpoint"]["sha256"]==cpu["checkpoint"]["sha256"]
    cfg=cpu["hyperparameters"]
    assert cfg["num_eval_pairs"]==cfg["num_heldout_pairs"]==512
    amp=cpu["items"]["amplitude_row_space_controls"]
    assert amp["linear_probe_refit"]["n_params"]==gpu["probe_param_counts"]["amplitude_ordering"]["linear"]==48641
    assert all(v["bf16_threshold_flip_count"]==0 for v in amp["w_rows_equivalence"].values())
    assert amp["template_id_invariance_max_diff"]==0
    print("Three complete public Git blobs verified; identical checkpoint SHA, separate CPU refit.")
    for split in ("opt_a_eval","opt_a_heldout_tpl"):
        n=512
        gp=pairs["splits"][split]["amplitude_ordering"]
        gsum=gpu["splits"][split]["endpoints"]["amplitude_ordering"]
        ids=gpu["opt_a_split_namespaces"][split]["pid_prefix"]
        orig=gp["calibrated_shallow_bf16"]
        expected=[f"{ids}_amplitude_ordering_{i:05d}" for i in range(n)]
        assert [r["pair_id"] for r in orig]==expected
        assert all({r["target_0"],r["target_1"]}=={-1,1} for r in orig)
        assert set(Counter(r["template_id"] for r in orig).values())=={64}
        assert {k for k in gp}=={"calibrated_shallow_bf16","legacy_shallow_bf16",
                                  "metadata_only_bf16","power_only_bf16","swap_bf16"}
        assert gsum["raw_dsp_reference"]==gsum["bf16_inverted_reference"]==1
        byid={r["pair_id"]:r for r in orig}
        sw=gp["swap_bf16"]
        assert set(sw["donor_pair_id"])==set(expected)
        donor=[byid[id0] for id0 in sw["donor_pair_id"]]
        assert all(r["pair_id"]!=s["pair_id"] and r["template_id"]==s["template_id"]
                   and r["stratum_id"]==s["stratum_id"] for r,s in zip(orig,donor))
        disag=sum(r["target_0"]!=s["target_0"] for r,s in zip(orig,donor))
        po=list(zip(sw["pred_0"],sw["pred_1"]))
        assert set(po)=={(1,1)}
        for rr in (orig,donor):
            assert sum(x==(r["target_0"],r["target_1"]) for x,r in zip(po,rr))==0
        cpu_arm=amp["splits"][split]
        assert all("pair_outcomes" not in row and "logits_0" not in row and "pair_id" not in row
                   for row in cpu_arm.values())
        f,r,u=(count(cpu_arm[k]["bf16_both_correct_acc"],n) for k in (FULL,ROUTED,UNROUTED))
        assert f==count(cpu_arm["D2560_fixed_slot"]["bf16_both_correct_acc"],n)
        flip=count(cpu_arm[ROUTED]["route_swap_flip_rate_bf16"],2*n)
        assert cpu_arm[UNROUTED]["route_swap_flip_rate_bf16"]==0
        assert cpu_arm["coords_only_fixed_slot"]["bf16_both_correct_acc"]==0
        print(f"{split}: GPU donor exact IDs checked={n}, label orientations disagree={disag}, both-correct to either=0")
        print(f"  CPU full/routed-only acute/unrouted acute both-correct: {f}/{r}/{u} of {n}")
        print(f"  CPU certified joint lower: full and routed, not unrouted >= {max(0,f+r-n-u)}")
        print(f"  CPU routed acute A/B swap member flips {flip}/{2*n}; correct then both flip >= {max(0,r+flip-2*n)}")
    print("CPU outputs not released by pair ID; these are lower bounds, not recovered per-ID results.")

if __name__=="__main__":
    main()
