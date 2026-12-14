"""Offline provenance/receipt join. No raw/packet files, model, decoder or network."""
import argparse
from hashlib import sha256
import importlib.util
import json
from pathlib import Path
import struct


def need(ok,label):
    if not ok:
        raise ValueError(label)


def sig(b):
    return sha256(b).hexdigest()


def load(p):
    return json.loads(p.read_bytes())


def importer(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    obj=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(obj)
    return obj


def compact(a,b,left,cut):
    main=load(a/"MAIN.json")
    raw=load(b/"RAW.json")
    fa=load(b/"FFT.json")
    ca=importer("sealed_trusted_cases",a/"cases.py")
    cb=importer("sealed_independent_stimulus",b/"stimulus.py")
    eligible=list(ca.generate())[:12]
    need(len(eligible)==12 and len(raw["groups"])==6,"frozen group count")
    for group in raw["groups"]:
        p,g=group["profile"],group["gain"]
        x=2*(2*p+g)
        for j in range(2):
            z=cb.build(p,cb.GAINS[g],bool(j))
            fb=b"".join(struct.pack("<ff",r,i) for r,i in z)
            ib=b"".join(struct.pack("<ii",r,i) for r,i in z)
            need(fb==eligible[x+j][1] and sig(ib)==group["wave_sha256"][j],
                 "independent and main waveform don't match")
    comparison=load(left)
    cuts=load(cut)
    need(comparison["raw_sha256"]==cuts["raw_sha256"]==[sig(x[1]) for x in eligible[:2]],
         "shortest pair provenance")
    need(main["raw_case_count"]==14 and main["encoder_calls"]==14
         and main["primary_encodes_per_wave"]==1 and main["decoder_uses_private_projection"] is False
         and main["equal_full_packet_pairs"]==0 and main["intra_clean_pairs"]==66
         and not comparison["full116_bytes_equal"] and comparison["same_power_pointwise_exact_integer"] is True
         and comparison["strict_main_public_readout_all_tested_answers"] is True
         and len(comparison["episodes"])==2 and
         cuts["full_encoder_calls_in_this_entry"]==cuts["W_calls"]==0,
         "join scope incorrectly claimed")
    for i,ep in enumerate(comparison["episodes"]):
        expected=raw["groups"][0]["truth"][i]
        support=[expected[x]["window"] for x in ("same","inverted")]
        init=ep["phases"]["initial_without_reference"]["answers"]
        ex_order="same_first" if expected["same"]["order"]=="EARLIER" else "inverted_first"
        need(init==[ex_order,*support,expected["same"]["signed_offset"],
                   expected["inverted"]["signed_offset"]] and ep["same_per_question_AB_BA"] is True
             and support==[ep["initial_evidence_window_answer"][k] for k in ("same","inverted")],
             "independent raw truth mismatch")
        for j,k in enumerate(("clock_baseline","clock_shifted","clock_gauge")):
            ends=[]
            for mode,interval in zip(("same","inverted"),support,strict=True):
                start=expected[mode]["absolute_ticks"][j]
                ends.append([start,start+interval[1]-interval[0]])
            got=ep["phases"][k]["answers"]
            need(got==ends,"external-reference window does not match independent raw truth")
            if j:
                local,absolute=ep["references"][("shifted","gauge")[j-1]]["reference"]
                need([[t-absolute+local for t in v] for v in got]==support,"local evidence moved")
    cut_modes={}
    for mode in ("power_only","metadata_only"):
        flags=cuts["cuts"][mode]
        need(flags["bytes_per_representation"]==593920,"full-size cut comparison")
        identical=(flags["equal_exact_BF16_bytes"] is True)
        need(identical==(flags["different_byte_positions"]==0)==
             (flags["ordered_sha256"][0]==flags["ordered_sha256"][1]),"cut consistency")
        cut_modes[mode]=dict(exact_C25_BF16_collision=identical,
                   opposite_order_for_same_late_order_question=True,
                   balanced_two_twin_success_ceiling=("1/2" if identical else None))
    return dict(status="SCOPED_SEALED_CPU_WITNESS",clean_exact_raw_case_reconciliation=12,
                independently_read_full116_cases=2,independent_processes=12,
                independent_correct_answers=sum(sum(sum(p["correct"]) for p in e["phases"].values())
                                                for e in comparison["episodes"]),
                parent_clean_correct_answers=sum(x["correct"] for x in main["clean_answers"].values()),
                full116_exact_collision_witnessed=False,full116_universal_recovery_proved=False,
                perturbation_ambiguous_readout_cases=2,
                perturbation_raw_truth_valid_all=all(x["independent_raw_truth_valid"] for x in main["stress"].values()),
                raw_measurement_is_synthetic=True,raw_fft_is_not_packet_check=fa[
                    "actual_bf16_power_or_G2_packet_equality"] in (False,None,"NOT_TESTED"),
                C25_cut_certificates=cut_modes,same_source_truth_in_scope_pair=True,
                real_RF_campaign_loaded=False,real_4b_evaluated=False,native_cuda=False,
                extra_private_model_inverse_used=False,training_steps=0,CU_incurred=0,stage_C="NOT_EVALUATED")


if __name__=="__main__":
    p=argparse.ArgumentParser(allow_abbrev=False,description=__doc__)
    for key in ("encoder-scope","raw-oracle","pair","cuts"):
        p.add_argument("--"+key,required=True,type=Path)
    a=p.parse_args()
    print(json.dumps(compact(a.encoder_scope,a.raw_oracle,a.pair,a.cuts),
                     sort_keys=True,indent=2,allow_nan=False))
