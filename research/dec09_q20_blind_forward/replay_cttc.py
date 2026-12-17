#!/usr/bin/env python3
"""Replay only two common-budget routing policies, never recompute raw RF."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from hashlib import sha256
from pathlib import Path
from urllib.request import urlopen
import json
import re

BASE="https://raw.githubusercontent.com/20171806011/EM-FloatFormer/ec55c0e41d31148d236a37461aff4e0a0fe74fe9/research/stage9a/"
SHA={
    "routing_host.json":"4bc092f7c17713de180a8106ebc114744c4da93e3c7a2099223c9a2316509f1a",
    "routing_truth.json":"9f3c72be83e780eeca5fb5639509b53982990bbaf7fa8ef2274dec67e6a454e8",
    "routing.py":"26cb2b8573db3a3f5831b42bc9c6cf36b2e0709efc799732ed8e45f9e2db05db",
    "routing_data.py":"2e91956e5c625527ddf00d6bfefc988dcf70957bdfc693b6c2b05bc7a291355d",
}


def load(name,root):
    if root is None:
        with urlopen(BASE+name,timeout=30) as res:
            b=res.read(110000)
    else:
        b=(root/name).read_bytes()
    if sha256(b).hexdigest()!=SHA[name]:
        raise ValueError(f"source hash mismatch: {name}")
    return json.loads(b) if name.endswith(".json") else b.decode()


# Exactly the inputs a router sees. No row id, fold id, second cache, target bit or payoff.
def archive_router_inputs(row, q, h):
    present=h["codebooks"][row["fold"]]["1"]
    assert type(row["cache1"]) is int and 0<=row["cache1"]<2 and q in (0,1,2)
    assert len(present)==2 and all(len(v)==3 and all(type(x) is int and x in (0,1) for x in v) for v in present)
    return {"encoded_prefix":str(row["cache1"]), "query_index":q,
            "codebook":tuple(tuple(v) for v in present),"offers":("minus","plus")}


def fixed_router(p):
    # Can ignore available bits. No fitted held accuracy is used for choosing minus.
    return p["offers"][0]


def typed_router(p):
    return p["offers"][p["codebook"][int(p["encoded_prefix"])][p["query_index"]]]


COMMON={"pre_query_cache_bits":1,"fixed_target_iq_samples":1,"candidate_pilot_reads_max":1,
        "train_context":"same-capture prefit one-bit codebook, frozen and shared",
        "stage":"logged passive replay; routing only","pre_query_truth_visible":False}


def violations(description):
    return sorted(k for k,v in COMMON.items() if description.get(k)!=v)


def replay(h,t,route,src):
    assert set(h)=={"query_ids","codebooks","rows"} and h["query_ids"]==[0,1,2]
    assert set(t)=={"window_order","rows"} and t["window_order"]==["minus","plus"]
    assert "tr, te = fit(old, held, diff)" in route and "b = choose_book(tr, bits)" in route
    assert "msg = encode(te, b)" in route and "min(32,len(te))" in route
    assert "tx[:, 6:].real > 0" in src and "samples[:, 4:6] / tx[:, 4:6]" in src
    ix={r["id"]:r for r in t["rows"]}
    assert len(ix)==len(t["rows"])==len(h["rows"])==len({r["id"] for r in h["rows"]})
    assert set(ix)=={r["id"] for r in h["rows"]}
    G=defaultdict(Counter)
    for row in h["rows"]:
        assert set(row)=={"id","fold","cache1","cache2"}
        capture=row["fold"]
        if not re.fullmatch(r"f(433|708|2450)_snr(0|10|20)_QPSK",capture):
            continue
        z=ix[row["id"]]
        assert set(z)=={"id","target_positive_I","correct"}
        assert len(z["target_positive_I"])==len(z["correct"])==3
        for q in h["query_ids"]:
            p=archive_router_inputs(row,q,h)
            # Only frozen routing decisions are computed before scoring.
            acts=[p["offers"].index(f(p)) for f in (fixed_router,typed_router)]
            valid_pair=z["correct"][q]
            assert len(valid_pair)==2 and all(type(v) is int and v in (0,1) for v in valid_pair)
            assert type(z["target_positive_I"][q]) is int and z["target_positive_I"][q] in (0,1)
            a,b=[valid_pair[i] for i in acts]
            g=G[capture]
            g["questions"]+=1
            g["fixed_minus_correct"]+=a
            g["typed_onebit_correct"]+=b
            g["route_differs"]+=acts[0]!=acts[1]
            g["fixed_only_correct"]+=a==1 and b==0
            g["typed_only_correct"]+=a==0 and b==1
            # Explicitly outside the common budget:
            g["two_bit_correct_not_comparable"]+=valid_pair[h["codebooks"][capture]["2"][row["cache2"]][q]]
            g["score_oracle_not_comparable"]+=max(valid_pair)
    assert len(G)==9 and all(x["questions"]==96 for x in G.values())
    total={key:sum(x[key] for x in G.values()) for key in sorted(set().union(*(set(x) for x in G.values())))}
    assert total["questions"]==864
    assert total["typed_onebit_correct"]-total["fixed_minus_correct"]==total["typed_only_correct"]-total["fixed_only_correct"]
    check={"fixed_minus_on_shared_inputs":violations(COMMON),
           "typed_onebit_on_shared_inputs":violations(COMMON),
           "invalid_native_two_bit_comparison":violations(COMMON|{"pre_query_cache_bits":2}),
           "invalid_hindsight_utility_comparison":violations(COMMON|{"pre_query_truth_visible":True}),
           "invalid_count_selected_pilot_but_omit_target":violations(COMMON|{"fixed_target_iq_samples":0}),
           "invalid_label_replay_as_live":violations(COMMON|{"stage":"fresh acquisition"})}
    assert check["invalid_native_two_bit_comparison"]==["pre_query_cache_bits"]
    assert check["invalid_hindsight_utility_comparison"]==["pre_query_truth_visible"]
    assert len(check["invalid_count_selected_pilot_but_omit_target"])==1
    return {
        "scope":"paired role-matched offers/cache at routing stage only, not old full pipelines or a classical/host showdown",
        "source_sha256":SHA,
        "rights_per_question":COMMON,
        "documented_old_encoder_samples":{"unknown_complex_symbols":[16,20,24],"known_reference":[0]},
        "shared_new_target_sample_positions":[135,167,199],
        "optional_pilot_positions":[126,127],
        "old_prefix_samples_or_decoder_IQ_emitted_in_this_archive":False,
        "selection_uses_logged_outcomes":False,
        "new_arm_predictions_from_a_host":0,
        "evidence_or_qualified_abstention_scored_from_archive":False,
        "unable_to_certify":"raw old sample equality between original pipelines, post-read payload receipts, and any model host outcome",
        "cttc_group_counts":G,"cttc_total":total,
        "envelope_comparability_checks":check,
    }


if __name__=="__main__":
    parser=ArgumentParser()
    parser.add_argument("--inputs",type=Path,help="folder with four pinned source files (default directly fetches them)")
    a=parser.parse_args()
    out=replay(*(load(n,a.inputs) for n in SHA))
    print(json.dumps(out,indent=2,sort_keys=True))
