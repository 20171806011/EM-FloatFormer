"""Audit support for prospective one-read policies without accessing waveforms."""
import argparse,collections,hashlib,json,re,pathlib
from urllib.request import urlopen

BASE="https://raw.githubusercontent.com/20171806011/EM-FloatFormer/ec55c0e41d31148d236a37461aff4e0a0fe74fe9/research/stage9a/"
SHA={"routing_host.json":"4bc092f7c17713de180a8106ebc114744c4da93e3c7a2099223c9a2316509f1a",
     "routing_truth.json":"9f3c72be83e780eeca5fb5639509b53982990bbaf7fa8ef2274dec67e6a454e8",
     "routing.py":"26cb2b8573db3a3f5831b42bc9c6cf36b2e0709efc799732ed8e45f9e2db05db",
     "routing_data.py":"2e91956e5c625527ddf00d6bfefc988dcf70957bdfc693b6c2b05bc7a291355d"}

def load(root,name,download):
    p=root/name
    if p.exists():b=p.read_bytes()
    elif download:
        with urlopen(BASE+name,timeout=30) as res:b=res.read(110000)
    else:raise FileNotFoundError(p)
    if hashlib.sha256(b).hexdigest()!=SHA[name]:raise ValueError("archive hash mismatch: "+name)
    if not p.exists():
        p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
    return json.loads(b) if name.endswith(".json") else b.decode()

def audit(host,truth,route,src):
    assert set(host)=={"query_ids","codebooks","rows"} and host["query_ids"]==[0,1,2]
    assert set(truth)=={"window_order","rows"} and truth["window_order"]==["minus","plus"]
    ix={r["id"]:r for r in truth["rows"]}
    assert len(ix)==len(truth["rows"]) and {r["id"] for r in host["rows"]}==set(ix)=={r["id"] for r in truth["rows"]}
    assert len(ix)==len(host["rows"])
    assert all(re.fullmatch("[0-9a-f]{16}",r) for r in ix)
    G=collections.defaultdict(list)
    for h in host["rows"]:
        assert set(h)=={"id","fold","cache1","cache2"}
        k=h["fold"]; assert k in host["codebooks"]
        assert set(host["codebooks"][k])=={"1","2"}
        for b in (1,2):
            book=host["codebooks"][k][str(b)]
            assert len(book)==2**b and type(h[f"cache{b}"]) is int and 0<=h[f"cache{b}"]<2**b
            assert all(len(r)==3 and all(type(x)is int and x in (0,1) for x in r) for r in book)
        t=ix[h["id"]]
        assert set(t)=={"id","target_positive_I","correct"}
        assert len(t["target_positive_I"])==len(t["correct"])==3
        assert all(type(x)is int and x in (0,1) for x in t["target_positive_I"])
        assert all(len(x)==2 and all(type(v)is int and v in (0,1) for v in x) for x in t["correct"])
        G[k].append(t["correct"])
    assert len(G)==11 and all(len(x)==32 for x in G.values())
    cttc={k:v for k,v in sorted(G.items()) if re.fullmatch(r"f(433|708|2450)_snr(0|10|20)_QPSK",k)}
    assert len(cttc)==9
    # Inspect pinned code as text only, never import or run the producer.
    assert "tr, te = fit(old, held, diff)" in route
    assert "b = choose_book(tr, bits)" in route and "msg = encode(te, b)" in route
    assert "min(32,len(te))" in route
    assert "lo, hi in [(0, 160_000), (334_096, 455_000)]" in src
    assert "yield a[\"capture_id\"], splits" in src
    assert "tx[:, 6:].real > 0" in src and "samples[:, 4:6] / tx[:, 4:6]" in src
    names={(0,0):"neither_correct",(1,0):"minus_only",(0,1):"plus_only",(1,1):"both_correct"}
    total=collections.Counter()
    summaries={}
    for k,held in cttc.items():
        train=[row for c,L in cttc.items() if c!=k for row in L]
        by_q=[]
        agg=collections.Counter()
        for q in range(3):
            n=len(held)
            train_minus=sum(v[q][0] for v in train)
            train_plus=sum(v[q][1] for v in train)
            fixed=int(train_plus>train_minus)
            C=collections.Counter(names[tuple(v[q])] for v in held)
            z={"queries":n,"both_correct":C["both_correct"],"neither_correct":C["neither_correct"],
               "minus_only":C["minus_only"],"plus_only":C["plus_only"],
               "other_captures_fixed_correct":sum(v[q][fixed] for v in held),
               "descriptive_held_best_fixed_correct":C["both_correct"]+max(C["minus_only"],C["plus_only"]),
               "descriptive_two_outcome_oracle_correct":n-C["neither_correct"]}
            agg.update(z)
            by_q.append({"query":q,"fixed_from_other_captures":truth["window_order"][fixed],
                         "training_pairs":len(train),"training_window_success":[train_minus,train_plus],**z})
        total.update(agg); summaries[k]={"held_capture_rows":len(held),"per_query":by_q,"totals":agg}
    return {"pinned_sha256":SHA,"panel_sizes":{k:len(v) for k,v in sorted(G.items())},
            "public_pretruth_fields":["id","fold","cache1","cache2"],
            "separate_adjudication_fields":["id","target_positive_I","correct"],
            "support":{
              "paired_logged_distinct_pilots_with_separate_payload_truth":True,
              "within_capture_fit_held_packet_replay":True,
              "strict_held_capture_retraining_of_new_waveform_rule":False,
              "missing_strict_held_capture_predictor":"raw/independently precomputed prefix observables keyed to row, with group-clean training provenance; supplied caches use their own capture's training region",
              "actual_new_sensor_read_committed_prospectively":False,
              "missing_actual_fresh_read":"choice commit time and one subsequently acquired allowed sensor observation; the retained pair is two prior logged samples",
              "train_only_other_capture_fixed_baseline":True},
            "cttc":summaries,"cttc_total":total}

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--inputs",type=pathlib.Path,default=pathlib.Path(__file__).parent/"upstream")
    p.add_argument("--download",action="store_true")
    a=p.parse_args()
    out=audit(*(load(a.inputs,name,a.download) for name in SHA))
    print(json.dumps(out,indent=2,sort_keys=True))
