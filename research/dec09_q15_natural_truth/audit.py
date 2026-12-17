"""Natural event optical truth versus RF association, using archives only."""
import argparse,ast,csv,hashlib,json,pathlib
from fractions import Fraction
from datetime import datetime,timedelta
from urllib.request import urlopen

ROOT="https://raw.githubusercontent.com/20171806011/EM-FloatFormer/"
FULL="e9c3749152f18dce7e87f056072eaf0574ad96ba/research/dec08_brams_full_search/"
PARENT="91925acd42a1de063383e5ae5256073826da9ac1/research/dec07_brams_timing/"
PINS={
 "events.csv":(PARENT+"events.csv","9c0b97b4b6edd966eb73c3fc1c94619e7b322e47510aa3e678d0f8db39268591"),
 "fetch.py":(PARENT+"fetch.py","79468db748c2111d23e1971d4a6cc3c05904e0a51874a82d9002d0477b03adbc"),
 "timing-replay.py":(PARENT+"replay.py","9ac80dbd83967bae0f6737328f0c64b7d3fbd5be9e642299d3ec40901406d7a0"),
 "timing-results.json":(PARENT+"results.json","466932fbe4cddbd973c19feb02cb5c955ecfd585cec3f9f0a6bf8fb15b1e4e01"),
 "search_replay.py":(FULL+"search_replay.py","d1afd3113f648b5452fdf172eda7e3ccc14d4511c2317ad1f9c7df411206e01d"),
 "full-results.json":(FULL+"results.json","94e3f41d17e7bdeae86339e583f8a7874b5add4270ac96f2d06cc6a7c7e79d70")
}
# Only the event, date, and time fields transcribed from primary CAMS Table 1.
CAMS={"79":"2020-07-29T23:14:00","105":"2020-07-29T23:36:28","188":"2020-07-30T00:51:27",
      "477":"2020-07-30T22:07:59","532":"2020-07-30T23:03:23","92":"2022-03-23T00:44:00",
      "39":"2022-04-27T22:28:05","49":"2022-04-27T23:07:25","57":"2025-01-31T20:33:55",
      "166":"2025-01-31T23:36:28"}
TABLE1="https://doi.org/10.1029/2025RS008305"

def get(root,f,download):
    local_name="timing_replay.py" if f=="timing-replay.py" else f
    p=root/local_name; rel,sha=PINS[f]
    if p.exists(): b=p.read_bytes()
    elif download:
        with urlopen(ROOT+rel,timeout=30) as res:b=res.read(50000)
    else:raise FileNotFoundError(p)
    if hashlib.sha256(b).hexdigest()!=sha:raise ValueError("hash mismatch: "+f)
    if not p.exists():
        p.parent.mkdir(exist_ok=True,parents=True);p.write_bytes(b)
    return json.loads(b) if f.endswith(".json") else b.decode()

def literal(code,name):
    for node in ast.parse(code).body:
        if isinstance(node,ast.Assign) and len(node.targets)==1 and isinstance(node.targets[0],ast.Name) and node.targets[0].id==name:
            return ast.literal_eval(node.value)
    raise ValueError("producer constant not present: "+name)

def frac(q):return {"exact":str(q),"float":float(q)}

def clock_match(N,n):
    if n==0:return Fraction(0)
    slots=[i*N//n for i in range(n)]
    gaps=[(b-a)%N for a,b in zip(slots,slots[1:]+slots[:1])] if n>1 else [N]
    assert min(gaps)>=16
    # Rotation-invariant expected match: place the contiguous 33-frame target at
    # positions 0...32 while the schedule receives a uniform cyclic shift.
    phases={ (r-s)%N for r in range(33) for s in slots}
    return Fraction(len(phases),N)

def run(ev,fetch,timing_code,timing,search,full):
    times={r["event"]:r["utc"] for r in csv.DictReader(ev.splitlines())}
    assert times==CAMS and all(datetime.fromisoformat(x).microsecond==0 for x in times.values())
    assert all(s in fetch for s in ('t-timedelta(seconds=36)','t+timedelta(seconds=36)',
                                   'int(r["precise_start"])<=start','int(r["precise_end"])>=end',
                                   'f"data/{event}_{s}.wav"'))
    sh=literal(timing_code,"SHAM")
    assert sh==[-24,-16,-8,8,16,24] and "offsets=[0]+SHAM" in timing_code
    assert "us=reference+CENTERS*1e6" in timing_code
    assert literal(search,"STEP")==125000
    assert all(s in search for s in ('near=ds[abs(ds)<=2]','far=abs(ds)>4','ts[0]<r-4e6 and ts[-1]>r+4e6',
                                    'if not used or p-used[-1]>=16:', '(begin//STEP+2)*STEP'))
    time={r["event"]:r for r in timing}
    blocks={r["event"]:r for r in full["blocks"]}
    f=full["results"]["48"]["strongest"]
    obs={r["event"]:r for r in f["folds"]}
    assert set(time)==set(blocks)==set(obs)==set(times)
    n_files=sum(len(s["sources"]) for s in time.values())
    assert n_files==39
    hashes={x["sha256"] for s in time.values() for x in s["sources"].values()}
    assert len(hashes)==39
    exp_hits=Fraction(0); exp_off=Fraction(0)
    ev_rows=[]
    for e,utc in times.items():
        t=datetime.fromisoformat(utc); present=blocks[e]; model=obs[e]; b=time[e]
        assert present["stations"]==len(b["sources"])
        candidate=sorted(t+timedelta(seconds=i) for i in [0]+sh)
        pred=candidate[len(candidate)//2]
        off=Fraction(str(present["off_seconds"]))*8
        assert off.denominator==1
        N=int(off)+65
        n=model["triggers"];hits=model["hit"]
        near=n-model["off"]-model["border"]
        assert hits==int(near>0) and near>=0
        odds=clock_match(N,n); offsur=Fraction(n*(N-65),N)
        exp_hits+=odds;exp_off+=offsur
        ranked={k:{"strict_top":int(b[k]["strict_wins"]==len(sh)),
                    "relative_optical_db":b[k]["optical_db"]}
                for k in ("humain","strongest","two_station")}
        ev_rows.append({"event":e,"cams_optical_start_utc":utc,"receiver_count":len(b["sources"]),
            "centered_timestamp_only_hit":pred==t,"centered_numeric_rank":ranked,
            "full_search_total_scored_frames":N,"full_search_archived_alert_count":n,
            "full_search_archived_neighborhood_hit":hits,"full_search_archived_off_reference":model["off"],
            "full_search_clock_expected_neighborhood_hit":frac(odds),
            "full_search_clock_expected_off_reference":frac(offsur),
            "this_scan_trigger_independently_matched_to_RF_echo":None})
    assert sum(r["full_search_archived_off_reference"] for r in ev_rows)==f["off"]
    assert sum(r["full_search_archived_neighborhood_hit"] for r in ev_rows)==f["hits"]
    return {"optical_catalog_primary_source":TABLE1,"artifact_sha256":{a:h for a,(_,h) in PINS.items()},
            "optical_metadata_matches":len(ev_rows),"parent_station_files":n_files,"distinct_parent_hashes":len(hashes),
            "proof_scope":{"optical_object_and_reported_optical_start":"CAMS observational catalog",
                "optical_conditioned_file_selection":"BRAMS availability/selection is not RF truth",
                "nearby_radio_trigger":"timestamp association only",
                "independent_RF_echo_identity":"not exported for any of these detector triggers",
                "off_reference_verified_negative":"not exported",
                "population_precision_recall":"not evaluable from this sample"},
            "centered":{"events":len(ev_rows),
                "featureless_timestamp_only_hits":sum(x["centered_timestamp_only_hit"] for x in ev_rows),
                "radio_strict_top":{a:sum(x["centered_numeric_rank"][a]["strict_top"] for x in ev_rows)
                                   for a in ("humain","strongest","two_station")}},
            "full_search":{"training_target_off_reference_per_hour":48,
                "archived_neighborhood_hits":f["hits"],"archived_off_reference_alerts":f["off"],
                "same_alert_count_clock_expected_hits":frac(exp_hits),"same_alert_count_clock_expected_off_reference":frac(exp_off)},
            "events":ev_rows}

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--inputs",type=pathlib.Path,default=pathlib.Path(__file__).parent/"upstream")
    p.add_argument("--download",action="store_true")
    a=p.parse_args()
    print(json.dumps(run(*(get(a.inputs,name,a.download) for name in PINS)),indent=2,sort_keys=True))
