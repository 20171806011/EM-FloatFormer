"""Provenance audit on two reprocessings of one pinned BRAMS archive."""
import argparse,collections,hashlib,json,pathlib
from urllib.request import urlopen

ROOT="https://raw.githubusercontent.com/20171806011/EM-FloatFormer/"
AGE="9e6f95f911f5d32b8d9b5ecc62fc131cc32a561b/research/dec07_brams_reference_age/"
PARENT="91925acd42a1de063383e5ae5256073826da9ac1/research/dec07_brams_timing/"
SRC={
 "local.json":(AGE+"results.json","b53e1eb52c25712a84ce78e802db545934f1a24a5e315756f9e41472bc717ed3"),
 "nominal.json":(AGE+"sensitivity.json","2a500e826eeba32cc8b329805af87ec08aea2a19517470ecd47be8096771b209"),
 "parent.json":(PARENT+"results.json","466932fbe4cddbd973c19feb02cb5c955ecfd585cec3f9f0a6bf8fb15b1e4e01"),
 "replay.py":(AGE+"replay.py","7e812d638b5846da59f0e9773c90b86476c3b219bbb5a016931bcb81f53b0b6d"),
 "parent_wav.py":(AGE+"parent_wav.py","e312612f4a0dab43b428a1590e18d572bdbffe8d31a951fec990f5298493cf5b")
}
T=tuple(range(130,271,5)); W=set(range(0,276,5)); AGES=(5,30,60,120)

def load(root,name,download):
    p=root/name; uri,sha=SRC[name]
    if p.exists():b=p.read_bytes()
    elif download:
        with urlopen(ROOT+uri,timeout=30) as res:b=res.read(100001)
    else:raise FileNotFoundError(p)
    if hashlib.sha256(b).hexdigest()!=sha:raise ValueError("source mismatch: "+name)
    if not p.exists():
        p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
    return json.loads(b) if name.endswith(".json") else b.decode()

def receipt(recording,receiver,window,processing,band,*,slice_digest=None):
    assert window is None or (len(window)==2 and window[0]<window[1])
    return {"recording":recording,"declared_receiver":receiver,"span_s_from_same_file_first_pps":window,
            "processing":processing,"band":band,"slice_digest":slice_digest}

def compare(a,b,requested_receiver=None):
    fa,fb=a["recording"],b["recording"]
    container=("unknown" if not fa or not fb else ("same_manifest_file_bytes" if fa==fb else "different_manifest_file_bytes"))
    ia,ib=a["span_s_from_same_file_first_pps"],b["span_s_from_same_file_first_pps"]
    supports="unknown"
    if container=="same_manifest_file_bytes" and ia is not None and ib is not None:
        if ia==ib:supports="same_recorded_window"
        elif ia[1]<=ib[0] or ib[1]<=ia[0]:supports="disjoint_windows_in_same_recording"
        else:supports="overlapping_windows_in_same_recording"
    aa,bb=a["slice_digest"],b["slice_digest"]
    exact_slice=("unknown" if not aa or not bb else ("same_declared_slice_content" if aa==bb else "different_declared_slice_content"))
    match="unknown" if requested_receiver is None or b["declared_receiver"] is None else (
        "declared_receiver_matches" if requested_receiver==b["declared_receiver"] else "declared_receiver_mismatch")
    return {"container":container,"recorded_support":supports,"slice_content":exact_slice,
            "same_declared_receiver":None if not a["declared_receiver"] or not b["declared_receiver"] else a["declared_receiver"]==b["declared_receiver"],
            "receiver_match_to_request":match,"same_processing":None if a["processing"] is None or b["processing"] is None else a["processing"]==b["processing"],
            "same_analysis_band":None if a["band"] is None or b["band"] is None else a["band"]==b["band"],"physical_state_equality":"unknown","stale_for_task":"unknown",
            "sample_noise_independence":"unknown","independent_acquisition":"unknown","live_read_reacquired":"not_observed_in_replay",
            "payload_copied_vs_recomputed":"unknown"}

def elig(bad_b,bad_c):
    valid=W-(set(bad_b)|set(bad_c))
    return [t for t in T if {t,*(t-l for l in AGES)}<=valid]

def check(L,N,P,R,D):
    assert L["axis"]=="local_clock" and N["axis"]=="nominal"
    assert L["parent_commit"]==N["parent_commit"]=="91925acd42a1de063383e5ae5256073826da9ac1"
    assert all(tag in R for tag in ["endpoints=[ti,ti+5_000_000]","i,j=np.rint(bounds).astype(int)",
               "s=x[i:j]*np.hanning(j-i)","local_rate=(bounds[1]-bounds[0])/5. if nominal_rate is None else nominal_rate",
               "a=extract(x,pps,bc,rate if nominal_axis else None)",
               "assert m[\"sha256\"]==digest","for t0 in [t]+[t-lag for lag in AGES]",
               "pieces[t]=(tone(p,f,bc),tone(p,f,bc+CALIBRATION_MINUS_BEACON_HZ))"])
    assert "hashlib.sha256(d).hexdigest()" in D and "np.diff(pps,axis=0)>0" in D
    sources={(e["event"],s):x for e in P for s,x in e["sources"].items()}
    assert len(sources)==39 and len({x["sha256"] for x in sources.values()})==39
    lf={(x["event"],x["station"]):x for x in L["files"]}
    nf={(x["event"],x["station"]):x for x in N["files"]}
    assert lf==nf and set(lf)==set(sources) and L["potential_targets"]==N["potential_targets"]==len(T)*len(lf)
    n=collections.Counter(x["n"] for x in lf.values())
    witness=lf["166","BEHASS_SYS001"]
    assert (witness["n"],witness["valid_beacon_bins"],witness["valid_calibrator_bins"])==(1,40,56)
    masks=[
      [35,50,70,75,90,125,130,140,165,175,195,200,205,210,235,255],
      [0,45,50,75,95,105,120,125,140,145,155,175,190,210,250,270]]
    keeps=[]
    for m in masks:
        assert len(W-set(m))==witness["valid_beacon_bins"] and not set(m)-W
        a=elig(m,[])
        assert len(a)==witness["n"] and len(W)==witness["valid_calibrator_bins"]
        keeps.append(a)
    assert keeps==[[220],[230]]
    recv="BEHUMA_SYS001"; source=sources["79",recv]
    assert lf["79",recv]["n"]==len(T)
    f=source["sha256"]
    here=receipt(f,recv,(130,135),"local_clock","calibrator")
    cases={
      "same_window_axis_change":compare(here,receipt(f,recv,(130,135),"nominal","calibrator"),recv),
      "same_window_other_tone":compare(here,receipt(f,recv,(130,135),"local_clock","beacon"),recv),
      "same_capture_older_window":compare(here,receipt(f,recv,(10,15),"local_clock","calibrator"),recv),
      "unknown_parent_or_span":compare(here,receipt(None,None,None,None,None),recv)}
    other=sources["79","BEDINA_SYS001"]
    assert source["nominal_beacon_if_hz"]==other["nominal_beacon_if_hz"]==1000
    cases["same_configured_if_different_station"]=compare(here,receipt(other["sha256"],"BEDINA_SYS001",(130,135),"nominal","calibrator"),recv)
    def mean(A,method):return A["summaries"]["ALL"]["120"]["by_method"][method]["mean_hz"]
    return {"hash_pins":{k:v for k,(_,v) in SRC.items()},
      "recording_sources":len(sources),"distinct_manifest_WAV_hashes":len({x["sha256"] for x in sources.values()}),
      "scheduled_target_pairs":L["potential_targets"],"same_published_file_counters":True,
      "eligibility_parent_histogram":n,"eligible_each_axis":sum(x["n"] for x in lf.values()),
      "certain_shared_full_eligible_rows":n[len(T)]*len(T),
      "intersection_bounds_from_counts_only":[sum(max(0,2*x["n"]-len(T)) for x in lf.values()),sum(x["n"] for x in lf.values())],
      "partial_count_counterexample":{"scope":"hypothetical valid-bin masks matching this archived row's published counters only",
        "parent":witness,"missing_beacon_offsets":masks,"eligible_target_offsets":keeps},
      "pooled_old_120s_mean_hz":{"local_clock":mean(L,"old_calibrator"),"nominal":mean(N,"old_calibrator")},
      "pooled_current_reference_mean_hz":{"local_clock":mean(L,"fresh_calibrator"),"nominal":mean(N,"fresh_calibrator")},
      "receipt_cases":cases}

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--inputs",type=pathlib.Path,default=pathlib.Path(__file__).parent/"upstream")
    p.add_argument("--download",action="store_true",help="Only retrieve small pinned text artifacts.")
    a=p.parse_args()
    print(json.dumps(check(*(load(a.inputs,name,a.download) for name in SRC)),indent=2,sort_keys=True))
