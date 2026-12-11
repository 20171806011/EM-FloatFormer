"""NIST TN 2237: protocol/collection-level identifiability check; opens no I/Q.
Python 3 stdlib and curl. No inputs other than the five named public CSV sidecars and
their checksums. Results describe prescribed experiment condition, never burst labels.
"""
import csv, hashlib, io, itertools, json, pathlib, re, subprocess

BASE = "https://data.nist.gov/od/ds/ark:/88434/mds2-2731/"
# (file stem, receiver location, prescribed BT stream, Wi-Fi requested load in Mbps)
# TN 2237, sections 2, 3.2-3.4 (load = target, not measured per-capture throughput).
DESIGN = [
    ("2_4ghz_indoor", "indoor", False, 50),
    ("2_4ghz_outdoor", "outdoor", False, 50),
    ("5ghz_indoor", "indoor", False, 50),
    ("5ghz_outdoor", "outdoor", False, 50),
    ("2_4ghz_bluetooth", "outdoor", True, 30),
]

def get(name):
    assert name in {s + suff for s, *_ in DESIGN for suff in (".csv", ".csv.sha256")}
    return subprocess.check_output(["curl", "-fsSL", "--retry", "2", "--max-time", "30",
                                   "--max-filesize", "16384", BASE+name])

def main():
    rows=[]
    for stem, location, bt, load in DESIGN:
        name=stem+".csv"
        data=get(name)
        tie=re.fullmatch(r"([A-Fa-f0-9]{64})(?:\s+[^\r\n]*)?\s*",get(name+".sha256").decode().strip())
        digest=hashlib.sha256(data).hexdigest()
        if not tie or tie.group(1).lower()!=digest: raise RuntimeError("checksum mismatch "+name)
        meta={x["Property"].strip(): x["Value"].strip() for x in csv.DictReader(io.StringIO(data.decode("utf-8-sig")))}
        rows.append(dict(metadata_file=name,bytes=len(data),sha256=digest,frequency_hz=int(meta["Center Frequency"]),
                         rate_hz=int(meta["Sampling Rate"]),gain_db=int(meta["Receive Gain"]),
                         receiver_location=location, prescribed_bluetooth=bt, target_wifi_mbps=load,
                         reported_captures=180,sidecar_fields=sorted(meta)))
    pos=[x for x in rows if x["prescribed_bluetooth"]]; neg=[x for x in rows if not x["prescribed_bluetooth"]]
    splits=valid=0
    for mask in itertools.product([False,True],repeat=len(rows)):
        if not (any(mask) and not all(mask)): continue
        splits+=1
        def labels(side): return {x["prescribed_bluetooth"] for x,l in zip(rows,mask) if l==side}
        valid+=len(labels(True))==len(labels(False))==2
    def match(keys):
        return [(p["metadata_file"],n["metadata_file"]) for p in pos for n in neg if all(p[k]==n[k] for k in keys)]
    keys=["frequency_hz","rate_hz","receiver_location"]
    obj=dict(kind="protocol support, not measured waveform/event performance",rows=rows,
             exhaustive_nonempty_ordered_wholefile_splits=splits,both_conditions_each_side=valid,
             exact_design_matched_pairs_preload=match(keys),exact_design_matched_pairs_with_load=match(keys+["target_wifi_mbps"]),
             indoor_prescribed_positive_groups=sum(x["receiver_location"]=="indoor" for x in pos),
             official_protocol="https://doi.org/10.6028/NIST.TN.2237",official_dataset="https://doi.org/10.18434/mds2-2731")
    assert (splits,valid)==(30,0) and len(match(keys))==1 and not match(keys+["target_wifi_mbps"])
    print(json.dumps(obj,ensure_ascii=False,sort_keys=True,indent=2))
if __name__=="__main__": main()
