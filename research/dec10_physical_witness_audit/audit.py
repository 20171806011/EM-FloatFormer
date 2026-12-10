"""Check two pinned public archive slices. No network, SDKs or host use."""
import hashlib
import io
import json
import sys
import zipfile
from pathlib import Path

import fastparquet

PORTNER = "9e36612b6769ade7d96349ad0a4b42d18eac25fb018e03c769e4fdca2e8d42aa"
MCPD = "332dbb01d6e905717cd3c7bffb4f3b7dc09e21a121897358c6afedffd6bdd52d"

def sha(blob):
    return hashlib.sha256(blob).hexdigest()

def pinned(path, digest):
    b = path.read_bytes()
    assert sha(b) == digest, path.name
    return zipfile.ZipFile(io.BytesIO(b)), len(b)

def portner(path):
    z, size = pinned(path, PORTNER)
    names = ["methodology/meta.parquet", "methodology/csi.parquet"]
    raw = {n: z.read(n) for n in names}
    meta, data = (fastparquet.ParquetFile(io.BytesIO(raw[n])) for n in names)
    a = meta.to_pandas()
    b = data.to_pandas(columns=["meta_id", "timestamp", "sequence_number"])
    d = b.merge(a, on="meta_id", validate="many_to_one")
    assert len(d) == len(b) == 11880 and len(a) == 16
    assert set(a.modified_idx) == {-16} and set(a.scale) == {2}
    assert all(a.campaign_name == "methodology") and all(a.schedule_name == "idx_16_run")
    assert not d.duplicated(["collection_name", "receiver_name", "sequence_number"]).any()
    groups = {}
    for phase, group in d.groupby("collection_name", sort=True, observed=True):
        by_rx = {str(k): set(map(int, r.sequence_number)) for k,r in
                 group.groupby("receiver_name", observed=True)}
        pair = group[group.receiver_name=="iwl5300"].merge(group[group.receiver_name=="x310"],
            on="sequence_number", suffixes=("_iwl", "_x310"), validate="one_to_one")
        assert (pair.filter_frame_iwl == pair.filter_frame_x310).all()
        first = pair.sort_values("sequence_number").iloc[0]
        witness = {name: str(first[name]) for name in
            ("meta_id_iwl", "meta_id_x310", "timestamp_iwl", "timestamp_x310", "filter_frame_iwl")}
        witness["sequence_number"] = int(first.sequence_number)
        groups[str(phase)] = {"receiver_packet_key_counts": {k: len(v) for k,v in by_rx.items()},
            "shared_keys_all_8": len(set.intersection(*by_rx.values())),
            "keys_seen_anywhere": len(set.union(*by_rx.values())),
            "iwl5300_x310_common_keys": len(pair),
            "iwl5300_x310_in_run_same_filter": True,
            "example_lowest_joined_sequence": witness}
    warm, run = (d[d.collection_name==row] for row in ("idx_16_run_warmup", "idx_16_run_run"))
    reuse = set(map(int, warm.sequence_number)).intersection(map(int, run.sequence_number))
    assert len(reuse) == 500
    return {"archive_sha256": PORTNER, "archive_bytes":size,
        "members": {n: {"bytes":len(bl), "sha256":sha(bl)} for n,bl in raw.items()},
        "parquet_original_key_lists": {"meta":meta.columns, "csi":data.columns},
        "join_key": ["collection_name", "sequence_number"],
        "auxiliary_check_same_filter_frame_for_named_pair": True,
        "campaign_name": "methodology", "schedule_name": "idx_16_run",
        "distinct_reported_modified_idx": [-16], "distinct_reported_scale": [2],
        "n_rows": len(d), "n_receiver_collection_meta_rows":len(a),
        "sequence_values_reused_across_warmup_and_run":len(reuse),
        "both_arms": ["iwl5300", "x310"], "groups":groups}

def iqs(z):
    n=complex(z)
    a,b = int(n.real),int(n.imag)
    assert (a,b)==(n.real,n.imag) and max(abs(a),abs(b)) < 100000
    return a,b

def mcpd(path):
    z,size=pinned(path,MCPD)
    raw=[]
    total=0
    skipped=sorted(n for n in z.namelist() if "/data/interfered/" in n and n.endswith(".json"))
    for i in (1,2,3):
        name=f"dataset_MCPD_TWCFR/data/raw/setup_{i}.json"
        blob=z.read(name)
        doc=json.loads(blob)
        obs=doc["measurements"]
        indices=[r["measurement_index"] for r in obs]
        assert indices==list(range(doc["measurements_count"]))
        n=0
        for row in obs:
            assert sorted(row)==["init","measurement_index","ref","twcfr"]
            assert all(len(row[field])==160 for field in ("init","ref","twcfr"))
            for init, ref, c in zip(row["init"],row["ref"],row["twcfr"],strict=True):
                a,b=iqs(init)
                x,y=iqs(ref)
                assert (a*x+b*y,b*x-a*y)==iqs(c)
                n+=1
        total+=n
        raw.append({"key":name,"bytes":len(blob),"sha256":sha(blob),
                    "setup_distance_m":doc["true_distance"],"measurements":len(obs),
                    "frequency_step_hz":doc["freq_step"],"raw_top_level_fields":sorted(doc),
                    "raw_fields":sorted(obs[0]),"first_last_measurement_index":[indices[0],indices[-1]],
                    "exact_derived_tones":n})
    assert total==152000
    return {"archive_sha256":MCPD,"archive_bytes":size,"raw":raw,
            "tone_checks":total,"excluded_interfered_keys":skipped}

def main(root):
    print(json.dumps({"portner_4tu_v4":portner(root/"methodology.zip"),
                      "morano_zenodo_18153931":mcpd(root/"dataset_MCPD_TWCFR.zip"),
                      "physical_gate":"BLOCKED_NO_INSTRUMENT_PROVENANCE",
                      "native_host_run":False},indent=2,sort_keys=True))

if __name__=="__main__":
    main(Path(sys.argv[1]))
