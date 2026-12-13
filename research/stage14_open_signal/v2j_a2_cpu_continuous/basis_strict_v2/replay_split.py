"""Compare isolated v1/v2 validators using in-memory digest-only fixtures."""
import copy
import importlib.util
import json
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
import strict_compare as v2

V1="f950e8c05cdef8bb9c6ff71b50637ec21bfeb91fe58fab2cdd1ded42376d1204"


def verify_v1(path):
    manifest=v2.data(path/"SHA256SUMS",V1)
    names={}
    for line in manifest.decode("ascii").splitlines():
        h,name=line.split("  ")
        v2.data(path/name,h)
        names[name]=h
    v2.need(len(names)==8 and {p.name for p in path.iterdir()}==set(names)|{"SHA256SUMS"})
    return names


def replay(original,legacy):
    v2.need(sys.dont_write_bytecode and sys.flags.isolated and sys.flags.no_site)
    ref=v2.archived(original)
    verify_v1(legacy)
    spec=importlib.util.spec_from_file_location("sealed_v1",legacy/"strict_compare.py")
    v1=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(v1)
    rows=[]
    for key in ("q_r","q_s","q_m"):
        peer=copy.deepcopy(ref)
        peer["provenance"]["init_recon"][key]["sha256"]=v2.sha256(
                ("synthetic-metadata-only/"+key).encode()).hexdigest()
        old=v1.compare(ref,peer)
        new=v2.compare(ref,peer)
        v2.need(old["status"]=="CONSISTENT_METADATA_ONLY" and
                new["status"]=="BLOCKED_INCOMPATIBLE_EVIDENCE" and
                new["incompatible_rules"]==["INIT_FIXED_COLUMN_SPLIT"] and
                new["first_observed_byte_group"] is None)
        rows.append(dict(only_component_digest_changed=key,block_digest_changed=False,
                         old_status=old["status"],new_status=new["status"],
                         new_rules=new["incompatible_rules"]))
    v2.need(v2.archived(original)==ref and verify_v1(legacy) and "torch" not in sys.modules)
    return dict(original_sha256=v2.MANIFEST,strict_v1_sha256=V1,fixtures=rows,
                metadata_only=True,numerical_correctness_attested=False,weights_read=0,
                peer_measurements=0,cause="UNKNOWN",decision="NO_GO")


if __name__=="__main__":
    if len(sys.argv)!=3:
        raise SystemExit("Use python -I -B -S replay_split.py ORIGINAL STRICT_V1")
    print(json.dumps(replay(*[Path(v).resolve(strict=True) for v in sys.argv[1:]]),
                     indent=2,sort_keys=True))

