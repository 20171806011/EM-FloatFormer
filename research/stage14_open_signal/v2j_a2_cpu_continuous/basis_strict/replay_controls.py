"""Reproduce two legacy acceptance gaps on digest-only fixtures, with no files written."""
import copy
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
import strict_compare as audit


def controls(path):
    # Only for the explicitly selected, checksum-pinned original release.
    audit.need(sys.dont_write_bytecode and sys.flags.isolated and sys.flags.no_site and
               not {"basis","compare","torch"}.intersection(sys.modules))
    ref=audit.archived(path)
    inventory={r.split("  ")[1] for r in (path/"SHA256SUMS").read_text("ascii").splitlines()}
    audit.need({p.name for p in path.iterdir()}==inventory|{"SHA256SUMS"})
    sys.path.insert(0,str(path))
    import compare as original
    audit.need(Path(original.__file__)==path/"compare.py" and
               Path(original.b.__file__)==path/"basis.py" and "torch" not in sys.modules)
    rows=[]
    for name,rule in (("changed_zero_count","DIAGONAL_TO_EXACT_ZERO_COUNT"),
                      ("changed_corrected_digest","Q_AND_SIGN_TO_CORRECTED_Q")):
        peer=copy.deepcopy(ref)
        if name=="changed_zero_count":
            peer["signs"]["exact_zero_on_diagonal"]+=1
        else:
            peer["stages"]["Q_corrected"]["sha256"]=hashlib.sha256(
                b"metadata-only negative control; no tensor present").hexdigest()
        old=original.compare(ref,peer)
        new=audit.compare(ref,peer)
        audit.need(old["status"]=="DIGEST_COMPARISON_ONLY" and
                   old["different_stage_digests"]==([] if name=="changed_zero_count"
                                                     else ["Q_corrected"]))
        audit.need(new["status"]=="BLOCKED_INCOMPATIBLE_EVIDENCE" and
                   new["incompatible_rules"]==[rule] and new["first_observed_byte_group"] is None
                   and new["cause"]=="UNKNOWN" and not new["new_admission"])
        rows.append(dict(fixture=name,legacy_status=old["status"],
                    legacy_different_stage_digests=old["different_stage_digests"],
                    strict_status=new["status"],strict_rules=new["incompatible_rules"],
                    strict_first_observed_byte_group=new["first_observed_byte_group"]))
    audit.need(audit.archived(path)==ref and "torch" not in sys.modules)
    return dict(frozen_manifest_sha256=audit.MANIFEST,fixtures=rows,metadata_only=True,
                windows_measurements=0,weights_read=0,cause="UNKNOWN",decision="NO_GO",
                original_release_unchanged=True)


if __name__=="__main__":
    if len(sys.argv)!=2:
        raise SystemExit("Use python -I -B -S replay_controls.py ORIGINAL_RELEASE")
    print(json.dumps(controls(Path(sys.argv[1]).resolve(strict=True)),sort_keys=True,indent=2))

