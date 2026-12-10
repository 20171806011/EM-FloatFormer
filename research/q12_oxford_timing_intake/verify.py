#!/usr/bin/env python3
"""Deterministic intake replay and optional checksum inspection of three SDK files."""
import argparse
from fractions import Fraction
from hashlib import sha1, sha256
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent

def verdict(evidence):
    # These tokens summarize signed/externally reviewed certificates, not status flags
    # to be set by the scorer under test. This script checks no hardware certificate.
    required = {
        "label_independent_radar_free": "certified",
        "old_vs_new_timing_independent_bound": "certified",
        "label_motion_uncertainty_envelope": "registered",
        "trajectory_independent_of_train_hold_graph": "audited",
        "whole_traversal_prelocked": "registered",
    }
    missing = [k for k, expected in required.items() if evidence.get(k) != expected]
    return ("NO_GO_PHYSICAL", missing) if missing else ("REVIEW_CERTIFICATE_CONTENT", [])

def accept_original_valid_byte(x):
    return type(x) is int and x == 255

def read_sdk(root, spec):
    files = {}
    for path, want in spec["files"].items():
        data = (root / path).read_bytes()
        assert sha256(data).hexdigest() == want["sha256"], path
        blob = b"blob "+str(len(data)).encode("ascii")+b"\0"+data
        assert sha1(blob).hexdigest() == want["git_blob"], path
        files[path] = data.decode("utf-8")
    scripts = (files["python/radar.py"], files["matlab/LoadRadar.m"])
    for code in scripts:
        assert re.search(r"radar_resolution\s*=.*?0\.0432",code)
        assert re.search(r"valid\s*=.*?==\s*255",code)
        assert re.search(r"encoder_size\s*=\s*5600",code)
    assert "requested_timestamps" in files["python/interpolate_poses.py"]

def run(sdk_checkout):
    r = json.loads((ROOT/"receipt.json").read_text(encoding="utf-8"))
    state, missing = verdict(r["public_gate_evidence"])
    assert r["result"] == state == "NO_GO_PHYSICAL" and len(missing)==5
    assert r["raw_or_held_data_bytes"]==0 and r["archive_opened"] is False
    assert sum(accept_original_valid_byte(i) for i in range(256))==1
    assert not any(accept_original_valid_byte(i) for i in (-1, None, True, 255.0, "255", 256))
    assert verdict({})[0] == "NO_GO_PHYSICAL"
    assert verdict({k:"same_UNIX_epoch" for k in missing})[0] == "NO_GO_PHYSICAL"
    mm = r["range_resolutions_um"]
    assert len(r["traversal_metadata_only"])==3
    assert all(t["scale_um"]==mm["sdk_pinned"] for t in r["traversal_metadata_only"])
    assert mm["overview_and_extension_paper"]-mm["sdk_pinned"]==600
    rel=Fraction(mm["overview_and_extension_paper"],mm["sdk_pinned"])-1
    assert rel==Fraction(1,72)
    d=Fraction(3000*(mm["overview_and_extension_paper"]-mm["sdk_pinned"]),10**6)
    assert d==Fraction(9,5)
    if sdk_checkout is not None:
        read_sdk(sdk_checkout,r["sdk"])
        print("First-party SDK: three raw SHA-256 and Git blob identities verified.")
    print(state, ", ".join(missing))
    print("Original-valid byte tests: 256 uint8 values and 6 invalid types/values.")
    print("Conditional scale change only: relative = 1/72 of 4.32 cm scale; 3000 equal spacings = 9/5 m difference.")
    print("No recording, held value, benchmark score or synchronization simulation was generated.")

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--sdk-checkout",type=Path)
    run(p.parse_args().sdk_checkout)

