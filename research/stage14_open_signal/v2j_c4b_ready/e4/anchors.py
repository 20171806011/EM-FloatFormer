"""Independent, offline E4 anchors. Run from this directory in the parent checkout.

By default use only the public repository files. Optionally provide --public,
--metadata and --transformers together to repeat the upstream source check.
Never point this at a private model directory.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
BASE = HERE.parent.parent
RAW = BASE / "v2j_c_raw_index_review"
D5 = BASE / "v2j_d1_d5_public" / "D5"
PAIRED = BASE / "v2j_c_paired_cpu"
HASHES = {
    HERE / "PREFREEZE.md": "2c1ae007169cb5e8e4bc1bc8a5da63288a2124293c97d738f3c8dd804ad2575d",
    RAW / "inspect_public.py": "53446536223f3d12421f51e99e35b061ba2c727cad952dd969517a18b443eb64",
    RAW / "receipt.json": "5421bd845900354c2f59a97a673f220d47222417bb52c8dc48938c478b4d41fa",
    D5 / "d5.py": "73a4133ec711513860248b362030be430c5819f72e9bb2bb48f7a3f60b9871db",
    D5 / "results.txt": "aacfbb9c6d6808f462e8f739770eadc1d87bf284acbb983a369a4878cb15719a",
    PAIRED / "qwen.complete.lock.json": "878db28c8d38b9e2fa1489d408ea3e86ba1f9ed8494e65eb4136958d122041b1",
    PAIRED / "wheels.candidate.json": "159d04a17ea97f090011c4db5e7291ed58c8d9d46fd7a508ee3cd3b980ea4e6f",
    PAIRED / "tokens.json": "af7841ba08f670e9b5298413eb79699162c91905e7a6515330c944eecee9393d",
    BASE / "v2j_c_fork_followup/split/PROTOCOL.md": "ac6c4de872b5518f10f02e9b28a0ba75f864e34f52ef7aee7e216e3473a6afe8",
    BASE / "v2j_c_cpu_cache_fork/host/requirements-cpu.lock": "17050bcf2768e58069f906314736ad92d1b57ede1da6a194984dee17aec5fd9e",
}


def require(ok, label):
    if not ok:
        raise ValueError(label)


def verified(p):
    require(p.is_file() and p.resolve() == p.absolute() and
            hashlib.sha256(p.read_bytes()).hexdigest() == HASHES[p],
            "bad pinned path or digest: " + p.name)


def match_stdout(program, expected, *args):
    verified(program)
    verified(expected)
    with tempfile.TemporaryDirectory() as work:
        run = subprocess.run([sys.executable, "-I", "-B", "-S", program, *args],
                             env={"HOME": work, "PATH": os.defpath, "LC_ALL": "C.UTF-8"},
                             cwd=work, capture_output=True, timeout=60, check=False)
    require(run.returncode == 0 and run.stdout == expected.read_bytes() and not run.stderr,
            f"{program.name} did not reproduce the pinned receipt")
    return run.stdout


def d5():
    out = match_stdout(D5 / "d5.py", D5 / "results.txt").decode()
    rows = dict(re.findall(r"^(\w+)\s+([01]{8})$", out, re.MULTILINE))
    require(rows.pop("clean") == "00000000" and len(rows) == 13, "D5 rows")
    caught = lambda idx: {n for n, bits in rows.items() if any(bits[i] == "1" for i in idx)}
    require(caught([0]) == {"carry", "alias_live"} and len(caught([2, 4, 6])) == 13,
            "D5 coverage")
    require(rows["common_mask"][:2] == "00" and rows["common_read"][:2] == "00"
            and rows["alias_quiet"] == "00000010", "D5 shared-code blind spot")
    # Calculate the anchor directly, not by importing d5 or its score function.
    for tail, anchor in [((3,), (901, 146)), ((3, 7), (3827, 344)), ((11,), (6229, 442))]:
        tokens = (2, 13, 5, *tail)
        q = tokens[-1] + len(tokens) - 1
        pairs = [(x+i, 2*x+i) for i, x in enumerate(tokens) if i != 1]
        u = sum(k*v for k, v in pairs)
        require((q*u + sum(v for _, v in pairs), u) == anchor, "D5 hand score")
    return {"faults": len(rows), "order_only_detected": len(caught([0])),
            "hand_plus_state_plus_alias_detected": len(caught([2, 4, 6]))}


def raw_check(sources):
    extra = ["--sources", *sources, PAIRED] if sources else []
    raw = json.loads(match_stdout(RAW / "inspect_public.py", RAW / "receipt.json", *extra))
    require((raw["text"], raw["vision"], len(raw["mtp_names"])) == (426, 297, 15),
            "index groups")
    t = json.loads((PAIRED / "tokens.json").read_bytes())
    require([len(row) for row in t["ids"]] == [4, 5, 10, 1, 1]
            and t["ids"][-2:] == [[799], [1330]], "reference tokens")
    for p in (1, 4, 8, 16):
        n = 116*p
        require(raw["logical_schedule"][str(p)] == {
            "A_cursors": [n+5, n+6, n+7], "B_cursors": [n+10, n+11, n+12],
            "prefix": n, "logical_root_B": 51_904_512 + 32_768*n}, "4B geometry")
    return {"raw_index_replay": "exact", "public_sources_replayed": bool(sources),
            "real_weight_read": False, "geometry": "formula only"}


def screen(ref, got, *, logits):
    """Apply the prefrozen diagnostic to short synthetic control vectors only."""
    require(len(ref) == len(got) and len(ref) > 0, "vector length")
    require(all(math.isfinite(x) for a in (ref, got) for x in a), "nonfinite")
    diff = [b-a for a, b in zip(ref, got)]
    peak = max(map(abs, diff))
    nx, ny = math.hypot(*ref), math.hypot(*got)
    rms = nx / math.sqrt(len(ref))
    if rms < 2**-16:
        within = peak <= 2**-16
    else:
        rel, cos, bound = (1/32, .999, .5) if logits else (1/16, .998, 1.)
        within = (ny > 0 and math.hypot(*diff) <= rel*nx
                  and math.fsum(a*b for a, b in zip(ref, got)) >= cos*nx*ny
                  and peak <= bound*rms)
    if not logits:
        return within, None
    require(len(ref) >= 2, "top two needed")
    one, two = sorted(ref, reverse=True)[:2]
    return within and ref.index(one) == got.index(max(got)), one-two > 2*peak


def screen_tests():
    # Constant multiples isolate the relative threshold, not cosine or max/RMS.
    cases = [
        ([1., 1.], [1+1/32]*2, True, (True, False)),
        ([1., 1.], [1+1/32+2**-12]*2, True, (False, False)),
        ([1., 1.], [1+1/16]*2, False, (True, None)),
        ([1., 1.], [1+1/16+2**-12]*2, False, (False, None)),
        ([0., 0.], [2**-16, 0.], False, (True, None)),
        ([0., 0.], [2**-15, 0.], False, (False, None)),
        ([1., 1.-1/128], [1., 1.+1/128], True, (False, False)),
        ([1., 1.-1/64], [1., 1.-1/128], True, (True, False)),
        ([1., 1.-1/64], [1., 1.-3/256], True, (True, True)),
    ]
    for a, b, logits, expected in cases:
        require(screen(a, b, logits=logits) == expected, "N boundary")
    for bad in (math.nan, math.inf, -math.inf):
        try:
            screen([1., 0.], [1., bad], logits=True)
        except ValueError as e:
            require(str(e) == "nonfinite", "wrong error")
        else:
            raise ValueError("accepted nonfinite")
    return len(cases) + 3


def run(sources=()):
    for p in HASHES:
        verified(p)
    return {"pinned_files": len(HASHES), "d5": d5(), "upstream": raw_check(sources),
            "synthetic_screen_boundary_checks": screen_tests(), "launch": "NO_LAUNCH"}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for k in ("public", "metadata", "transformers"):
        cli.add_argument("--" + k, type=Path)
    paths = tuple(x.absolute() for x in vars(cli.parse_args()).values() if x)
    if len(paths) not in (0, 3):
        cli.error("supply all three source arguments together")
    print(json.dumps(run(paths), indent=2, sort_keys=True))
