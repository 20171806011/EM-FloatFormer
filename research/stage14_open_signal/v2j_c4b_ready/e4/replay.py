"""Cold CPU entry-point replay; local logs plus one redacted JSON on stdout.

Only the pinned public upstream tree and CPU environment are needed. Optional
public-source checks use explicit --public, --metadata and --torch-metadata.
No launcher, token, signal file, network, installation, private model or GPU.
"""
from __future__ import annotations

import argparse
import copy
import hashlib
from importlib.util import find_spec
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(HERE))
import anchors
import serial
from anchors import require


def source_digest():
    """Implementation identity, separate from the log that records it."""
    code = {}
    for p in sorted(ROOT.rglob("*.py")):
        require(p.is_file() and not p.is_symlink(), "nonregular source")
        code[p.relative_to(ROOT).as_posix()] = hashlib.sha256(p.read_bytes()).hexdigest()
    return hashlib.sha256(serial.canon(code)).hexdigest()


def challenges(folder):
    events, files, count = serial.read(folder)
    # Deliberately recompute consistency fields for two corruptions, so the
    # semantic checks, not just the file hash chain, must reject the variant.
    def bad_mask(x):
        x["p01_paired.json"]["references"]["B"][0]["mask_sha256"] = "0"*64

    def bad_n(x):
        row = x["p01_paired.json"]["numerical"]["A"]["fixed"][1]["whole"]
        row["strict_margin"] = not row["strict_margin"]

    def alter(x, kind):
        if kind in ("mask", "margin"):
            (bad_mask if kind == "mask" else bad_n)(x)
            x["p01_before_W.json"]["paired_sha256"] = serial.sha(serial.canon(x["p01_paired.json"]))
        elif kind == "W":
            for place in ("page_01.json", "p01_after_W.json"):
                x[place]["gradient"]["grad_l2"] = 0
        elif kind == "twins":
            for place in ("page_01.json", "p01_before_W.json"):
                x[place]["controls"]["power_only"]["first_logits_sha256"][1] = "0"*64
        elif kind == "drift":
            x["page_01.json"]["freeze_after"]["host_sha256"] = "0"*64
        elif kind == "missing":
            del x["p01_before_W.json"]
        elif kind == "clock":
            x["summary.json"]["operations"] += 1
        elif kind == "actual":
            x["summary.json"]["real_4b_verified"] = True
    cases = ("mask","margin","W","twins","drift","missing","clock","actual")
    for kind in cases:
        changed = copy.deepcopy(files)
        alter(changed, kind)
        try:
            serial.validate(events, changed, count)
        except ValueError:
            continue
        raise ValueError("forged receipt accepted: " + kind)
    return len(cases)


def main(a):
    out = a.out.absolute()
    require(not out.is_relative_to(ROOT) and out.parent.is_dir(), "new output outside checkout")
    out.mkdir(mode=0o700, exist_ok=False)
    code = source_digest()
    log = []
    def run(tag, script, *args, stdlib=True, want=0, compare=None, stdin=None):
        job = out / tag
        job.mkdir(mode=0o700)
        env = dict(PATH=os.defpath, LC_ALL="C.UTF-8", HOME=str(job), TMPDIR=str(job),
                   HF_HUB_OFFLINE="1", HF_HUB_DISABLE_IMPLICIT_TOKEN="1",
                   HF_HUB_DISABLE_TELEMETRY="1", TOKENIZERS_PARALLELISM="false",
                   OMP_NUM_THREADS="1", MKL_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1",
                   CUDA_VISIBLE_DEVICES="")
        cmd = [sys.executable, "-I", "-B", *(["-S"] if stdlib else []), ROOT / script, *args]
        cp = subprocess.run(cmd, cwd=job, env=env, input=stdin, capture_output=True,
                            timeout=900, check=False)
        (job / "stdout").write_bytes(cp.stdout)
        (job / "stderr").write_bytes(cp.stderr)
        entry = dict(step=tag, exit=cp.returncode)
        log.append(entry)
        (out / "progress.json").write_bytes(serial.canon(log) + b"\n")
        require(cp.returncode == want, "unexpected status: " + tag)
        if compare:
            require((ROOT / compare).read_bytes() == cp.stdout, "nonidentical receipt: " + tag)
            entry["exact"] = compare
        if tag in {"e1-tests", "e3-tests"}:
            match = re.search(rb"Ran (\d+) tests?", cp.stderr)
            require(match and cp.stderr.rstrip().endswith(b"OK"), "tests: " + tag)
            entry["tests"] = int(match.group(1))
        return cp.stdout

    source_args, other, wheel_args = [], [], []
    if a.public:
        public = a.public.absolute()
        other = ["--public", public]
        if a.metadata:
            tf = Path(find_spec("transformers").origin).parent
            source_args = [*other, "--metadata", a.metadata.absolute(), "--transformers", tf]
    if a.torch_metadata:
        wheel_args = ["--torch-metadata", a.torch_metadata.absolute()]
    delivery = dict(scope="synthetic CPU, static public inputs, simulated guards",
                    source_sha256=code, stage_C="NOT_EVALUATED", real_4b_loaded=False,
                    billing_verified=False, live_allocation=False, CU_incurred=0,
                    python=sys.version.split()[0])
    for name, flags in (("default", []), ("web", ["--web"])):
        gate = json.loads(run(name, "run.py", *flags, want=78))
        require(gate["status"] == "NO_LAUNCH" and gate["live_rate"] is None and
                gate["runtime_requested"] is False and gate["live_balance"] is None and
                gate["live_cap_micro_cu"] is None, "native fail-closed boundary")
    run("mutually-exclusive", "run.py", "--web", "--fixture", want=2)
    run("no-local-cap", "run.py", "--web", "--cap", "20", want=2)
    run("no-native-e2", "e2/run.py", "--native", want=78)
    run("e3-tests", "run.py", "--self-test")
    delivery["anchors"] = json.loads(run("anchors", "e4/anchors.py", *source_args))
    delivery["challenges"] = json.loads(run("challenges", "e4/challenges.py", *other))
    delivery["dependencies"] = json.loads(run("wheels", "e4/wheels.py", *wheel_args, stdlib=False))
    headers = json.loads(run("e1-ranges", "e1/e1_validate.py", "--headers", compare="e1/headers.receipt.json"))
    require(headers["actual_headers_checked"] == 2 and headers["verified_whole_shards"] == 0,
            "range scope")
    if a.public:
        run("e1-public", "e1/e1_validate.py", *other)
        run("e1-meta", "e1/e1_validate.py", "--meta", public, stdlib=False, compare="e1/meta.receipt.json")
    run("e1-tests", "e1/test_e1.py", stdlib=False)
    run("e1-tiny", "e1/e1_validate.py", "--tiny", stdlib=False, compare="e1/tiny.receipt.json")
    raw = run("e2", "e2/run.py", "--fixture", stdlib=False)
    delivery["E2"] = json.loads(run("e2-verify", "e2/verify.py", stdin=raw, compare="e2/summary.json"))
    parent = anchors.BASE / "v2j_c_cpu_cache_fork/host"
    for name, opts in (("standalone", []), ("serial", ["--expand", "--public-host", parent])):
        folder = out / (name + "-events")
        reply = run(name, "run.py", "--fixture", "--out", folder, *opts, stdlib=False)
        require(json.loads(reply) == json.loads((folder / "summary.json").read_bytes()),
                "runner and journal summaries differ")
        require(json.loads((folder / "e1_fixture.json").read_bytes()) ==
                json.loads((ROOT / "e1/tiny-e2.receipt.json").read_bytes()), "E1 handoff")
        delivery[name] = serial.verify(folder)
        delivery[name]["forged_receipts_rejected"] = challenges(folder)
    require(code == source_digest(), "source changed during replay")
    delivery["steps"] = log
    blob = json.dumps(delivery, indent=2, sort_keys=True, allow_nan=False) + "\n"
    (out / "redacted.json").write_text(blob)
    print(blob, end="")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--public", type=Path)
    p.add_argument("--metadata", type=Path)
    p.add_argument("--torch-metadata", type=Path)
    args = p.parse_args()
    if args.metadata and not args.public:
        p.error("--metadata needs --public")
    main(args)
