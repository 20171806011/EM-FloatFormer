#!/usr/bin/env python3
"""A2 synthetic-only process entry. Does not dispatch any R5 mode (including smoke)."""
from __future__ import annotations
import sys

CHILD = sys.argv[1:2] == ["_child"]
if CHILD:
    import resource
    resource.setrlimit(resource.RLIMIT_AS, (2_999_984_128, 2_999_984_128))
    if resource.getrlimit(resource.RLIMIT_AS) != (2_999_984_128, 2_999_984_128):
        raise SystemExit("RLIMIT_AS not bound")

from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from materialize_a2 import ROOT, BASE, HEAD, BASIS, code_root, need, require_base
require_base()
sys.path.insert(1, str(BASE))
import linux_guard as guard
if CHILD:
    proof = guard.activate(int(sys.argv[2]))

import argparse
import json
import os
import time
import tempfile
from types import SimpleNamespace
from unittest.mock import patch

import linux_control as ctl
from linux_distribution import external, regular, installed
from v2j_contract import bound_sources, canonical, digest, fingerprint, parse
from v2j_a import write_exclusive
from verify_a2 import verify, ACTION, WALL, REPORT


def manifest(args):
    require_base()
    return dict(head=HEAD, basis_sha256=BASIS, entry_sha256=code_root(),
                runtime=installed(args.wheel, args.packages), purpose=ACTION)


def worker(start_guard, ready, go):
    ctl.send_message(ready, start_guard)
    os.close(ready)
    msg = ctl.read_message(go)
    os.close(go)
    start = time.monotonic()
    need(msg["action"] == ACTION and msg["permit_sha256"] is None
         and set(msg["paths"]) == {"out", "wheel", "packages", "scratch"}, "non-synthetic request")
    args = SimpleNamespace(action=ACTION, **{k: external(Path(v)) for k,v in msg["paths"].items()})
    need(digest(regular(args.out/ctl.RESERVE)) == msg["reservation_sha256"], "stale reservation")
    data = parse((args.out/ctl.RESERVE).read_bytes())
    ctl.initial_slot(args, data, os.getpid())
    need(data["action"] == ACTION and data["wall_limit_s"] == WALL, "unexpected reservation")

    def progress(stage, resources):
        data.update(last_stage=stage, native_resources=resources)
        ctl.update(args.out, data)
        print(stage, json.dumps(resources, sort_keys=True), flush=True)

    try:
        need("STAGE14_PUBLIC_CACHE_DIR" not in os.environ and
             canonical(data["input_manifest"]) == canonical(manifest(args)), "input drift")
        sys.path.append(str(args.packages))
        bound_sources()
        ctl.initial_slot(args, data, os.getpid())
        from synthetic_path import execute
        report = execute(progress)
        require_base()
        need(code_root() == data["input_manifest"]["entry_sha256"], "entry changed")
        data.update(status="WORKER_COMPLETE", report=report, wall_time_s=time.monotonic() - start,
                    native_resources=guard.current_guards(), guard_fingerprint=fingerprint(start_guard))
        ctl.update(args.out, data)
    except Exception as exc:
        data.pop("report", None)
        data.update(status="INCOMPLETE", failure_kind=type(exc).__name__,
                    native_resources=guard.current_guards())
        ctl.update(args.out, data)
        raise
    return 0


def main():
    guard.require_platform()
    os.umask(0o077)
    p = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for key in ("wheel", "packages", "scratch", "out"):
        p.add_argument("--" + key, type=Path, required=True)
    args = p.parse_args()
    for k,v in vars(args).items():
        setattr(args, k, external(v.absolute()))
    args.action = ACTION
    need(not any(p.is_relative_to(external(ROOT)) for p in
                 (args.scratch, args.out, args.wheel, args.packages)) and args.scratch.is_dir()
         and not args.out.is_relative_to(args.packages), "paths must be isolated")
    need("STAGE14_PUBLIC_CACHE_DIR" not in os.environ and "torch" not in sys.modules,
         "synthetic parent must not receive checkpoint or Torch")
    inputs = manifest(args)
    lock = dict(action=ACTION, status="INCOMPLETE", wall_limit_s=WALL, input_manifest=inputs,
                input_fingerprint=fingerprint(inputs))
    with ctl.mutex():
        args.out.mkdir(mode=0o700, exist_ok=False)
        for name in (ctl.RESERVE, ctl.PENDING):
            write_exclusive(args.out/name, lock)
        # Redirect only the child script location to this distinct entry. R5's launch,
        # native parent checks, one-worker lock and deadline remain byte-unchanged.
        with tempfile.TemporaryDirectory(dir=args.scratch, prefix="a2-noopt-") as tmp, \
                patch.object(ctl, "HERE", ROOT):
            audit = ctl.launch(args, lock, Path(tmp))
        ctl.barrier(args.out, ctl.START_FILES)
        need(canonical(inputs) == canonical(manifest(args)) and "torch" not in sys.modules,
             "helpers or numerical environment changed")
        path = regular(args.out/ctl.PENDING)
        body = parse(path.read_bytes())
        need(canonical(lock) == canonical(parse((args.out/ctl.RESERVE).read_bytes())),
             "reservation changed")
        audit.update(worker_bytes_sha256=digest(path), worker_body_sha256=fingerprint(body))
        result = dict(scope=ACTION, reservation=lock, worker=body, execution_audit=audit)
        verify(result, code_root())
        need(digest(path) == audit["worker_bytes_sha256"], "worker result changed")
        path.rename(args.out/"worker_complete.json")
        write_exclusive(args.out/ctl.AUDIT, audit)
        write_exclusive(args.out/REPORT, result)
        verify(parse((args.out/REPORT).read_bytes()), code_root())
    print(json.dumps(dict(outcome="SYNTHETIC_REGRESSION_PASS", decision="NO_GO",
                          receipt_sha256=digest(args.out/REPORT),
                          vm_peak_bytes=body["native_resources"]["vm_peak_bytes"],
                          wait4_max_rss_bytes=audit["max_rss_bytes"], wall_s=audit["wall_time_s"])))
    return 0


if __name__ == "__main__":
    raise SystemExit(worker(proof, int(sys.argv[3]), int(sys.argv[4])) if CHILD else main())
