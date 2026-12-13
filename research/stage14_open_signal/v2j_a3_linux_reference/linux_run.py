"""A3 standalone launcher. Actions: synthetic / plan (no launch) / issue (root only)."""
from __future__ import annotations
import sys
import resource
LIMIT = 2_999_984_128
if not (sys.flags.isolated and sys.flags.no_site and sys.dont_write_bytecode and __debug__
        and sys.pycache_prefix == "/dev/null"):
    raise SystemExit("use -I -S -B -X pycache_prefix=/dev/null")
resource.setrlimit(resource.RLIMIT_AS, (LIMIT,LIMIT))
if resource.getrlimit(resource.RLIMIT_AS) != (LIMIT,LIMIT):
    raise SystemExit("unarmed limit")

from pathlib import Path
ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import assemble as spec
from assemble import need
a2 = spec.imports()
import linux_guard as g
CHILD = sys.argv[1:2] == ["_child"]
if CHILD:
    proof = g.activate(int(sys.argv[2]))

import argparse
import json
import os
import tempfile
import time
from types import SimpleNamespace
from unittest.mock import patch
import linux_control as ctl
from linux_distribution import installed, regular, external
import v2j_contract as c
from v2j_contract import canonical, fingerprint, digest, parse
from v2j_a import write_exclusive
import native

LABEL = c.JOB_ID + ".A3-linux-reference-1"
ACTIONS = {"synthetic":300, "issue":2400}
PATHS = {"out", "packages", "wheel", "scratch"}
ANCHOR = parse(spec.read(ROOT/"trace_linux.json"))
PINS = parse(spec.read(ROOT/"logical.json"))
REPORT = "a3_receipt.json"
POLICY = dict(**c.POLICY, new_fits=0, optimizer_updates=0, historical_scores_reused=0,
              r5_changed=False, fresh_accessed=False, historical_admission=False)


def bind(args):
    spec.imports()
    need("torch" not in sys.modules or CHILD, "parent must stay non-numerical")
    need(c.digest(ROOT/"logical.json") == "9cf5115b6de0f8dea198cf0721770e5aa4d1aec3799e5c4de3a6d2db0137a6d9"
         and PINS["pin"] == c.PIN and PINS["numerical_manifest_sha256"] == c.MANIFEST
         and set(PINS["slices"]) == {ep+"/"+k for ep,k in native.SLICES}, "unrecognized design")
    runtime = installed(args.wheel,args.packages)
    need(canonical({k:runtime[k] for k in ANCHOR["environment"]}) == canonical(ANCHOR["environment"])
         and ANCHOR["exit_code"] == 0
         and ANCHOR["result"]["original_au_bases_sha256"] == spec.LINUX_U,
         "not the pinned Linux reference runtime")
    return dict(label=LABEL, source=c.PIN, root=a2.HEAD, base=a2.BASIS, a2=spec.A2,
                program_sha256=spec.hashes(), runtime=runtime, policy=POLICY,
                action=args.action, limits=dict(AS=LIMIT, max_workers=1, threads=4, interop=1,
                fits=0, wall_seconds=ACTIONS[args.action]), linux_U=spec.LINUX_U, cfg=c.CFG,
                c25=c.C25, intended_seeds=c.SEEDS, data_seeds=c.DATA,
                logical_sha256=fingerprint(PINS), weights_expected=c.WEIGHTS)


def valid_hash(h):
    need(type(h) is str and c.HEX.fullmatch(h), "not a digest")


def check_parity(pair, absorption):
    need(set(pair) == {c.FULL,c.FIRST} and len(absorption) == 2, "missing parity view")
    for v, event in zip((c.FULL,c.FIRST), absorption, strict=True):
        p = pair[v]
        need(p["passed"] is True and p["endpoint"] == c.A and p["split"] == c.TRAIN
             and p["variant"] == c.C25 and p["seed"] == c.SEEDS[1] and p["batch_size"] == 128
             and p["materialized_shape"] == [128,c.WIDTHS[v],2560]
             and event["length"] == c.WIDTHS[v] and type(event["alpha"]) is float
             and event["alpha"] > 0, "wrong parity")
        valid_hash(event["absorbed_sha256"])
        for k in ("forward_max_abs","S_t_rel_diff","alpha_rel_diff","grad_rel_l2","tok_grad_rel_l2"):
            need(type(p[k]) is float and 0 <= p[k] < (1e-4 if "grad" in k else 1e-5), "parity " + k)
        for k in ("absorb_coord_max_abs","absorb_logits_max_abs"):
            need(type(p[k]) is float and p[k] >= 0 and event[k] == p[k], "absorption drift")
        for k in ("sha256_x","H128_sha256"):
            valid_hash(p[k])
            need(p[k] == pair[c.FULL][k], "different parity inputs")
    need(pair[c.FIRST]["prefix_bitwise"] is True and pair[c.FIRST]["tail_invariant"] is True,
         "prefix parity")


def check_packets(p):
    need(set(p) == {c.FULL,c.FIRST}, "packet views")
    for view in p.values():
        need(set(view) == set(c.PREC), "precision coverage")
        for h in view.values():
            valid_hash(h)


def verify_report(report, action):
    rows = report["slices"]
    need(report["synthetic_only"] is (action == "synthetic"), "mixed scopes")
    if action == "synthetic":
        need(rows == [] and report["compact_rows"] == 128 and report["checkpoint_reads"] == 0
             and report["synthetic_inverse_checked"] is True, "synthetic scope")
        need(report["metadata_controls"] == dict(toy_tables=13, toy_columns=124,
             matching_failures=126, waveform_generator_calls=0,
             masks_and_legacy_coords="artificial"), "mock control coverage")
        check_packets(report["packet_sha256"])
        check_parity(report["parity"], report["absorptions"])
        return
    ref = report["reference"]
    old = ANCHOR["result"]
    need(ref["passed"] is True and ref["linux_U"] == spec.LINUX_U and ref["beta"] == c.BETA
         and ref["checkpoint_sha256"] == c.WEIGHTS and ref["signs"] == old["signs"]
         and ref["trace_sha256"] == fingerprint({k:old[k] for k in (
             "stages","signs","original_au_bases_sha256","bitwise_equal_uninstrumented",
             "hash_agreement_all_stages")})
         and ref["provenance_sha256"] == fingerprint(old["provenance"]), "incomplete basis")
    need(len(rows) == 13 and sum(r["members"] for r in rows) == 25600
         and sum(r["logical_columns"] for r in rows) == 124, "missing slices/members")
    for row, (ep,key) in zip(rows,native.SLICES,strict=True):
        name = ep + "/" + key
        pins = PINS["slices"][name]
        need(row["name"] == name and row["logical_fingerprint"] == fingerprint(pins)
             and row["logical_columns"] == len(pins) and row["members"] == (4096 if key == c.TRAIN else 1024)
             and ("parity" in row) == ((ep,key) == (c.A,c.TRAIN)), "design link")
        for k in ("ordered_members_sha256","member_order_sha256","windows_sha256",
                  "targets_sha256","sha256_x","coord_sha256","mask_sha256","mask92_sha256",
                  "coord92_sha256","H_sha256"):
            valid_hash(row[k])
        need(row["valid_rows"][c.FULL] - row["valid_rows"][c.FIRST] == 24*row["members"]
             and len(row["compact_raw_sha256"]) == 3, "mask or packet geometry")
        for h in row["compact_raw_sha256"]:
            valid_hash(h)
        check_packets(row["packet_sha256"])
        if "roles" in pins:
            valid_hash(row["role_sha256"])
        else:
            need(row["role_sha256"] is None, "unexpected role")
        if key == c.TRAIN:
            need(row["bf16_Ut_inverse"] is None, "unexpected train diagnostic")
        else:
            err = row["bf16_Ut_inverse"]["relative_frobenius"]
            need(type(err) is float and 0 < err < .01 and row["targets_sha256"] == pins["targets"],
                 "inverse/target guard")
        if ep == c.T and key != c.TRAIN:
            valid_hash(row["direct_coord_sha256"])
            valid_hash(row["direct_mask_sha256"])
            need(row["direct_packet_sha256"]["fp32"] == row["H_sha256"], "direct inputs")
            valid_hash(row["direct_packet_sha256"]["bf16"])
        if "parity" in row:
            check_parity(row["parity"], report["absorptions"])
            need(row["sha256_x"] == row["parity"][c.FULL]["sha256_x"], "different training slice")


def check_guard(record):
    for k in ("seccomp_bpf_sha256","seccomp_api","preimport_guard","rlimit_as_hard_bytes",
              "rlimit_as_soft_bytes","tsync","threads_only","kill_on_parent_exit","environment",
              "clone_flags_exact","seccomp_filter","fork_exec_errno","clone3_errno"):
        need(canonical(record[k]) == canonical(ANCHOR["guard"][k]), "guard drift: " + k)


def verify(result):
    lock, worker, audit = (result[k] for k in ("reservation","worker","execution_audit"))
    action = lock["action"]
    need(action in ACTIONS and result["label"] == LABEL and result["policy"] == POLICY
         and lock["input_manifest"]["action"] == action and lock["status"] == "INCOMPLETE"
         and lock["input_fingerprint"] == fingerprint(lock["input_manifest"])
         and audit["input_fingerprint"] == lock["input_fingerprint"]
         and audit["worker_body_sha256"] == fingerprint(worker)
         and worker["status"] == "WORKER_COMPLETE" and worker["last_stage"] == "complete",
         "unsealed, mixed or partial result")
    for k in (set(lock)-{"status"}):
        need(canonical(worker[k]) == canonical(lock[k]), "worker lock changed")
    need(audit["parent_checked"] is True and audit["exit_code"] == 0
         and (audit["permit_sha256"] is None) == (action == "synthetic")
         and 0 < audit["max_rss_bytes"] <= LIMIT and 0 < audit["wall_time_s"]
         <= audit["wall_limit_s"] == lock["wall_limit_s"] == ACTIONS[action]
         and 0 < worker["native_resources"]["vm_peak_bytes"] <= LIMIT, "execution evidence")
    discarded = {"backend","exit_code","wall_time_s","wall_limit_s","cpu_time_s","max_rss_bytes",
                 "input_fingerprint","reservation_sha256","permit_sha256","parent_checked",
                 "worker_bytes_sha256","worker_body_sha256"}
    before = {k:v for k,v in audit.items() if k not in discarded}
    def bytes_digest(o):
        return spec.sha((json.dumps(o,allow_nan=False,separators=(",",":"))+"\n").encode())
    need(worker["guard_fingerprint"] == fingerprint(before)
         and audit["reservation_sha256"] == bytes_digest(lock)
         and audit["worker_bytes_sha256"] == bytes_digest(worker)
         and audit["filter_count_after"] == audit["filter_count_before"]+1
         and audit["affinity"] == lock["input_manifest"]["runtime"]["cpus"],
         "mismatched execution bindings")
    check_guard(audit)
    verify_report(worker["report"], action)
    if action == "synthetic":
        proof = worker["denials"]
        need(proof["oversize_mmap_errno"] == 12 and proof["fork_errno"] == 1
             and proof["thread_inherits_guard"] is True, "missing denial proof")
    return lock["input_manifest"]


def check_control(args, inputs):
    r = spec.read(regular(args.control))
    reference = verify(parse(r))
    need(reference["action"] == "synthetic", "control receipt required")
    expect = dict(inputs, action="synthetic", limits=dict(inputs["limits"], wall_seconds=ACTIONS["synthetic"]))
    need(canonical(reference) == canonical(expect), "different control binary/CPU")
    return spec.sha(r)


def issue_key(args, inputs):
    control = check_control(args, inputs)
    return fingerprint(dict(label=LABEL, inputs=inputs, control=control,
                       paths={k:str(v) for k,v in vars(args).items() if isinstance(v,Path)}))


def marker():
    return ctl.state_dir()/(LABEL + ".consumed")


def approve(args, inputs, *, consume=False):
    pin = issue_key(args, inputs)
    need(pin == args.permit_sha256, "requires exact root-approved plan fingerprint")
    data = dict(label=LABEL, plan_sha256=pin)
    if consume:
        write_exclusive(marker(),data)
    need(canonical(parse(spec.read(marker()))) == canonical(data), "missing issue marker")


def worker(start_guard, ready, go):
    ctl.send_message(ready,start_guard)
    os.close(ready)
    msg = ctl.read_message(go)
    os.close(go)
    start = time.monotonic()
    action = msg["action"]
    paths = PATHS if action == "synthetic" else PATHS | {"cache","control"}
    need(action in ACTIONS and set(msg["paths"]) == paths
         and "STAGE14_PUBLIC_CACHE_DIR" not in os.environ, "worker paths")
    args = SimpleNamespace(action=action, permit_sha256=msg["permit_sha256"],
                           **{k:external(Path(v)) for k,v in msg["paths"].items()})
    need(digest(regular(args.out/ctl.RESERVE)) == msg["reservation_sha256"], "reservation drift")
    data = parse(spec.read(args.out/ctl.RESERVE))
    ctl.initial_slot(args, data, os.getpid())

    def progress(stage, completed=None):
        data.update(last_stage=stage, native_resources=g.current_guards())
        if completed is not None:
            data.update(completed_slices=len(completed), partial_sha256=fingerprint(completed))
        ctl.update(args.out, data)
        print(stage, data["native_resources"]["vm_peak_bytes"], flush=True)

    try:
        check_guard(start_guard)
        progress("environment")
        need(data["action"] == action and data["wall_limit_s"] == ACTIONS[action]
             and canonical(data["input_manifest"]) == canonical(bind(args)), "binding drift")
        if action == "synthetic":
            need(args.permit_sha256 is None, "synthetic cannot be authorized for real reads")
            data["denials"] = g.demonstrates_denials()
        else:
            approve(args,data["input_manifest"])
            native.disk()
            os.environ["STAGE14_PUBLIC_CACHE_DIR"] = str(args.cache)
        sys.path.append(str(args.packages))
        progress("guarded_import")
        report = native.execute(args,ANCHOR,progress)
        verify_report(report,action)
        check_torch = __import__("linux_smoke").check_torch
        check_torch(sys.modules["torch"])
        data.update(status="WORKER_COMPLETE", report=report,
                    wall_time_s=time.monotonic()-start,guard_fingerprint=fingerprint(start_guard))
        progress("complete")
        return 0
    except Exception as exc:
        data.pop("report",None)
        data.update(status="INCOMPLETE", failure_kind=type(exc).__name__)
        ctl.update(args.out,data)
        raise


def main():
    g.require_platform()
    os.umask(0o077)
    p = argparse.ArgumentParser(description=__doc__,allow_abbrev=False)
    p.add_argument("action", choices=("synthetic","plan","issue"))
    for k in sorted(PATHS | {"cache","control"}):
        p.add_argument("--"+k,type=Path,required=k in PATHS)
    p.add_argument("--approve",dest="permit_sha256")
    args = p.parse_args()
    plan = args.action == "plan"
    if plan:
        args.action = "issue"
    need((args.permit_sha256 is not None) == (args.action == "issue" and not plan),
         "only an actual issue takes approval")
    for k in ("cache","control"):
        need((getattr(args,k) is not None) == (args.action == "issue"), "cache/control arguments")
    for k,v in vars(args).items():
        if isinstance(v,Path):
            setattr(args,k,external(v.absolute()))
    need(not any(p.is_relative_to(ROOT) for p in vars(args).values() if isinstance(p,Path))
         and args.scratch.is_dir() and not args.out.exists() and not args.out.is_symlink()
         and not args.out.is_relative_to(args.packages) and not args.scratch.is_relative_to(args.packages)
         and "STAGE14_PUBLIC_CACHE_DIR" not in os.environ, "paths must be new/isolated")
    if args.action == "issue":
        need(not args.out.is_relative_to(args.cache) and not args.scratch.is_relative_to(args.cache)
             and not args.control.is_relative_to(args.cache), "cache is read-only")
    inputs = bind(args)
    lock = dict(action=args.action,status="INCOMPLETE",wall_limit_s=ACTIONS[args.action],
                input_manifest=inputs,input_fingerprint=fingerprint(inputs))
    with ctl.mutex():
        if args.action == "issue":
            need(not marker().exists() and not marker().is_symlink(), "A3 already consumed")
            if plan:
                print(issue_key(args,inputs))
                return 0
            approve(args,inputs,consume=True)
        args.out.mkdir(mode=0o700,exist_ok=False)
        for name in (ctl.RESERVE,ctl.PENDING):
            write_exclusive(args.out/name,lock)
        with tempfile.TemporaryDirectory(dir=args.scratch,prefix="a3-zero-") as tmp, \
             patch.object(ctl,"HERE",ROOT):
            audit = ctl.launch(args,lock,Path(tmp))
        ctl.barrier(args.out,ctl.START_FILES)
        need(canonical(inputs) == canonical(bind(args)) and "torch" not in sys.modules
             and canonical(lock) == canonical(parse(spec.read(args.out/ctl.RESERVE))),
             "parent binding drift")
        if args.action == "issue":
            approve(args,inputs)
        pending = regular(args.out/ctl.PENDING)
        body = parse(spec.read(pending))
        audit.update(worker_bytes_sha256=digest(pending),worker_body_sha256=fingerprint(body))
        result = dict(label=LABEL,policy=POLICY,reservation=lock,worker=body,execution_audit=audit)
        verify(result)
        need(digest(pending) == audit["worker_bytes_sha256"], "worker output drift")
        pending.rename(args.out/"worker_complete.json")
        write_exclusive(args.out/ctl.AUDIT,audit)
        write_exclusive(args.out/REPORT,result)
        verify(parse(spec.read(args.out/REPORT)))
    print(json.dumps(dict(scope="SYNTHETIC_ONLY" if args.action == "synthetic" else "INPUT_REFERENCE_ONLY",
                         decision="NO_GO",receipt_sha256=digest(args.out/REPORT),
                         vm_peak_bytes=body["native_resources"]["vm_peak_bytes"],
                         wait4_max_rss_bytes=audit["max_rss_bytes"],wall_s=audit["wall_time_s"])))
    return 0


if __name__ == "__main__":
    raise SystemExit(worker(proof,int(sys.argv[3]),int(sys.argv[4])) if CHILD else main())
