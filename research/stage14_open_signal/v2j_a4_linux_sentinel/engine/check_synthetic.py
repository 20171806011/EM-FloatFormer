"""Offline reproduction of the public A4 smoke receipt, never an execution authority."""
from pathlib import Path
import sys
import json
from copy import deepcopy

sys.path.insert(0, str(Path(sys.argv[1]).absolute()))
import contract as x

PIN = "fb53228f8808622ed9ce64c77aa4e50b7ee369566fe25ef23feb271734b2d440"


def examine(r):
    runtime = r["reservation"]["input_manifest"]["runtime"]
    x.same({k:runtime[k] for k in x.a3.ANCHOR["environment"]}, x.a3.ANCHOR["environment"], "runtime")
    x.need(runtime["source_manifest_sha256"] == x.c.MANIFEST and
           runtime["code_sha256"] == x.lv.code_hashes(), "R5 source")
    x.validate(r, x.smoke_inputs(runtime), None)


def falsify(r, path, value):
    s = deepcopy(r)
    z = s
    for k in path[:-1]:
        z = z[k]
    z[path[-1]] = value
    # Re-anchor the worker in both execution fields, so changing a count, measured
    # scope or prediction batch is not caught merely because an old hash was left.
    e = s["execution_audit"]
    e["worker_bytes_sha256"] = x.anchor(s["worker"])
    e["worker_body_sha256"] = x.fp(s["worker"])
    try:
        examine(s)
    except (AssertionError, ValueError):
        return 1
    raise ValueError("admitted a mutated control")


def check(path, pin):
    raw = x.read(path)
    x.need(x.sha(raw) == pin, "different witness")
    r = x.parse(raw)
    x.need(x.anchor(r) == pin, "insertion order / binary encoding")
    examine(r)
    cases = [
        (("worker","report","historical_updates"), 1),
        (("worker","report","historical_fits"), 1),
        (("worker","report","checkpoint_reads"), 1),
        (("worker","report","step_meter","completed"), 0),
        (("worker","report","step_meter","started"), 2),
        (("worker","report","stream_equals_materialized"), False),
        (("worker","report","fixtures",x.A+"/"+x.FIRST,"calls","zero_forwards"), 0),
        (("worker","report","negative_controls"), []),
        (("worker","report","scope"), "LINUX_ONE_ARM"),
        (("worker","status"), "INCOMPLETE"),
        (("worker","native_resources","vm_peak_bytes"), x.c.LIMIT+4096),
        (("worker","denials","oversize_mmap_errno"), 0),
        (("execution_audit","parent_checked"), False),
        (("execution_audit","exit_code"), 1),
        (("execution_audit","permit_sha256"), "0"*64),
        (("reservation","wall_limit_s"), 301),
    ]
    n = sum(falsify(r,p,v) for p,v in cases)
    x.need(not any(m in sys.modules for m in ("numpy","torch","research")), "unexpected execution")
    return dict(scope="SYNTHETIC_ONLY", decision="NO_GO", checked_mutations=n,
                rejected_mutations=n, receipt_sha256=pin, program_sha256=x.fp(x.PROGRAM),
                historical_fits=0, tensor_imports=0)


if __name__=="__main__":
    if len(sys.argv)!=2:
        raise SystemExit("check_synthetic.py STAGED_CONTROLLER")
    print(json.dumps(check(Path(__file__).resolve().with_name("synthetic_receipt.json"), PIN),sort_keys=True))
