"""Read-only postflight; no Torch, no issue, no cache access. Expected hash must come separately."""
from pathlib import Path
import hashlib
import json
import os
import sys

ROOT = Path(__file__).resolve().parent
CODE = ("assemble.py", "linux_run.py", "native.py", "logical.json", "PROTOCOL.md")


def need(value, why):
    if not value:
        raise ValueError(why)


def read(p):
    need(p.is_file() and p.stat().st_nlink == 1 and p.resolve() == p.absolute(), "unsafe file")
    return p.read_bytes()


def sha(data):
    return hashlib.sha256(data).hexdigest()


def setup(work):
    need(sys.flags.isolated and sys.flags.no_site and sys.dont_write_bytecode
         and sys.pycache_prefix == "/dev/null" and sys.flags.optimize == 0,
         "use CPython -I -S -B -X pycache_prefix=/dev/null")
    need(all(read(ROOT/k) == read(work/k) for k in CODE), "different inputs")
    sys.path.insert(0, str(work))
    import linux_run as x
    import linux_validate as old
    need(x.ROOT == work and x.spec.hashes() == {k:sha(read(ROOT/k)) for k in CODE},
         "wrong controller")
    return x, old


def inspect(x, old, data):
    inputs = x.verify(data)
    control, worker = data["execution_audit"],data["worker"]
    action = data["reservation"]["action"]
    need(x.canonical(data["policy"]) == x.canonical(x.POLICY)
         and x.canonical(inputs["policy"]) == x.canonical(x.POLICY), "policy drift")
    need(x.canonical(worker["input_manifest"]) == x.canonical(inputs)
         and x.canonical(inputs["program_sha256"]) == x.canonical(x.spec.hashes())
         and inputs["base"] == x.a2.BASIS and inputs["source"] == x.c.PIN
         and inputs["a2"] == x.spec.A2 and inputs["linux_U"] == x.spec.LINUX_U
         and inputs["cfg"] == x.c.CFG and inputs["c25"] == x.c.C25
         and inputs["data_seeds"] == x.c.DATA and inputs["weights_expected"] == x.c.WEIGHTS
         and list(x.c.SEEDS) == inputs["intended_seeds"]
         and inputs["logical_sha256"] == x.fingerprint(x.PINS), "provenance/inputs")
    runtime = inputs["runtime"]
    need({k:runtime[k] for k in x.ANCHOR["environment"]} == x.ANCHOR["environment"]
         and runtime["code_sha256"] == old.code_hashes()
         and runtime["source_manifest_sha256"] == x.c.MANIFEST, "runtime drift")
    need(set(control) == set(old.PROOF_FIELDS) | {
         "backend","exit_code","wall_time_s","wall_limit_s","cpu_time_s","max_rss_bytes",
         "input_fingerprint","reservation_sha256","permit_sha256","parent_checked",
         "worker_bytes_sha256","worker_body_sha256"}, "unexpected controller fields")
    need(control["worker_pid"] != control["controller_pid"]
         and control["startup"]["threads"] == 1
         and 0 < worker["wall_time_s"] <= control["wall_time_s"]
         and old._positive_time(control["cpu_time_s"])
         and control["seccomp_arch"] == 0xc000003e
         and control["backend"] == old.BACKEND and type(control["exit_code"]) is int
         and control["startup"]["vm_peak_bytes"] <= worker["native_resources"]["vm_peak_bytes"]
         and len(set(control["affinity"])) == 4, "resource identity")
    old.memory(control["startup"])
    old.memory(worker["native_resources"])
    report = worker["report"]
    if action == "synthetic":
        old.denial_checks(worker["denials"])
        need(set(report) == {"slices","synthetic_only","checkpoint_reads","compact_rows",
             "packet_sha256","metadata_controls","synthetic_inverse_checked","parity","absorptions"},
             "synthetic extra fields")
    else:
        x.valid_hash(control["permit_sha256"])
        need(set(report) == {"slices","synthetic_only","reference","absorptions"}
             and worker["completed_slices"] == 13
             and worker["partial_sha256"] == x.fingerprint(report["slices"]),
             "unbound output")
        for row in report["slices"]:
            ep,key = row["name"].split("/")
            allowed = {"name","members","logical_columns","logical_fingerprint",
                "role_sha256","ordered_members_sha256","member_order_sha256",
                "targets_sha256","windows_sha256","sha256_x","coord_sha256",
                "coord92_sha256","mask_sha256","mask92_sha256","valid_rows",
                "H_sha256","compact_raw_sha256","packet_sha256","bf16_Ut_inverse"}
            if ep == x.c.T and key != x.c.TRAIN:
                allowed.update(("direct_packet_sha256","direct_coord_sha256","direct_mask_sha256"))
            if (ep,key) == (x.c.A,x.c.TRAIN):
                allowed.add("parity")
            need(set(row) == allowed, "unexpected input field")
            if "roles" in x.PINS["slices"][row["name"]]:
                expected_roles = dict(seed=2241900,epochs=40,parents=2048,
                    swapped_per_stratum=128,odd_is_complement=True,swapped_per_parent=20,
                    digest=row["role_sha256"])
                need(x.fingerprint(expected_roles) == x.PINS["slices"][row["name"]]["roles"],
                     "role mismatch")
    need("torch" not in sys.modules and "research" not in sys.modules, "no numerical launches")
    return action


def main(argv):
    if len(argv) not in (3,4) or (len(argv) == 4 and argv[3] != "--private-sidecars"):
        raise SystemExit("audit.py CONTROLLER RECEIPT EXPECTED_SHA256 [--private-sidecars]")
    work, path = (Path(v).absolute() for v in argv[:2])
    raw = read(path)
    need(sha(raw) == argv[2], "external anchor mismatch")
    x, old = setup(work)
    report = x.parse(raw)
    action = inspect(x, old, report)
    if len(argv) == 4:
        folder = path.parent
        x.ctl.barrier(folder,{x.ctl.AUDIT,x.ctl.RESERVE,x.ctl.LOG,"worker_complete.json",x.REPORT})
        for name, k in ((x.ctl.RESERVE,"reservation"),("worker_complete.json","worker"),
                         (x.ctl.AUDIT,"execution_audit")):
            need(x.canonical(x.parse(read(folder/name))) == x.canonical(report[k]), "sidecar mismatch")
        need(sha(read(folder/"worker_complete.json")) == report["execution_audit"]["worker_bytes_sha256"]
             and sha(read(folder/x.ctl.RESERVE)) == report["execution_audit"]["reservation_sha256"],
             "sidecar bytes")
    print(json.dumps(dict(action=action, historical_decision="NO_GO",
          slices=len(report["worker"]["report"]["slices"]),receipt_sha256=sha(raw),fits=0,
          budget="zero_updates",private_sidecars_checked=len(argv)==4),sort_keys=True))


if __name__ == "__main__":
    main(sys.argv[1:])
