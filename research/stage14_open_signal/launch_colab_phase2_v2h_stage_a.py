"""Stage A only. Default dry run; no CLI discovery, model download or session.

Live also needs an independent, trusted supervisor. V2H_CU_GUARD names
its absolute executable, NOT a boolean attestation. It must hold an exclusive
one-shot provider lock, enforce a hard CU cutoff even after client death,
and answer JSON reserve/check/settle requests bound to the new session.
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
import tempfile
import time
import uuid

from .colab_utils import (
    ColabBF16Session, assert_zero_active_before_start, ensure_zero_active_after_stop,
    colab_subprocess_env, resolve_colab_exe, run_cmd, run_remote_prep, sanitize_log_file,
    upload_tar_bundle_with_retries,
)
from .launch_colab_phase2 import (EXPECTED_STAGE14B_FULL_SHA256, L4_ONLY_POOLS,
                                  REMOTE_PREP_SCRIPT_V2, _build_phase2_bundle_files)
from .phase2_v2h_prereg_manifest import StageBudgetFSM, seal
from .phase2_v2h_runtime import POLICY, ROOT, checkpoint, new_run, sha
from . import phase2_v2h_smoke as smoke
from .public_datasets import default_external_cache_dir

RECON_SHA = "a203f56aa7b822976cc71f3b0c6013399ee47479cb7c03e71d6ec4f9a098053e"
RECON_NAME = "phase2_global_recon_only_s24101_exported.pt"
REMOTE = "/content/phase2_work"
PINS = ("weights", "tokenizer_config", "transformers")
LIMIT_S = {"A1": 900, "A2": 1800}


def bundle():
    repo = ROOT.parents[1]
    files = _build_phase2_bundle_files(repo)
    for name in ("phase2_cpu_forensics", "phase2_v2a_cpu_ablation", "phase2_v2_interface", "phase2_v2_116tok",
                 "phase2_v2_116tok_cpu_ablation", "phase2_v2e_116tok", "phase2_v2e_encoder", "phase2_v2f_encoder",
                 "phase2_v2g_host_amp32", "../stage10/common/contracts", "../stage10/common/__init__"):
        p = (ROOT / (name + ".py")).resolve()
        files.append((p, p.relative_to(repo).as_posix()))
    root = default_external_cache_dir(repo) / "checkpoints"
    for rel, expected in [("stage14b/stage14b_full_final.pt", EXPECTED_STAGE14B_FULL_SHA256),
                          ("phase2_ssl/" + RECON_NAME, RECON_SHA)]:
        p = root / rel
        if not p.is_file() or sha(p) != expected:
            raise ValueError("unavailable pinned checkpoint")
        files.append((p, "cache/checkpoints/" + rel))
    if len(files) != 27 or len({name for _, name in files}) != len(files) or not all(p.is_file() for p, _ in files):
        raise ValueError("incomplete upload allow-list")
    return files


def payload(which, hashes, rate, pins):
    """Standalone Colab cell with workload source embedded. Only the frozen
    dependency bundle and two separately verified checkpoint files are inputs.
    """
    if which not in LIMIT_S:
        raise ValueError("stage A only")
    body = Path(smoke.__file__).read_text("utf8")
    task = 'smoke_a1' if which == 'A1' else 'smoke_a2'
    driver = f'''
import os, sys, json, hashlib, time
from pathlib import Path
root = Path({REMOTE!r})
sys.path.insert(0, str(root))
os.environ["STAGE14_PUBLIC_CACHE_DIR"] = str(root / "cache")
for name, digest in {hashes!r}.items():
    with (root / name).open("rb") as f:
        if hashlib.file_digest(f, "sha256").hexdigest() != digest:
            raise RuntimeError("corrupt bundle")
# The legacy loader needs just these two keys, not a historical experiment export.
manifest = root / "research/stage14_open_signal/results_phase2/phase2_step12_screen_report.json"
manifest.parent.mkdir(exist_ok=True)
manifest.write_text(json.dumps(dict(evaluated_ckpt_sha256s=dict(
    global_recon_only={RECON_SHA!r}, __stage14b__={EXPECTED_STAGE14B_FULL_SHA256!r}))))
ns = dict(__package__="research.stage14_open_signal", __name__="research.stage14_open_signal.phase2_v2h_smoke")
exec(compile({body!r}, "<smoke_{which}>", "exec"), ns)
hw = ns["hardware"]()
arg = {rate if which == "A1" else pins!r}
t0 = time.perf_counter()
result = ns[{task!r}]("cuda", arg)
if hw != ns["hardware"]():
    raise RuntimeError("hardware state drift")
record = dict(hardware=hw, elapsed_s=time.perf_counter()-t0, stage={which!r}, result=result, remote_exit_code=0)
out = Path("/content/phase2_out/phase2_v2h_{which}.json")
out.write_text(json.dumps(record, allow_nan=False))
print("V2H_{which}_COMPLETE", hashlib.sha256(out.read_bytes()).hexdigest(), flush=True)
'''
    compile(body, "<smoke>", "exec")
    compile(driver, "<remote>", "exec")
    return driver


def _hashes(files):
    return {name: sha(p) for p, name in files}


def dry_run():
    if L4_ONLY_POOLS != (("L4", ("--gpu", "L4"), 75),):
        raise RuntimeError("L4 pool changed")
    compile(REMOTE_PREP_SCRIPT_V2, "<prep>", "exec")
    hashes = _hashes(bundle())
    tasks = {}
    for key in LIMIT_S:
        src = payload(key, hashes, None, None)
        tasks[key] = dict(compiled=True, bytes=len(src.encode()), template_sha256=hashlib.sha256(src.encode()).hexdigest())
    return dict(**POLICY, dry_run=True, ledger=StageBudgetFSM().ledger(), design_seal=seal()["design_seal"],
                pool=L4_ONLY_POOLS, native_bf16=True, sm=89, vram_class_gb=24, tf32=False,
                reduced_bf16_reduction=False, reuse_session="", max_rounds=1, bundle_sha256=hashes,
                model=smoke.MODEL, revision=smoke.REVISION, versions=smoke.VERSIONS, steps=smoke.STEPS,
                thresholds=smoke.LIMITS, payloads=tasks, live_authorized=False,
                required=["explicit A cap 15", "exclusive external CU meter and enforced stop", *PINS])


def cpu_smoke():
    t0 = time.perf_counter()
    data = new_run("stage_a_cpu")
    data.update(budget=StageBudgetFSM().ledger(), design_seal=seal()["design_seal"],
                gpu_session=False, simulated_receiver=True, hardware_validated=False)
    data["A1"] = smoke.smoke_a1("cpu")
    print("A1 simulated", len(data["A1"]["steps"]), "updates", flush=True)
    data["A2"] = smoke.smoke_a2("cpu")
    print("A2 toy", data["A2"]["clean_text_bypass"], [p["W_grad_norm"] for p in data["A2"]["profiles"]])
    checkpoint("stage_a_cpu", data, t0, True)


def _zero(text):
    # The old substring guard alone would also accept a rate of 10.00/hr.
    active = re.findall(r"(?m)^\s*Active assignments:\s*(.*?)\s*$", text)
    rates = re.findall(r"(?m)^\s*Usage rate:\s*(.*?)\s*$", text)
    if active != ["0"] or rates != ["0.00/hr"]:
        raise RuntimeError("zero billing not confirmed")


def _usage(cli):
    return run_cmd([cli, "usage"], check=True, timeout=30).stdout


def _meter(action, session):
    guard = Path(os.environ.get("V2H_CU_GUARD", ""))
    if not guard.is_absolute() or not guard.is_file():
        raise PermissionError("independent CU supervisor not provisioned")
    resp = subprocess.run([str(guard), action, session, "15"], env=colab_subprocess_env(),
                          stdin=subprocess.DEVNULL, check=True, capture_output=True, timeout=30)
    m = json.loads(resp.stdout)
    if m["session"] != session or m["stage"] != "A" or m["cap"] != 15 or m["exclusive"] is not True:
        raise RuntimeError("meter lease mismatch")
    return m


def _validate_meter(lease):
    if lease["meter"] is not True or lease["enforced_stop"] is not True:
        raise RuntimeError("unverified CU lock")
    if set(lease["pins"]) != set(PINS) or not all(re.fullmatch("[a-f0-9]{64}", h) for h in lease["pins"].values()):
        raise RuntimeError("missing external pins")
    if StageBudgetFSM.reservation(**lease["bounds"]) > min(15, float(lease["balance"])):
        raise RuntimeError("reservation exceeds hard cap")
    if not math.isfinite(float(lease["balance"])) or not 0 < float(lease["rate"]) <= float(lease["bounds"]["max_rate"]):
        raise RuntimeError("unknown rate or balance")


def _execute(cli, session, files, lease):
    hashes = _hashes(files)
    prep = run_remote_prep(cli, session, REMOTE_PREP_SCRIPT_V2, max_attempts=1, timeout_s=90)
    if "L4" not in prep.stdout or "sm: 8.9" not in prep.stdout or "bf16_native: True" not in prep.stdout:
        raise RuntimeError("unconfirmed L4")
    upload_tar_bundle_with_retries(cli, session, files, REMOTE, max_attempts=1, timeout_s=240)
    results = {}
    for key, timeout in LIMIT_S.items():
        now = _meter("check", session)
        _validate_meter(now)
        if now["pins"] != lease["pins"] or float(now["bounds"]["unit_s"]) < timeout + 180:
            raise RuntimeError("unreserved unit")
        source = payload(key, hashes, float(now["rate"]), now["pins"])
        cp = run_remote_prep(cli, session, source, max_attempts=1, timeout_s=timeout)
        marker = re.findall(rf"(?m)^V2H_{key}_COMPLETE ([a-f0-9]{{64}})\s*$", cp.stdout)
        if len(marker) != 1:
            raise RuntimeError("remote workload did not complete")
        with tempfile.TemporaryDirectory() as td:
            path = Path(td) / f"phase2_v2h_{key}.json"
            run_cmd([cli, "download", "-s", session, "/content/phase2_out/" + path.name, str(path)], timeout=90)
            if sha(path) != marker[0]:
                raise RuntimeError("corrupt result")
            sanitize_log_file(path)
            record = json.loads(path.read_bytes())
            if record["remote_exit_code"] != 0 or record["stage"] != key or record["hardware"]["sm"] != 89:
                raise RuntimeError("unverified remote execution")
            results[key] = record
    return results


def run_live(cap, *, ledger, reuse_session="", max_rounds=1):
    if cap != 15 or reuse_session != "" or max_rounds != 1:
        raise PermissionError("one explicitly authorized new L4 assignment required")
    session = "v2h_a_" + uuid.uuid4().hex
    try:
        plan = dry_run()
        files = bundle()
        if _hashes(files) != plan["bundle_sha256"]:
            raise RuntimeError("changed after preflight")
        lease = _meter("reserve", session)
        _validate_meter(lease)
        if float(lease["bounds"]["unit_s"]) < 840:
            raise RuntimeError("unreserved setup")
        ledger.authorize("A", cap, **{k: lease[k] for k in ("meter", "enforced_stop", "balance", "bounds")})
        cli = resolve_colab_exe()
        _zero(assert_zero_active_before_start(cli))
        _zero(_usage(cli))
        ctx = ColabBF16Session(cli, session, reuse_session="", pools=L4_ONLY_POOLS, max_rounds=1)
        if ctx.reuse_session or ctx.session != session or ctx.max_rounds != 1:
            raise RuntimeError("session guard")
        try:
            # The context manager alone misses failures inside __enter__ and
            # unknown provisioning outcomes. Always clean up our UUID outside.
            with ctx as live:
                if (live.gpu_tier != "L4" or live.session != session or len(live.probe_log) != 1
                        or live.probe_log[0]["status"] != "PROVISIONED"):
                    raise RuntimeError("unknown assignment")
                if not re.search(r"(?m)^\s*Active assignments:\s*1\s*$", _usage(cli)):
                    raise RuntimeError("nonexclusive assignment")
                result = _execute(cli, session, files, lease)
        finally:
            t = time.perf_counter()
            try:
                ensure_zero_active_after_stop(cli, session)
            finally:
                _zero(_usage(cli))
            shutdown_s = time.perf_counter() - t
        settled = _meter("settle", session)
        ledger.finish(zero=settled["zero"], billed=settled["billed"], passed=settled["final"])
        return dict(workload=result, shutdown_s=shutdown_s, ledger=ledger.ledger())
    except BaseException:
        ledger.stop()
        print(ledger.status, flush=True)
        raise


def main(argv=None):
    ap = argparse.ArgumentParser(allow_abbrev=False)
    group = ap.add_mutually_exclusive_group()
    group.add_argument("--dry-run", action="store_true")
    group.add_argument("--cpu-smoke", action="store_true")
    group.add_argument("--live-l4", action="store_true")
    ap.add_argument("--authorize-stage-a-cu-cap", type=int, choices=[15])
    args = ap.parse_args(argv)
    if args.live_l4:
        if args.authorize_stage_a_cu_cap != 15:
            ap.error("explicit stage A authorization missing")
        print(json.dumps(run_live(15, ledger=StageBudgetFSM()), allow_nan=False))
    elif args.authorize_stage_a_cu_cap is not None:
        ap.error("authorization is not an offline option")
    elif args.cpu_smoke:
        if not os.environ.get("V2H_JOB"):
            ap.error("use phase2_v2h_runtime stage_a_cpu")
        cpu_smoke()
    else:
        print(json.dumps(dry_run(), indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
