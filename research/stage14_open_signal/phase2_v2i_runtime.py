"""Windows-only V2-I diagnostic launcher. The job bounds commit, not mapped RSS."""
from __future__ import annotations

import ctypes
import hashlib
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import time
import uuid

LIMIT = 2_999_984_128
V2I_JOB = "V2I_JOB"
HEAD = "752cc0fb4d07cda18037d384f1cf9a86aa44be0e"
ENV = dict(OMP_NUM_THREADS="4", MKL_NUM_THREADS="4", OPENBLAS_NUM_THREADS="1",
           PYTHONDONTWRITEBYTECODE="1", PYTEST_DISABLE_PLUGIN_AUTOLOAD="1")
POLICY = dict(classification="DIAGNOSTIC_HISTORY_ONLY", selected_arm=None,
              phase3a_admitted=False, gpu_spend_usd=0.0)
ROOT = Path(__file__).resolve().parent
REPO = ROOT.parents[1]
RESULTS = ROOT / "results_phase2_v2"
MODULES = dict(screen="phase2_v2i_screen_cpu_audit", confirm5="phase2_v2i_5seed_confirm_cpu_audit")
OUTPUTS = dict(screen=RESULTS / "phase2_v2i_s3_s4_screen_cpu_audit.json",
               confirm5=RESULTS / "phase2_v2i_5seed_confirm_cpu_audit.json")
PROGRAMS = ("phase2_v2i_encoder", "phase2_v2i_probe_protocol", "phase2_v2i_runtime",
            *MODULES.values(), "phase2_v2i_verify")
TESTS = ("tests/test_phase2_v2i_encoder.py", "tests/test_phase2_v2i_probe_and_audit.py")
REGRESSION_TESTS = (*TESTS, "tests/test_phase2_v2h_encoder.py", "tests/test_phase2_v2h_prereg_and_stage_a.py",
                    "tests/test_phase2_v2f_encoder.py", "tests/test_phase2_v2g_host_and_prereg.py",
                    "tests/test_phase2_v2e_encoder.py", "tests/test_phase2_v2e_116tok.py",
                    "tests/test_phase2_v2_116tok.py")
FILES = tuple(ROOT / (m + ".py") for m in PROGRAMS) + tuple(ROOT / t for t in TESTS)
# The tracked V2-F RF artifact includes the suffix "and_contracts". Report
# heads predate this checkout; pin the actual Git blobs at the new HEAD.
ARCHIVES = {
    "H": ("phase2_v2h_s1_s2_full116_cpu_audit.json", "2ff5e6b1d003e6d03dc60d5da4a95830941c08f8"),
    "RF": ("phase2_v2f_mixed_rf_and_contracts_audit.json", "f52fcb69eaeb9140e24f3b909cd5d270f61b2b91"),
    "F": ("phase2_v2f_4ep_role_cpu_audit.json", "d448b95b937de818806adb4a9af0f49508718068"),
    "E": ("phase2_v2e_116tok_4ep_cpu_audit.json", "8cb41fbd6b3954554332e9faee4bd12ef59f85c1"),
}


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def _number(text):
    n = float(text)
    if not math.isfinite(n):
        raise ValueError("nonfinite JSON value")
    return n


def _unique(fields):
    out = dict(fields)
    if len(out) != len(fields):
        raise ValueError("duplicate JSON field")
    return out


def decode(blob):
    return json.loads(blob, object_pairs_hook=_unique, parse_constant=_number, parse_float=_number)


def git_guard():
    def git(*args):
        return subprocess.check_output(["git", "--no-optional-locks", *args], cwd=REPO).strip()
    if git("rev-parse", "HEAD").decode() != HEAD or git("diff", "--name-only", "HEAD"):
        raise RuntimeError("pinned clean tracked tree required")


def policy_guard(data):
    if any(type(data[k]) is not type(v) or data[k] != v for k, v in POLICY.items()):
        raise ValueError("invalid diagnostic policy")


def archives():
    """Verify bytes before consuming historical scores, not just reported heads."""
    prior, hashes = {}, {}
    for key, (name, oid) in ARCHIVES.items():
        blob = (RESULTS / name).read_bytes()
        hashes[name] = hashlib.sha256(blob).hexdigest()
        lf = blob.replace(b"\r\n", b"\n")
        header = f"blob {len(lf)}\0".encode()
        if hashlib.sha1(header + lf).hexdigest() != oid:
            raise ValueError("historical blob mismatch: " + key)
        r = prior[key] = decode(blob)
        assert r["status"] == "COMPLETE" and r["execution_audit"]["exit_code"] == 0
        assert r["device"] == "cpu" and r["threads"] == 4
    h = prior["H"]
    assert h["checkpoint_sha256"] == prior["F"]["checkpoint_sha256"] == prior["E"]["checkpoint_sha256"]
    host = prior["RF"]["host"]
    assert host["source_sha256"] == h["checkpoint_sha256"]["global_recon_only"]
    assert host["stage14b_sha256"] == h["checkpoint_sha256"]["stage14b"]
    assert host["U_sha256"] == prior["F"]["U_sha256"] == h["U_sha256"]
    assert all(r["torch_version"] == h["torch_version"] for r in prior.values())
    return prior, hashes


def sources(mode):
    if mode not in MODULES:
        raise ValueError("unknown audit")
    deps = ("phase1_legibility_probe", "phase1_option_a_probe", "phase2_eval", "phase2_cpu_forensics",
            "phase2_v2_116tok", "phase2_v2_116tok_cpu_ablation", "phase2_v2a_cpu_ablation",
            "phase2_v2e_encoder", "phase2_v2e_116tok", "phase2_v2e_116tok_cpu_audit",
            "phase2_v2e_interference_cpu_audit", "phase2_v2f_encoder", "phase2_v2f_4ep_role_audit",
            "phase2_v2f_mixed_rf_audit", "phase2_v2g_host_amp32", "phase2_v2g_prereg",
            "phase2_v2h_encoder", "phase2_relational_encoder", "iq_frontend", "analytic_sim",
            "phase2_v2e_verify", "phase2_v2f_verify", "../stage10/common/contracts")
    paths = [m + ".py" for m in (*PROGRAMS, *deps)]
    paths += ["configs/phase2_ssl_screen.json", "results_phase2/phase2_step12_screen_report.json"]
    return {k: sha(ROOT / k) for k in paths}


def _flags(j):
    return (j.JOB_OBJECT_LIMIT_PROCESS_MEMORY | j.JOB_OBJECT_LIMIT_JOB_MEMORY
            | j.JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE)


def _check_job(j, job, process):
    info = j.QueryInformationJobObject(job, j.JobObjectExtendedLimitInformation)
    if (not j.IsProcessInJob(process, job) or info["ProcessMemoryLimit"] != LIMIT
            or info["JobMemoryLimit"] != LIMIT
            or info["BasicLimitInformation"]["LimitFlags"] & _flags(j) != _flags(j)):
        raise RuntimeError("invalid Windows job membership or limits")


def guarded_worker():
    if (not __debug__ or not sys.dont_write_bytecode or not os.environ.get(V2I_JOB)
            or any(os.environ.get(k) != v for k, v in ENV.items())):
        raise RuntimeError("use the V2-I launcher with the fixed thread environment")
    import win32job as j
    job = j.OpenJobObject(4, False, os.environ[V2I_JOB])
    try:
        _check_job(j, job, -1)
    finally:
        job.Close()
    import torch
    if torch.version.cuda is not None or torch.version.hip is not None:
        raise RuntimeError("CPU-only Torch required")
    torch.set_num_threads(4)
    assert torch.get_num_threads() == 4


def new_run(mode):
    guarded_worker()
    git_guard()
    import torch
    return dict(**POLICY, schema=MODULES[mode] + "_v1", head=HEAD, device="cpu",
                threads=torch.get_num_threads(), torch_version=str(torch.__version__),
                source_sha256=sources(mode), status="INCOMPLETE")


def _write(pending, data):
    temp = pending.with_suffix(".tmp")
    with temp.open("x", encoding="utf8", newline="\n") as f:
        json.dump(data, f, ensure_ascii=True, allow_nan=False, separators=(",", ":"))
        f.write("\n")
    os.replace(temp, pending)


def checkpoint(mode, data, start, complete=False):
    from .phase2_v2_116tok_cpu_ablation import peak_private
    policy_guard(data)
    path = OUTPUTS[mode]
    if path.exists() or os.environ.get("V2I_MODE") != mode:
        raise RuntimeError("invalid audit destination")
    data.update(status="WORKER_COMPLETE" if complete else "INCOMPLETE",
                wall_time_s=time.perf_counter() - start, peak_private_memory_bytes=peak_private())
    assert 0 < data["peak_private_memory_bytes"] <= LIMIT
    if complete:
        data.pop("progress", None)
        assert data["source_sha256"] == sources(mode)
    _write(path.with_suffix(".partial.json"), data)


def validate_receipt(mode, data):
    policy_guard(data)
    assert data["schema"] == MODULES[mode] + "_v1" and data["head"] == HEAD
    assert data["status"] == "COMPLETE" and data["device"] == "cpu" and data["threads"] == 4
    assert data["source_sha256"] == sources(mode)
    e = data["execution_audit"]
    assert e["attached_suspended"] is True and e["exit_code"] == 0 and e["environment"] == ENV
    assert 0 < data["peak_private_memory_bytes"] <= e["PeakPagefileUsage"] <= LIMIT
    assert 0 < e["PeakJobMemoryUsed"] <= e["process_and_job_commit_limit_bytes"] == LIMIT
    assert e["PeakWorkingSetSize"] > 0 and 0 < data["wall_time_s"] <= e["wall_time_s"]
    assert data["reference_sha256"] == {n: sha(RESULTS / n) for n, _ in ARCHIVES.values()}


def measured_child(mode, args):
    import _winapi as win
    import msvcrt
    import win32job as j
    import win32process as proc

    name = "V2I_" + uuid.uuid4().hex
    job = j.CreateJobObject(None, name)
    hp = ht = None
    try:
        cls = j.JobObjectExtendedLimitInformation
        info = j.QueryInformationJobObject(job, cls)
        info["BasicLimitInformation"]["LimitFlags"] |= _flags(j)
        info["ProcessMemoryLimit"] = info["JobMemoryLimit"] = LIMIT
        j.SetInformationJobObject(job, cls, info)
        env = {**os.environ, **ENV, V2I_JOB: name, "V2I_MODE": mode, "PYTEST_ADDOPTS": "",
               "PYTEST_PLUGINS": "", "GIT_OPTIONAL_LOCKS": "0"}
        if mode == "pytest":
            env["V2H_JOB"] = name
        cmd = subprocess.list2cmdline([sys.executable, "-B", "-u", "-m", *args])
        si = subprocess.STARTUPINFO()
        si.dwFlags |= subprocess.STARTF_USESTDHANDLES
        with open(os.devnull, "rb") as null:
            handles = [msvcrt.get_osfhandle(s.fileno()) for s in (null, sys.stdout, sys.stderr)]
            si.hStdInput, si.hStdOutput, si.hStdError = handles
            si.lpAttributeList = {"handle_list": list(set(handles))}
            saved = {h: os.get_handle_inheritable(h) for h in handles}
            try:
                for h in saved:
                    os.set_handle_inheritable(h, True)
                hp, ht, pid, _ = win.CreateProcess(
                    sys.executable, cmd, None, None, True, proc.CREATE_SUSPENDED, env, str(REPO), si
                )
            finally:
                for h, val in saved.items():
                    os.set_handle_inheritable(h, val)
        j.AssignProcessToJobObject(job, hp)
        _check_job(j, job, hp)
        if proc.ResumeThread(ht) != 1:
            raise RuntimeError("unexpected suspend count")
        while win.WaitForSingleObject(hp, 1000) == win.WAIT_TIMEOUT:
            pass
        code = win.GetExitCodeProcess(hp)
        times = [ctypes.c_uint64() for _ in range(4)]
        timer = ctypes.WinDLL("kernel32", use_last_error=True).GetProcessTimes
        if not timer(ctypes.c_void_p(hp), *(ctypes.byref(v) for v in times)):
            raise ctypes.WinError(ctypes.get_last_error())
        mem = proc.GetProcessMemoryInfo(hp)
        final = j.QueryInformationJobObject(job, cls)
        audit = dict(exit_code=code, worker_pid=pid,
                     wall_time_s=(times[1].value - times[0].value) / 1e7,
                     cpu_time_s=(times[2].value + times[3].value) / 1e7,
                     PeakPagefileUsage=mem["PeakPagefileUsage"], PeakWorkingSetSize=mem["PeakWorkingSetSize"],
                     PeakJobMemoryUsed=final["PeakJobMemoryUsed"], process_and_job_commit_limit_bytes=LIMIT,
                     attached_suspended=True, environment=ENV)
        print("execution_audit", json.dumps(audit), flush=True)
        if not (0 < audit["PeakPagefileUsage"] <= LIMIT and 0 < audit["PeakJobMemoryUsed"] <= LIMIT):
            raise RuntimeError("invalid child commit measurement")
        return audit
    except BaseException:
        if hp is not None and win.GetExitCodeProcess(hp) == 259:
            win.TerminateProcess(hp, 1)
        raise
    finally:
        for h in (ht, hp):
            if h is not None:
                win.CloseHandle(h)
        job.Close()


def _tests(paths):
    allowed = {ROOT / t for t in REGRESSION_TESTS}
    normalized = [Path(arg).resolve() for arg in paths]
    if not paths or any(p not in allowed or not p.is_file() for p in normalized):
        raise ValueError("specify only allowed regression test files")
    return [p.relative_to(REPO).as_posix() for p in normalized]


def main():
    if os.name != "nt" or not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        raise RuntimeError("Windows with assertions required")
    mode, *rest = sys.argv[1:]
    if mode == "_pytest":
        guarded_worker()
        import pytest
        return pytest.main(["-p", "no:cacheprovider", "-q", "-rs", *_tests(rest)])
    git_guard()
    if mode == "pytest":
        args = [__package__ + ".phase2_v2i_runtime", "_pytest", *_tests(rest)]
        return measured_child(mode, args)["exit_code"]
    if mode not in MODULES or rest:
        raise ValueError("expected screen, confirm5 or pytest <files>")
    out = OUTPUTS[mode]
    pending = out.with_suffix(".partial.json")
    if any(f.exists() for f in (out, pending, pending.with_suffix(".tmp"))):
        raise FileExistsError("preserve previous results and incomplete runs")
    if mode == "confirm5" and not OUTPUTS["screen"].is_file():
        raise FileNotFoundError("finalized screen required")
    # Reserve this run exclusively; a failed worker cannot finalize a stale file.
    with pending.open("x", encoding="utf8") as f:
        json.dump(dict(status="INCOMPLETE", **POLICY), f)
    audit = measured_child(mode, [__package__ + "." + MODULES[mode]])
    if audit["exit_code"]:
        return audit["exit_code"]
    git_guard()
    data = decode(pending.read_bytes())
    assert data["status"] == "WORKER_COMPLETE"
    data.update(status="COMPLETE", execution_audit=audit)
    validate_receipt(mode, data)
    if mode == "confirm5":
        assert data["screen_sha256"] == sha(OUTPUTS["screen"])
    _write(pending, data)
    from research.stage10.common.contracts import check_hygiene
    checks = check_hygiene([pending], max_file_bytes=128 * 1024**2)
    if checks["hygiene_hits"] or checks["files_scanned"] != 1:
        raise RuntimeError("hygiene check failed")
    pending.rename(out)  # Atomic, no overwrite on Windows.
    print("finalized", out.name, out.stat().st_size, sha(out), flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
