"""Windows launcher for the two fixed CPU diagnostics and their pytest runs.

Use `python -m research.stage14_open_signal.phase2_v2e_runtime direct` or
`... packet` or `... pytest <files>`. Suspend before the first instruction,
attach to a private commit limited job, keep the handle past child exit.
"""

from __future__ import annotations

import ctypes
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import uuid

LIMIT = 2_999_984_128
ENV = dict(
    OMP_NUM_THREADS="4",
    MKL_NUM_THREADS="4",
    PYTHONDONTWRITEBYTECODE="1",
    OPENBLAS_NUM_THREADS="1",
    PYTEST_DISABLE_PLUGIN_AUTOLOAD="1",
)
POLICY = dict(
    classification="DIAGNOSTIC_HISTORY_ONLY", selected_arm=None, phase3a_admitted=False, gpu_spend_usd=0.0
)
ROOT = Path(__file__).resolve().parent
MODULES = {"direct": "phase2_v2e_interference_cpu_audit", "packet": "phase2_v2e_116tok_cpu_audit"}
OUTPUTS = {
    k: ROOT / "results_phase2_v2" / (name + ".json")
    for k, name in [("direct", MODULES["direct"]), ("packet", "phase2_v2e_116tok_4ep_cpu_audit")]
}


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def guarded_worker():
    import win32job as j
    import torch

    if torch.version.cuda is not None or any(os.environ.get(k) != v for k, v in ENV.items()):
        raise RuntimeError("CPU-only Torch and fixed thread environment required")
    job = j.OpenJobObject(4, False, os.environ["V2E_JOB"])  # JOB_OBJECT_QUERY
    info = j.QueryInformationJobObject(job, j.JobObjectExtendedLimitInformation)
    if (
        not j.IsProcessInJob(-1, job)
        or info["ProcessMemoryLimit"] != LIMIT
        or info["JobMemoryLimit"] != LIMIT
    ):
        raise RuntimeError("launch via phase2_v2e_runtime")
    torch.set_num_threads(4)


def measured_child(args):
    import _winapi as win
    import win32job as j
    import win32process as p
    import msvcrt

    name = "V2E_" + uuid.uuid4().hex
    job = j.CreateJobObject(None, name)
    cls = j.JobObjectExtendedLimitInformation
    info = j.QueryInformationJobObject(job, cls)
    info["BasicLimitInformation"]["LimitFlags"] |= (
        j.JOB_OBJECT_LIMIT_PROCESS_MEMORY
        | j.JOB_OBJECT_LIMIT_JOB_MEMORY
        | j.JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE
    )
    info["ProcessMemoryLimit"] = info["JobMemoryLimit"] = LIMIT
    j.SetInformationJobObject(job, cls, info)
    env = {**os.environ, **ENV, "V2E_JOB": name}
    command = subprocess.list2cmdline([sys.executable, "-u", "-m", *args])
    startup = subprocess.STARTUPINFO()
    startup.dwFlags |= subprocess.STARTF_USESTDHANDLES
    with open(os.devnull, "rb") as null:
        handles = [msvcrt.get_osfhandle(f.fileno()) for f in (null, sys.stdout, sys.stderr)]
        startup.hStdInput, startup.hStdOutput, startup.hStdError = handles
        startup.lpAttributeList = {"handle_list": list(set(handles))}
        old = {h: os.get_handle_inheritable(h) for h in handles}
        try:
            for h in old:
                os.set_handle_inheritable(h, True)
            hp, ht, _, _ = win.CreateProcess(
                sys.executable, command, None, None, True, p.CREATE_SUSPENDED, env, None, startup
            )
        finally:
            for h, val in old.items():
                os.set_handle_inheritable(h, val)
    try:
        j.AssignProcessToJobObject(job, hp)
        check = j.QueryInformationJobObject(job, cls)
        if (
            not j.IsProcessInJob(hp, job)
            or check["ProcessMemoryLimit"] != check["JobMemoryLimit"]
            or check["JobMemoryLimit"] != LIMIT
        ):
            raise RuntimeError("kernel guard rejected")
        if p.ResumeThread(ht) != 1:
            raise RuntimeError("unexpected suspend count")
        while win.WaitForSingleObject(hp, 1000) == win.WAIT_TIMEOUT:
            pass
        code = win.GetExitCodeProcess(hp)
        times = [ctypes.c_uint64() for _ in range(4)]
        timer = ctypes.WinDLL("kernel32", use_last_error=True).GetProcessTimes
        if not timer(ctypes.c_void_p(hp), *(ctypes.byref(v) for v in times)):
            raise ctypes.WinError(ctypes.get_last_error())
        mem = p.GetProcessMemoryInfo(hp)
        audit = dict(
            exit_code=code,
            wall_time_s=(times[1].value - times[0].value) / 1e7,
            PeakPagefileUsage=mem["PeakPagefileUsage"],
            PeakWorkingSetSize=mem["PeakWorkingSetSize"],
            process_and_job_commit_limit_bytes=LIMIT,
            attached_suspended=True,
            environment=ENV,
        )
        print("execution_audit", json.dumps(audit), flush=True)
        if not 0 < audit["PeakPagefileUsage"] <= LIMIT:
            raise RuntimeError("invalid child memory measurement")
        return audit
    except BaseException:
        if win.GetExitCodeProcess(hp) == 259:
            win.TerminateProcess(hp, 1)
        raise
    finally:
        win.CloseHandle(ht)
        win.CloseHandle(hp)
        job.Close()


def main():
    mode, *rest = sys.argv[1:]
    if mode == "pytest":
        if not rest:
            raise ValueError("specify test files")
        return measured_child(["pytest", "-p", "no:cacheprovider", "-q", "-rs", *rest])["exit_code"]
    if rest or mode not in MODULES:
        raise ValueError("expected direct, packet, or pytest")
    out = OUTPUTS[mode]
    pending = out.with_suffix(".partial.json")
    if out.exists() or pending.exists():
        raise FileExistsError("preserve previous audit")
    audit = measured_child([__package__ + "." + MODULES[mode]])
    if audit["exit_code"]:
        return audit["exit_code"]
    data = json.loads(pending.read_text("utf8"))
    assert data["status"] == "COMPLETE" and all(data[k] == v for k, v in POLICY.items())
    data["execution_audit"] = audit
    pending.write_text(
        json.dumps(data, ensure_ascii=True, allow_nan=False, separators=(",", ":")) + "\n", "utf8"
    )
    from research.stage10.common.contracts import check_hygiene

    if check_hygiene([pending])["hygiene_hits"]:
        raise RuntimeError("hygiene check failed")
    pending.rename(out)
    print("finalized", out.name, out.stat().st_size, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
