"""Windows CPU-only launcher: audit, stage_a_cpu, pytest <tests>.

The suspend/assign/resume sequence and post-exit counters are from V2-F.
The kernel limits commit, not the resident bytes of shared file mappings.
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
    classification="DIAGNOSTIC_HISTORY_ONLY",
    selected_arm=None,
    phase3a_admitted=False,
    gpu_spend_usd=0.0,
)
ROOT = Path(__file__).resolve().parent
MODULES = {"audit": "phase2_v2h_full116_cpu_audit", "stage_a_cpu": "launch_colab_phase2_v2h_stage_a"}
RESULTS = ROOT / "results_phase2_v2"
OUTPUTS = {
    "audit": RESULTS / "phase2_v2h_s1_s2_full116_cpu_audit.json",
    "stage_a_cpu": RESULTS / "phase2_v2h_stage_a_cpu_smoke.json",
}
HEAD = "43b7e57dd747d8151c924dd4fa50f43485161e7d"


def sources(mode):
    modules = [
        "phase2_v2h_encoder", "phase2_v2h_runtime", "phase2_v2h_prereg_manifest", MODULES[mode],
        "phase2_v2e_encoder", "phase2_v2e_116tok", "phase2_v2_116tok", "phase2_v2_116tok_cpu_ablation",
        "phase2_v2a_cpu_ablation", "phase2_v2_interface", "phase2_cpu_forensics", "phase2_eval",
        "phase1_legibility_probe", "phase1_option_a_probe", "public_datasets", "iq_frontend",
        "phase2_relational_encoder", "analytic_sim", "atomic_suite", "structured_eval", "phase2_ssl_data",
        "phase2_v2f_encoder", "phase2_v2g_host_amp32", "phase2_v2g_prereg", "colab_utils",
    ]
    if mode == "audit":
        modules.extend(["phase2_v2f_4ep_role_audit", "phase2_v2f_mixed_rf_audit", "phase2_v2f_runtime",
                        "phase2_v2e_116tok_cpu_audit", "phase2_v2e_interference_cpu_audit", "phase2_v2e_runtime"])
    else:
        modules.extend(["phase2_v2h_smoke", "launch_colab_phase2", "phase2_ssl_pretrain"])
    files = [m + ".py" for m in modules] + ["configs/phase2_ssl_screen.json", "results_phase2/phase2_step12_screen_report.json",
                                          "../stage10/common/contracts.py"]
    return {name: sha(ROOT / name) for name in files}


def new_run(mode):
    import torch

    guarded_worker()
    if not __debug__ or subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip() != HEAD:
        raise RuntimeError("assertions and pinned revision required")
    return dict(
        **POLICY,
        schema=MODULES[mode] + "_v1",
        head=HEAD,
        device="cpu",
        threads=torch.get_num_threads(),
        torch_version=str(torch.__version__),
        source_sha256=sources(mode),
    )


def checkpoint(mode, data, start, complete=False):
    import time
    from .phase2_v2_116tok_cpu_ablation import peak_private

    data.update(
        status="COMPLETE" if complete else "INCOMPLETE",
        peak_private_memory_bytes=peak_private(),
        wall_time_s=time.perf_counter() - start,
    )
    if complete and sources(mode) != data["source_sha256"]:
        raise RuntimeError("source changed during execution")
    out = OUTPUTS[mode].with_suffix(".partial.json")
    tmp = out.with_suffix(".tmp")
    tmp.write_text(json.dumps(data, allow_nan=False, separators=(",", ":")) + chr(10), "utf8")
    os.replace(tmp, out)


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def guarded_worker():
    import win32job as j
    import torch

    if torch.version.cuda is not None or any(os.environ.get(k) != v for k, v in ENV.items()):
        raise RuntimeError("CPU-only Torch and fixed thread environment required")
    job = j.OpenJobObject(4, False, os.environ["V2H_JOB"])  # JOB_OBJECT_QUERY
    info = j.QueryInformationJobObject(job, j.JobObjectExtendedLimitInformation)
    if (
        not j.IsProcessInJob(-1, job)
        or info["ProcessMemoryLimit"] != LIMIT
        or info["JobMemoryLimit"] != LIMIT
    ):
        raise RuntimeError("launch via phase2_v2h_runtime")
    torch.set_num_threads(4)


def measured_child(args):
    import _winapi as win
    import win32job as j
    import win32process as p
    import msvcrt

    name = "V2H_" + uuid.uuid4().hex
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
    env = {**os.environ, **ENV, "V2H_JOB": name}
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
        final = j.QueryInformationJobObject(job, cls)
        audit = dict(
            exit_code=code,
            wall_time_s=(times[1].value - times[0].value) / 1e7,
            PeakPagefileUsage=mem["PeakPagefileUsage"],
            PeakWorkingSetSize=mem["PeakWorkingSetSize"],
            PeakJobMemoryUsed=final["PeakJobMemoryUsed"],
            process_and_job_commit_limit_bytes=LIMIT,
            attached_suspended=True,
            environment=ENV,
        )
        print("execution_audit", json.dumps(audit), flush=True)
        if not (0 < audit["PeakPagefileUsage"] <= LIMIT and 0 < audit["PeakJobMemoryUsed"] <= LIMIT):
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
    if os.name != "nt" or not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        raise RuntimeError("assertions required")
    if mode == "pytest":
        if not rest:
            raise ValueError("specify test files")
        return measured_child(["pytest", "-p", "no:cacheprovider", "-q", "-rs", *rest])["exit_code"]
    if rest or mode not in MODULES:
        raise ValueError("expected audit, stage_a_cpu, or pytest")
    out = OUTPUTS[mode]
    pending = out.with_suffix(".partial.json")
    if out.exists() or pending.exists():
        raise FileExistsError("preserve previous audit")
    args = [__package__ + "." + MODULES[mode]]
    if mode == "stage_a_cpu":
        args.append("--cpu-smoke")
    audit = measured_child(args)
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
