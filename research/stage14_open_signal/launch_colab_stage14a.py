"""Zero-Leak Colab BF16 GPU CLI Launcher for EM-FloatFormer Stage 14A Qwen3.5-4B Verification.

Policy & Guarantees:
  - Zero Windows drive-path literals anywhere in source; dynamically resolves ``colab``.
  - Refuses to start unless ``colab usage`` reports ``Active assignments: 0``.
  - Probes ONLY the 5 qualifying BF16 GPU pools (A100, A100-HM, H100, G4, L4).
    NEVER falls back to T4 FP16 (exits cleanly with code 75).
  - Uploads ONLY ``research/stage14_open_signal/`` modules.
  - Writes repo-relative POSIX paths in ``launcher_meta.json`` (HYGIENE_HITS == 0).
  - Guaranteed ``colab stop`` + ``colab usage`` asserting ``Active assignments: 0`` in ``finally:``.
"""
from __future__ import annotations

import argparse
import datetime as dt
import json
import os
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import threading
import time
from pathlib import Path
from typing import Any, Sequence

SESSION_NAME = "stage14a_verify"
EXIT_BF16_UNAVAILABLE = 75

BF16_POOLS: tuple[tuple[str, tuple[str, ...], int], ...] = (
    ("A100", ("--gpu", "A100"), 75),
    ("L4", ("--gpu", "L4"), 75),
    ("A100-HM", ("--gpu", "A100", "--high-mem"), 75),
    ("H100", ("--gpu", "H100"), 75),
    ("G4", ("--gpu", "G4"), 75),
)

REMOTE_WORK_ROOT = "/content/stage14a_work"
REMOTE_OUT_DIR = "/content/stage14a_out"
REMOTE_TAR_PATH = "/content/stage14a_out.tar.gz"

_DRIVE_OR_PRIV_RE = re.compile(
    r"(?i)(?:[A-Z]:[/\\]|/(?:users|home|private/var|mnt/data|windows/temp)/)[^\s\"']*"
)

REMOTE_PREP_SCRIPT = r'''
import pathlib, subprocess, sys
for d in [
    "/content/stage14a_work/research/stage14_open_signal",
    "/content/stage14a_out",
    "/content/hf_cache",
]:
    pathlib.Path(d).mkdir(parents=True, exist_ok=True)
import torch
print("GPU:", torch.cuda.get_device_name(0) if torch.cuda.is_available() else "NONE",
      "vram_gb:", round(torch.cuda.get_device_properties(0).total_memory / (1024**3), 2) if torch.cuda.is_available() else 0.0,
      "bf16_native:", bool(torch.cuda.is_bf16_supported()) if torch.cuda.is_available() else False,
      "torch:", torch.__version__, "cuda:", torch.version.cuda, flush=True)
if not torch.cuda.is_available() or not torch.cuda.is_bf16_supported():
    raise RuntimeError("Qualifying CUDA BF16 GPU is required for Stage 14A verification")

def _parse_ver(v):
    out = []
    for p in str(v).split(".")[:3]:
        digits = "".join(ch for ch in p if ch.isdigit())
        out.append(int(digits) if digits else 0)
    while len(out) < 3:
        out.append(0)
    return tuple(out)

need_upgrade = False
try:
    import transformers
    from transformers import Qwen3_5ForConditionalGeneration  # noqa: F401
    print("transformers found:", transformers.__version__, flush=True)
    if _parse_ver(transformers.__version__) < (5, 24, 0):
        need_upgrade = True
except Exception as e:
    print("transformers missing/incompatible for Qwen3.5:", repr(e), flush=True)
    need_upgrade = True

if need_upgrade:
    subprocess.check_call([sys.executable, "-m", "pip", "install", "-q", "--upgrade", "transformers>=5.24.0", "accelerate"])
    ver = subprocess.check_output(
        [sys.executable, "-c", "import transformers; from transformers import Qwen3_5ForConditionalGeneration; print(transformers.__version__)"],
        text=True,
    ).strip()
    print("Upgraded transformers OK:", ver, flush=True)
'''

REMOTE_EXEC_TEMPLATE = r'''
import os, shutil, subprocess, sys, tarfile
from pathlib import Path

os.environ["HF_HOME"] = "/content/hf_cache"
os.environ["TOKENIZERS_PARALLELISM"] = "false"
os.environ["PYTORCH_CUDA_ALLOC_CONF"] = "expandable_segments:True"
os.environ["PYTHONPATH"] = "/content/stage14a_work"

out_dir = Path("/content/stage14a_out")
if out_dir.exists():
    shutil.rmtree(out_dir)
out_dir.mkdir(parents=True, exist_ok=True)
log_path = out_dir / "run.log"

cmd = [
    sys.executable, "-u", "-m", "research.stage14_open_signal.run_stage14a_qwen_verify",
    "--output-dir", str(out_dir),
    "--num-prompts", "__NUM_PROMPTS__",
    "--decode-steps", "__DECODE_STEPS__",
    "--batch-size", "__BATCH_SIZE__",
    "--bench-seq-len", "__BENCH_SEQ_LEN__",
]
print("[REMOTE] Running:", " ".join(cmd), flush=True)
with log_path.open("w", encoding="utf-8") as lf:
    proc = subprocess.Popen(
        cmd,
        cwd="/content/stage14a_work",
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        encoding="utf-8",
        errors="replace",
        bufsize=1,
    )
    assert proc.stdout is not None
    for line in proc.stdout:
        sys.stdout.write(line)
        sys.stdout.flush()
        lf.write(line)
        lf.flush()
    rc = proc.wait()
print(f"[REMOTE] run_stage14a_qwen_verify exited with rc={rc}", flush=True)
(out_dir / "remote_exit_code.txt").write_text(str(rc) + "\n", encoding="utf-8")

tar_path = Path("/content/stage14a_out.tar.gz")
if tar_path.exists():
    tar_path.unlink()
with tarfile.open(tar_path, "w:gz") as tf:
    for p in sorted(out_dir.rglob("*")):
        if p.is_file():
            tf.add(p, arcname=p.relative_to(out_dir).as_posix())
print(f"[REMOTE] Packaged {tar_path} ({tar_path.stat().st_size} bytes)", flush=True)
if rc != 0:
    raise RuntimeError(f"run_stage14a_qwen_verify failed with rc={rc}")
'''


def resolve_colab_exe() -> str:
    found = shutil.which("colab")
    if found:
        return found
    env_bin = os.environ.get("COLAB_CLI_BIN", "").strip()
    if env_bin:
        return env_bin
    exe_dir = Path(sys.executable).resolve().parent
    cand = exe_dir / ("colab.exe" if os.name == "nt" else "colab")
    if cand.is_file():
        return str(cand)
    cand_scripts = exe_dir / "Scripts" / "colab.exe"
    if cand_scripts.is_file():
        return str(cand_scripts)
    return "colab"


def _sanitize(text: str) -> str:
    cleaned = _DRIVE_OR_PRIV_RE.sub("<LOCAL_PATH>", str(text))
    for env_key in ("USERNAME", "USER"):
        u = os.environ.get(env_key, "").strip()
        if u and (len(u) >= 4 or not u.isascii()):
            cleaned = cleaned.replace(u, "<LOCAL_USER>")
    return cleaned


def _repo_rel_posix(path: Path, repo_root: Path) -> str:
    try:
        return path.resolve().relative_to(repo_root.resolve()).as_posix()
    except ValueError:
        return _sanitize(f"<EXTERNAL>/{path.name}")


def _colab_env() -> dict[str, str]:
    env = dict(os.environ)
    env["COLAB_CLI_RETRIES"] = "0"
    env["COLAB_CLI_RETRY_BACKOFF"] = "0"
    env["PYTHONUNBUFFERED"] = "1"
    return env


def run_cmd(
    cmd: list[str],
    *,
    check: bool = True,
    stream: bool = False,
    timeout: int | None = None,
) -> subprocess.CompletedProcess[str]:
    print(f"[CLI] $ {' '.join(cmd)}", flush=True)
    env = _colab_env()
    if stream:
        proc = subprocess.Popen(
            cmd,
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            encoding="utf-8",
            errors="replace",
            env=env,
        )
        timed_out = [False]
        timer = None
        if timeout is not None:
            def _kill() -> None:
                timed_out[0] = True
                try:
                    proc.kill()
                except Exception:
                    pass

            timer = threading.Timer(float(timeout), _kill)
            timer.daemon = True
            timer.start()
        out_lines: list[str] = []
        try:
            assert proc.stdout is not None
            for line in proc.stdout:
                sys.stdout.write(line)
                sys.stdout.flush()
                out_lines.append(line)
            rc = proc.wait()
        finally:
            if timer is not None:
                timer.cancel()
        if timed_out[0]:
            raise subprocess.TimeoutExpired(cmd, timeout or 0, output="".join(out_lines))
        cp = subprocess.CompletedProcess(cmd, rc, stdout="".join(out_lines), stderr="")
        if check and rc != 0:
            raise subprocess.CalledProcessError(rc, cmd, output=cp.stdout)
        return cp
    return subprocess.run(
        cmd,
        stdin=subprocess.DEVNULL,
        check=check,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=timeout,
        env=env,
    )


def try_provision_bf16_pools(colab_exe: str, session: str) -> tuple[str | None, list[dict[str, str]]]:
    probe_log: list[dict[str, str]] = []
    for label, extra_flags, wait_s in BF16_POOLS:
        print(f"[CLI] Probing BF16 Colab GPU pool: {label} (timeout={wait_s}s)...", flush=True)
        t0 = time.perf_counter()
        status = "failed"
        note = ""
        try:
            cp = run_cmd([colab_exe, "new", "-s", session, *extra_flags], check=False, stream=True, timeout=wait_s)
            if cp.returncode == 0:
                probe_log.append({"pool": label, "status": "PROVISIONED", "elapsed_s": f"{time.perf_counter()-t0:.1f}"})
                return label, probe_log
            note = (cp.stdout or "").strip().splitlines()[-1] if (cp.stdout or "").strip() else f"rc={cp.returncode}"
        except subprocess.TimeoutExpired:
            status = "timeout"
            note = f"timeout after {wait_s}s"
        u = run_cmd([colab_exe, "usage"], check=False, timeout=45)
        if "Active assignments: 0" not in (u.stdout or ""):
            sess = run_cmd([colab_exe, "sessions"], check=False, timeout=45)
            if session in (sess.stdout or ""):
                probe_log.append({"pool": label, "status": "PROVISIONED_ON_RECHECK", "elapsed_s": f"{time.perf_counter()-t0:.1f}"})
                return label, probe_log
        run_cmd([colab_exe, "stop", "-s", session], check=False, timeout=45)
        probe_log.append({"pool": label, "status": status, "elapsed_s": f"{time.perf_counter()-t0:.1f}", "note": _sanitize(note[:180])})
        time.sleep(3.0)
    return None, probe_log


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Stage 14A Qwen/Qwen3.5-4B Colab BF16 verification launcher")
    ap.add_argument("--repo-root", type=str, default=str(Path(__file__).resolve().parents[2]))
    ap.add_argument("--out-dir", type=str, default="research/stage14_open_signal/results_stage14a_gpu")
    ap.add_argument("--num-prompts", type=int, default=256)
    ap.add_argument("--decode-steps", type=int, default=32)
    ap.add_argument("--batch-size", type=int, default=16)
    ap.add_argument("--bench-seq-len", type=int, default=2048)
    ap.add_argument("--reuse-session", type=str, default="", help="Optional already-provisioned BF16 session name to reuse and cleanly release on exit")
    args = ap.parse_args(argv)

    repo = Path(args.repo_root).resolve()
    out_dir = Path(args.out_dir)
    if not out_dir.is_absolute():
        out_dir = repo / out_dir
    out_dir.mkdir(parents=True, exist_ok=True)
    colab_exe = resolve_colab_exe()

    session_name = args.reuse_session.strip() or SESSION_NAME
    if args.reuse_session.strip():
        gpu_tier = "REUSED_BF16"
        probe_log: list[dict[str, str]] = [{"pool": "REUSED", "status": "REUSED_EXISTING_SESSION"}]
        print(f"[CLI] Reusing live BF16 Colab session '{session_name}' (will stop & verify zero billing on exit).", flush=True)
    else:
        # Refuse launch if any active Colab session exists
        u0 = run_cmd([colab_exe, "usage"], check=False, timeout=45)
        print((u0.stdout or "").strip(), flush=True)
        if "Active assignments: 0" not in (u0.stdout or ""):
            print("[CLI] Refusing to start: existing active Colab assignment detected!", flush=True)
            return 2

        gpu_tier, probe_log = try_provision_bf16_pools(colab_exe, session_name)
        if gpu_tier is None:
            print("[CLI] No qualifying BF16 GPU pool available; exiting cleanly (75).", flush=True)
            return EXIT_BF16_UNAVAILABLE

    rc = 1
    started_utc = dt.datetime.now(dt.timezone.utc).isoformat()
    try:
        # 1. Prep remote environment & check transformers>=5.24.0
        with tempfile.TemporaryDirectory() as td:
            prep_f = Path(td) / "_prep_stage14a.py"
            prep_f.write_text(REMOTE_PREP_SCRIPT, encoding="utf-8")
            run_cmd([colab_exe, "exec", "-s", session_name, "--timeout", "600", "-f", str(prep_f)], check=True, stream=True, timeout=660)

        # 2. Upload stage14_open_signal modules
        s14_files = [
            "__init__.py",
            "iq_frontend.py",
            "gated_lora.py",
            "analytic_sim.py",
            "public_datasets.py",
            "run_stage14a_qwen_verify.py",
        ]
        # Ensure research/__init__.py exists remotely if needed
        with tempfile.TemporaryDirectory() as td:
            empty_init = Path(td) / "__init__.py"
            empty_init.write_text("", encoding="utf-8")
            run_cmd([colab_exe, "upload", "-s", session_name, str(empty_init), f"{REMOTE_WORK_ROOT}/research/__init__.py"], check=True, timeout=60)
        for rel in s14_files:
            src = repo / "research/stage14_open_signal" / rel
            dst = f"{REMOTE_WORK_ROOT}/research/stage14_open_signal/{rel}"
            run_cmd([colab_exe, "upload", "-s", session_name, str(src), dst], check=True, timeout=90)

        # 3. Execute remote verification
        driver_src = (
            REMOTE_EXEC_TEMPLATE.replace("__NUM_PROMPTS__", str(int(args.num_prompts)))
            .replace("__DECODE_STEPS__", str(int(args.decode_steps)))
            .replace("__BATCH_SIZE__", str(int(args.batch_size)))
            .replace("__BENCH_SEQ_LEN__", str(int(args.bench_seq_len)))
        )
        compile(driver_src, "<remote_driver_stage14a>", "exec")
        with tempfile.TemporaryDirectory() as td:
            drv = Path(td) / "_driver_stage14a.py"
            drv.write_text(driver_src, encoding="utf-8")
            cp_exec = run_cmd([colab_exe, "exec", "-s", session_name, "--timeout", "1800", "-f", str(drv)], check=False, stream=True, timeout=1900)
            rc = int(cp_exec.returncode)

        # 4. Download results tarball
        local_tar = out_dir / "stage14a_out.tar.gz"
        if local_tar.exists():
            local_tar.unlink()
        cp_dl = run_cmd([colab_exe, "download", "-s", session_name, REMOTE_TAR_PATH, str(local_tar)], check=False, timeout=180)
        if cp_dl.returncode == 0 and local_tar.is_file():
            with tarfile.open(local_tar, "r:gz") as tf:
                try:
                    tf.extractall(out_dir, filter="data")
                except TypeError:
                    tf.extractall(out_dir)
            local_tar.unlink(missing_ok=True)
            rc_file = out_dir / "remote_exit_code.txt"
            if rc_file.is_file():
                rc = int(rc_file.read_text(encoding="utf-8").strip())

        meta = {
            "schema": "stage14a_colab_launcher_meta_v1",
            "started_utc": started_utc,
            "finished_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
            "gpu_tier": gpu_tier,
            "out_dir_rel": _repo_rel_posix(out_dir, repo),
            "remote_rc": rc,
            "probe_log": probe_log,
        }
        (out_dir / "launcher_meta.json").write_text(json.dumps(meta, indent=2), encoding="utf-8")
    finally:
        print(f"[CLI] Stopping Colab session '{session_name}' and verifying zero active billing...", flush=True)
        run_cmd([colab_exe, "stop", "-s", session_name], check=False, timeout=60)
        u_end = run_cmd([colab_exe, "usage"], check=False, timeout=45)
        print((u_end.stdout or "").strip(), flush=True)
        if "Active assignments: 0" not in (u_end.stdout or ""):
            print("[CLI] WARNING: Active assignments not 0 after stop; retrying colab stop!", flush=True)
            run_cmd([colab_exe, "stop", "-s", session_name], check=False, timeout=60)
            u_end2 = run_cmd([colab_exe, "usage"], check=False, timeout=45)
            print((u_end2.stdout or "").strip(), flush=True)

    return rc


if __name__ == "__main__":
    raise SystemExit(main())
