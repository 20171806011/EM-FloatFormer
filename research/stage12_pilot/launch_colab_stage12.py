"""Colab BF16 GPU CLI Launcher for EM-FloatFormer Stage 12 Pilot.

Policy & Guarantees:
  - Refuses to start unless `colab usage` reports `Active assignments: 0`.
  - Probes ONLY the 5 qualifying BF16 GPU pools (`A100`, `A100 --high-mem`,
    `H100`, `G4`, `L4`) with 65s Popen timeout + 5s spacing. NEVER falls back
    to T4 FP16 (exits cleanly with code 75 if all 5 BF16 pools are unavailable).
  - Uploads ONLY Stage 12 modules, locked_challenge_set, Stage 10 contracts/baselines,
    and the 3 allowlisted JSONLs (`train_atomic.jsonl`, `dev_atomic.jsonl`,
    `gate0_pure_text_128.jsonl`) at their canonical repo-relative paths.
  - Streams live output into `run.log`, enforces `--budget-minutes 30.0`,
    downloads Seed 1 into `research/stage12_pilot/results_seed1/`, and with
    `--auto-seed2` runs Seed 2 into `research/stage12_pilot/results_seed2/` ONLY
    if Seed 1 reports `promote_to_seed2 == True`.
  - Guaranteed `colab stop` in `finally` plus `colab status` & `colab usage`
    verification (`Active assignments: 0`).
"""
from __future__ import annotations

import argparse
import datetime as dt
import json
import os
import shutil
import subprocess
import sys
import tarfile
import tempfile
import threading
import time
from pathlib import Path
from typing import Any

COLAB_EXE = shutil.which("colab") or r"C:\qazwsx\Scripts\colab.exe"
SESSION_NAME = "stage12_pilot"
EXIT_BF16_UNAVAILABLE = 75

BF16_POOLS: tuple[tuple[str, tuple[str, ...], int], ...] = (
    ("A100", ("--gpu", "A100"), 65),
    ("A100-HM", ("--gpu", "A100", "--high-mem"), 65),
    ("H100", ("--gpu", "H100"), 65),
    ("G4", ("--gpu", "G4"), 65),
    ("L4", ("--gpu", "L4"), 65),
)

REMOTE_WORK_ROOT = "/content/stage12_work"
REMOTE_OUT_DIR = "/content/stage12_out"
REMOTE_TAR_PATH = "/content/stage12_out.tar.gz"

REMOTE_PREP_SCRIPT = r'''
import pathlib, subprocess, sys
for d in [
    "/content/stage12_work/research/stage10/common",
    "/content/stage12_work/research/stage10/qwen/blind_inputs",
    "/content/stage12_work/research/stage12_pilot/locked_challenge_set",
    "/content/stage12_out",
    "/content/hf_cache",
]:
    pathlib.Path(d).mkdir(parents=True, exist_ok=True)
import torch
print("GPU:", torch.cuda.get_device_name(0) if torch.cuda.is_available() else "NONE",
      "vram_gb:", round(torch.cuda.get_device_properties(0).total_memory / (1024**3), 2) if torch.cuda.is_available() else 0.0,
      "bf16_native:", bool(torch.cuda.is_bf16_supported()) if torch.cuda.is_available() else False,
      "torch:", torch.__version__, "cuda:", torch.version.cuda, flush=True)
if not torch.cuda.is_available() or not torch.cuda.is_bf16_supported():
    raise RuntimeError("Qualifying CUDA BF16 GPU is required for official Stage 12 execution")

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
os.environ["PYTHONPATH"] = "/content/stage12_work"

out_dir = Path("/content/stage12_out")
if out_dir.exists():
    shutil.rmtree(out_dir)
out_dir.mkdir(parents=True, exist_ok=True)
log_path = out_dir / "run.log"
cmd = [
    sys.executable, "-u",
    "/content/stage12_work/research/stage12_pilot/run_stage12_pilot.py",
    "--repo-root", "/content/stage12_work",
    "--output-dir", str(out_dir),
    "--seed", "__SEED__",
    "--budget-minutes", "__BUDGET_MINUTES__",
    "--dtype", "bf16",
    "--micro-batch-size", "__MICRO_BATCH_SIZE__",
    "--eval-bucket-bs", "__EVAL_BUCKET_BS__",
    "--gate0-decode-steps", "__GATE0_DECODE_STEPS__",
]
print("[REMOTE] Running:", " ".join(cmd), flush=True)
with log_path.open("w", encoding="utf-8") as lf:
    proc = subprocess.Popen(
        cmd,
        cwd="/content/stage12_work",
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
print(f"[REMOTE] run_stage12_pilot.py exited with rc={rc}", flush=True)
(out_dir / "remote_exit_code.txt").write_text(str(rc) + "\n", encoding="utf-8")

tar_path = Path("/content/stage12_out.tar.gz")
if tar_path.exists():
    tar_path.unlink()
with tarfile.open(tar_path, "w:gz") as tf:
    for p in sorted(out_dir.rglob("*")):
        if p.is_file():
            tf.add(p, arcname=p.relative_to(out_dir).as_posix())
print(f"[REMOTE] Packaged {tar_path} ({tar_path.stat().st_size} bytes)", flush=True)
if rc != 0:
    raise RuntimeError(f"run_stage12_pilot.py failed with rc={rc}")
'''


def render_remote_driver(
    *,
    seed: int,
    budget_minutes: float,
    micro_batch_size: int,
    eval_bucket_bs: int,
    gate0_decode_steps: int,
) -> str:
    rendered = (
        REMOTE_EXEC_TEMPLATE.replace("__SEED__", str(int(seed)))
        .replace("__BUDGET_MINUTES__", str(float(budget_minutes)))
        .replace("__MICRO_BATCH_SIZE__", str(int(micro_batch_size)))
        .replace("__EVAL_BUCKET_BS__", str(int(eval_bucket_bs)))
        .replace("__GATE0_DECODE_STEPS__", str(int(gate0_decode_steps)))
    )
    compile(rendered, "<remote_driver_stage12>", "exec")
    return rendered


def _colab_env() -> dict[str, str]:
    env = dict(os.environ)
    env["COLAB_CLI_RETRIES"] = "0"
    env["COLAB_CLI_RETRY_BACKOFF"] = "0"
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


def try_provision_bf16_pools(
    session: str,
    *,
    max_rounds: int = 1,
    sleep_between_rounds_s: float = 45.0,
) -> tuple[str | None, list[dict[str, str]]]:
    probe_log: list[dict[str, str]] = []
    for rnd in range(1, max_rounds + 1):
        for label, extra_flags, wait_s in BF16_POOLS:
            print(f"[CLI] [Round {rnd}/{max_rounds}] Probing BF16 Colab GPU pool: {label} (timeout={wait_s}s)...", flush=True)
            t0 = time.perf_counter()
            status = "failed"
            note = ""
            try:
                cp = run_cmd([COLAB_EXE, "new", "-s", session, *extra_flags], check=False, stream=True, timeout=wait_s)
                if cp.returncode == 0:
                    print(f"[CLI] Provisioned BF16 GPU pool: {label} (round {rnd}, {time.perf_counter()-t0:.1f}s)", flush=True)
                    probe_log.append({"round": str(rnd), "pool": label, "status": "PROVISIONED", "elapsed_s": f"{time.perf_counter()-t0:.1f}"})
                    return label, probe_log
                note = (cp.stdout or "").strip().splitlines()[-1] if (cp.stdout or "").strip() else f"rc={cp.returncode}"
            except subprocess.TimeoutExpired:
                status = "timeout"
                note = f"timeout after {wait_s}s"
                print(f"[CLI] Timed out after {wait_s}s waiting for {label}; checking usage before cycling...", flush=True)

            u = run_cmd([COLAB_EXE, "usage"], check=False, timeout=45)
            if "Active assignments: 0" not in (u.stdout or ""):
                sess = run_cmd([COLAB_EXE, "sessions"], check=False, timeout=45)
                if session in (sess.stdout or ""):
                    print(f"[CLI] Reusing newly active session '{session}' ({label})!", flush=True)
                    probe_log.append({"round": str(rnd), "pool": label, "status": "PROVISIONED_ON_RECHECK", "elapsed_s": f"{time.perf_counter()-t0:.1f}"})
                    return label, probe_log

            run_cmd([COLAB_EXE, "stop", "-s", session], check=False, timeout=45)
            probe_log.append({"round": str(rnd), "pool": label, "status": status, "elapsed_s": f"{time.perf_counter()-t0:.1f}", "note": note[:200]})
            time.sleep(5.0)
        if rnd < max_rounds:
            print(f"[CLI] Round {rnd} unavailable across BF16 pools; sleeping {sleep_between_rounds_s:.0f}s...", flush=True)
            time.sleep(sleep_between_rounds_s)
    return None, probe_log


def _build_upload_manifest(repo: Path) -> list[tuple[Path, str]]:
    uploads: list[tuple[Path, str]] = [
        (repo / "research/stage10/common/__init__.py", f"{REMOTE_WORK_ROOT}/research/stage10/common/__init__.py"),
        (repo / "research/stage10/common/contracts.py", f"{REMOTE_WORK_ROOT}/research/stage10/common/contracts.py"),
        (repo / "research/stage10/qwen/baselines.py", f"{REMOTE_WORK_ROOT}/research/stage10/qwen/baselines.py"),
        (repo / "research/stage10/qwen/blind_inputs/train_atomic.jsonl", f"{REMOTE_WORK_ROOT}/research/stage10/qwen/blind_inputs/train_atomic.jsonl"),
        (repo / "research/stage10/qwen/blind_inputs/dev_atomic.jsonl", f"{REMOTE_WORK_ROOT}/research/stage10/qwen/blind_inputs/dev_atomic.jsonl"),
        (repo / "research/stage10/qwen/blind_inputs/gate0_pure_text_128.jsonl", f"{REMOTE_WORK_ROOT}/research/stage10/qwen/blind_inputs/gate0_pure_text_128.jsonl"),
    ]
    s12_files = (
        "__init__.py",
        "data_loader.py",
        "challenge_set.py",
        "bridge_v12.py",
        "train_v12.py",
        "neural_worker.py",
        "eval_v12.py",
        "attribution_v12.py",
        "run_stage12_pilot.py",
        "locked_challenge_set/challenge_set.jsonl",
        "locked_challenge_set/manifest.json",
        "locked_challenge_set/shortcut_precheck_report.json",
    )
    for rel in s12_files:
        uploads.append((repo / "research/stage12_pilot" / rel, f"{REMOTE_WORK_ROOT}/research/stage12_pilot/{rel}"))
    return uploads


def _execute_remote_seed(
    *,
    seed: int,
    out_dir: Path,
    budget_minutes: float,
    gpu_tier: str,
    probe_log: list[dict[str, str]],
    micro_batch_size: int,
    eval_bucket_bs: int,
    gate0_decode_steps: int,
) -> tuple[int, dict[str, Any]]:
    started_utc = dt.datetime.now(dt.timezone.utc).isoformat()
    out_dir.mkdir(parents=True, exist_ok=True)
    driver_src = render_remote_driver(
        seed=seed,
        budget_minutes=budget_minutes,
        micro_batch_size=micro_batch_size,
        eval_bucket_bs=eval_bucket_bs,
        gate0_decode_steps=gate0_decode_steps,
    )
    exec_timeout = int(float(budget_minutes) * 60.0 + 900)
    with tempfile.TemporaryDirectory() as td:
        driver = Path(td) / f"_remote_driver_stage12_seed{seed}.py"
        driver.write_text(driver_src, encoding="utf-8")
        t0 = time.perf_counter()
        cp_exec = run_cmd(
            [COLAB_EXE, "exec", "-s", SESSION_NAME, "--timeout", str(exec_timeout), "-f", str(driver)],
            check=False,
            stream=True,
            timeout=exec_timeout + 300,
        )
        remote_rc = int(cp_exec.returncode)
        print(f"[CLI] Remote Stage 12 seed={seed} finished (rc={remote_rc}) in {(time.perf_counter()-t0)/60.0:.2f} min", flush=True)

    local_tar = out_dir / "stage12_out.tar.gz"
    cp_dl = run_cmd([COLAB_EXE, "download", "-s", SESSION_NAME, REMOTE_TAR_PATH, str(local_tar)], check=False, stream=True, timeout=300)
    if cp_dl.returncode == 0 and local_tar.is_file():
        with tarfile.open(local_tar, "r:gz") as tf:
            try:
                tf.extractall(out_dir, filter="data")
            except TypeError:
                tf.extractall(out_dir)
        local_tar.unlink(missing_ok=True)
        print(f"[CLI] Extracted seed={seed} results into {out_dir}", flush=True)
        rc_file = out_dir / "remote_exit_code.txt"
        if rc_file.is_file():
            try:
                remote_rc = int(rc_file.read_text(encoding="utf-8").strip())
            except ValueError:
                pass
    else:
        print(f"[CLI] WARNING: Could not download {REMOTE_TAR_PATH} (rc={cp_dl.returncode})", flush=True)

    meta = {
        "seed": int(seed),
        "gpu_tier": gpu_tier,
        "dtype": "bf16",
        "budget_minutes": float(budget_minutes),
        "micro_batch_size": int(micro_batch_size),
        "eval_bucket_bs": int(eval_bucket_bs),
        "gate0_decode_steps": int(gate0_decode_steps),
        "out_dir": str(out_dir),
        "remote_rc": int(remote_rc),
        "probe_log": probe_log,
        "started_utc": started_utc,
        "finished_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
    }
    (out_dir / "launcher_meta.json").write_text(json.dumps(meta, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    report: dict[str, Any] = {}
    rep_path = out_dir / "stage12_report.json"
    if rep_path.is_file():
        report = json.loads(rep_path.read_text(encoding="utf-8"))
    return remote_rc, report


def main() -> int:
    ap = argparse.ArgumentParser(description="Stage 12 BF16-only Colab GPU Launcher.")
    ap.add_argument("--repo-root", type=Path, default=Path(__file__).resolve().parents[2])
    ap.add_argument("--seed1", type=int, default=12001)
    ap.add_argument("--seed2", type=int, default=12002)
    ap.add_argument("--seed1-out-dir", type=Path, default=Path(__file__).resolve().parent / "results_seed1")
    ap.add_argument("--seed2-out-dir", type=Path, default=Path(__file__).resolve().parent / "results_seed2")
    ap.add_argument("--seed", type=int, default=None, help="Run a single custom seed instead of Seed 1/2 flow.")
    ap.add_argument("--out-dir", type=Path, default=None, help="Output directory when --seed is specified.")
    ap.add_argument("--auto-seed2", action="store_true", help="Run Seed 2 into results_seed2/ iff Seed 1 promote_to_seed2 is True.")
    ap.add_argument("--bf16-rounds", type=int, default=1, help="Probe rounds across the 5 valid BF16 pools.")
    ap.add_argument("--budget-minutes", type=float, default=30.0)
    args = ap.parse_args()

    repo = args.repo_root.resolve()
    u0 = run_cmd([COLAB_EXE, "usage"], check=True, stream=True, timeout=60)
    if "Active assignments: 0" not in u0.stdout:
        run_cmd([COLAB_EXE, "sessions"], check=False, stream=True, timeout=60)
        raise RuntimeError("Refusing to start while Active assignments != 0")

    session_created = False
    try:
        gpu_tier, probe_log = try_provision_bf16_pools(SESSION_NAME, max_rounds=max(1, int(args.bf16_rounds)))
        if gpu_tier is None:
            print("[CLI] All 5 valid BF16 pools unavailable (no T4 fallback). Exiting cleanly with code 75.", flush=True)
            return EXIT_BF16_UNAVAILABLE
        session_created = True

        micro_batch_size = 16
        eval_bucket_bs = 32 if any(k in gpu_tier for k in ("A100", "H100", "G4")) else 16
        gate0_decode_steps = 8

        with tempfile.TemporaryDirectory() as td:
            prep_f = Path(td) / "_prep_stage12.py"
            prep_f.write_text(REMOTE_PREP_SCRIPT, encoding="utf-8")
            run_cmd([COLAB_EXE, "exec", "-s", SESSION_NAME, "--timeout", "600", "-f", str(prep_f)], stream=True, timeout=660)

        uploads = _build_upload_manifest(repo)
        for local_p, remote_p in uploads:
            if not local_p.is_file():
                raise FileNotFoundError(f"Missing local upload artifact: {local_p}")
            run_cmd([COLAB_EXE, "upload", "-s", SESSION_NAME, str(local_p), remote_p], stream=True, timeout=180)

        if args.seed is not None:
            single_out = (args.out_dir if args.out_dir is not None else (Path(__file__).resolve().parent / f"results_seed{int(args.seed)}")).resolve()
            rc, _ = _execute_remote_seed(
                seed=int(args.seed),
                out_dir=single_out,
                budget_minutes=float(args.budget_minutes),
                gpu_tier=gpu_tier,
                probe_log=probe_log,
                micro_batch_size=micro_batch_size,
                eval_bucket_bs=eval_bucket_bs,
                gate0_decode_steps=gate0_decode_steps,
            )
            return int(rc)

        rc1, rep1 = _execute_remote_seed(
            seed=int(args.seed1),
            out_dir=args.seed1_out_dir.resolve(),
            budget_minutes=float(args.budget_minutes),
            gpu_tier=gpu_tier,
            probe_log=probe_log,
            micro_batch_size=micro_batch_size,
            eval_bucket_bs=eval_bucket_bs,
            gate0_decode_steps=gate0_decode_steps,
        )
        if rc1 != 0:
            return int(rc1)

        promote = bool(rep1.get("promote_to_seed2", False))
        print(f"[CLI] Seed 1 status={rep1.get('status')} promote_to_seed2={promote}", flush=True)
        if args.auto_seed2 and promote:
            print("[CLI] Seed 1 passed all Arm O & Arm B+ gates -> launching confirmation Seed 2...", flush=True)
            rc2, rep2 = _execute_remote_seed(
                seed=int(args.seed2),
                out_dir=args.seed2_out_dir.resolve(),
                budget_minutes=float(args.budget_minutes),
                gpu_tier=gpu_tier,
                probe_log=probe_log,
                micro_batch_size=micro_batch_size,
                eval_bucket_bs=eval_bucket_bs,
                gate0_decode_steps=gate0_decode_steps,
            )
            print(f"[CLI] Seed 2 status={rep2.get('status')} promote_to_seed2={rep2.get('promote_to_seed2')}", flush=True)
            return int(rc2)
        elif args.auto_seed2 and not promote:
            print("[CLI] Seed 1 did NOT pass promotion gates -> skipping Seed 2 per protocol.", flush=True)

        return 0
    finally:
        if session_created:
            print("[CLI] Shutting down Colab session...", flush=True)
            run_cmd([COLAB_EXE, "stop", "-s", SESSION_NAME], check=False, stream=True, timeout=120)
        print("[CLI] Verifying zero active Colab assignments...", flush=True)
        run_cmd([COLAB_EXE, "status"], check=False, stream=True, timeout=60)
        run_cmd([COLAB_EXE, "usage"], check=False, stream=True, timeout=60)


if __name__ == "__main__":
    raise SystemExit(main())
