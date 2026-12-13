"""Colab CLI Launcher for EM-FloatFormer Stage 11 Pilot.

Modes:
  - Default / `--bf16-only`:
      Probes ONLY the 5 valid qualifying BF16 GPU pools (`A100`, `A100 --high-mem`,
      `H100`, `G4`, `L4`). If acquired, runs official BF16 Stage 11 pilot into
      `research/stage11_pilot/results_run1/`. If `--bf16-only` and all 5 pools are
      temporarily unavailable (503), exits cleanly with code 75 (EX_TEMPFAIL).
  - `--fallback-t4`:
      First probes all 5 valid BF16 pools once.
      * If any BF16 pool is available -> runs OFFICIAL_BF16 into `results_run1/`.
      * If all 5 BF16 pools fail -> provisions `T4 --high-mem` (fallback `T4`) and
        runs explicitly tagged `T4_FP16_EXPLORATORY` into isolated directory
        `research/stage11_pilot/results_t4_fp16_exploratory/`.

Guarantees:
  - Refuses to start if `Active assignments != 0`
  - Uploads ONLY Stage 11 pilot modules and the 3 allowlisted data files
    (`train_atomic.jsonl`, `dev_atomic.jsonl`, `gate0_pure_text_128.jsonl`)
  - Guaranteed `finally` cleanup (`colab stop` + `colab status` + `colab usage` -> 0 active)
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

COLAB_EXE = shutil.which("colab") or r"C:\qazwsx\Scripts\colab.exe"
SESSION_NAME = "stage11_pilot"
EXIT_BF16_UNAVAILABLE = 75

BF16_POOLS: tuple[tuple[str, tuple[str, ...], int], ...] = (
    ("A100", ("--gpu", "A100"), 65),
    ("A100-HM", ("--gpu", "A100", "--high-mem"), 65),
    ("H100", ("--gpu", "H100"), 65),
    ("G4", ("--gpu", "G4"), 65),
    ("L4", ("--gpu", "L4"), 65),
)

T4_POOLS: tuple[tuple[str, tuple[str, ...], int], ...] = (
    ("T4-HM", ("--gpu", "T4", "--high-mem"), 65),
    ("T4", ("--gpu", "T4"), 65),
)

REMOTE_PREP_SCRIPT = r'''
import pathlib, subprocess, sys
for d in [
    "/content/stage11_work/stage10/common",
    "/content/stage11_work/stage10/qwen",
    "/content/stage11_work/stage11_pilot",
    "/content/stage11_work/data",
    "/content/stage11_out",
    "/content/hf_cache",
]:
    pathlib.Path(d).mkdir(parents=True, exist_ok=True)
import torch
print("GPU:", torch.cuda.get_device_name(0) if torch.cuda.is_available() else "NONE",
      "vram_gb:", round(torch.cuda.get_device_properties(0).total_memory / (1024**3), 2) if torch.cuda.is_available() else 0.0,
      "bf16_native:", bool(torch.cuda.is_bf16_supported()) if torch.cuda.is_available() else False,
      "torch:", torch.__version__, "cuda:", torch.version.cuda, flush=True)
try:
    import transformers
    from transformers import Qwen3_5ForConditionalGeneration
    print("transformers OK:", transformers.__version__, flush=True)
except Exception as e:
    print("Upgrading transformers for Qwen3.5:", repr(e), flush=True)
    subprocess.check_call([sys.executable, "-m", "pip", "install", "-q", "--upgrade", "transformers", "accelerate"])
    ver = subprocess.check_output(
        [sys.executable, "-c", "import transformers; from transformers import Qwen3_5ForConditionalGeneration; print(transformers.__version__)"],
        text=True,
    ).strip()
    print("Upgraded transformers OK:", ver, flush=True)
'''

REMOTE_EXEC_TEMPLATE = r'''
import os, subprocess, sys, tarfile
from pathlib import Path

os.environ["HF_HOME"] = "/content/hf_cache"
os.environ["TOKENIZERS_PARALLELISM"] = "false"
os.environ["PYTORCH_CUDA_ALLOC_CONF"] = "expandable_segments:True"

out_dir = Path("/content/stage11_out")
out_dir.mkdir(parents=True, exist_ok=True)
log_path = out_dir / "run.log"
cmd = [
    sys.executable, "-u",
    "/content/stage11_work/stage11_pilot/run_stage11_pilot.py",
    "--data-dir", "/content/stage11_work/data",
    "--out-dir", str(out_dir),
    "--dtype", "__DTYPE__",
    "--run-tag", "__RUN_TAG__",
    "--micro-batch-size", "__MICRO_BATCH_SIZE__",
    "--eval-bucket-bs", "__EVAL_BUCKET_BS__",
    "--gate0-decode-steps", "__GATE0_DECODE_STEPS__",
    "--max-wall-min", "__MAX_WALL_MIN__",
]
print("[REMOTE] Running:", " ".join(cmd), flush=True)
with log_path.open("w", encoding="utf-8") as lf:
    proc = subprocess.Popen(
        cmd,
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
print(f"[REMOTE] run_stage11_pilot.py exited with rc={rc}", flush=True)
(out_dir / "remote_exit_code.txt").write_text(str(rc) + "\n", encoding="utf-8")

tar_path = Path("/content/stage11_out.tar.gz")
with tarfile.open(tar_path, "w:gz") as tf:
    for p in sorted(out_dir.rglob("*")):
        if p.is_file():
            tf.add(p, arcname=p.relative_to(out_dir).as_posix())
print(f"[REMOTE] Packaged {tar_path} ({tar_path.stat().st_size} bytes)", flush=True)
if rc != 0:
    raise RuntimeError(f"run_stage11_pilot.py failed with rc={rc}")
'''


def render_remote_driver(
    *,
    dtype_str: str,
    run_tag: str,
    micro_batch_size: int,
    eval_bucket_bs: int,
    gate0_decode_steps: int,
    max_wall_min: float,
) -> str:
    rendered = (
        REMOTE_EXEC_TEMPLATE.replace("__DTYPE__", str(dtype_str))
        .replace("__RUN_TAG__", str(run_tag))
        .replace("__MICRO_BATCH_SIZE__", str(int(micro_batch_size)))
        .replace("__EVAL_BUCKET_BS__", str(int(eval_bucket_bs)))
        .replace("__GATE0_DECODE_STEPS__", str(int(gate0_decode_steps)))
        .replace("__MAX_WALL_MIN__", str(float(max_wall_min)))
    )
    compile(rendered, "<remote_driver_stage11>", "exec")
    return rendered


def _colab_env() -> dict[str, str]:
    env = dict(os.environ)
    env["COLAB_CLI_RETRIES"] = "0"
    env["COLAB_CLI_RETRY_BACKOFF"] = "0"
    return env


def run_cmd(cmd: list[str], *, check: bool = True, stream: bool = False, timeout: int | None = None) -> subprocess.CompletedProcess:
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


def try_provision_pools(
    session: str,
    pools: tuple[tuple[str, tuple[str, ...], int], ...],
    *,
    max_rounds: int = 1,
    sleep_between_rounds_s: float = 45.0,
) -> tuple[str | None, list[dict[str, str]]]:
    probe_log: list[dict[str, str]] = []
    for rnd in range(1, max_rounds + 1):
        for label, extra_flags, wait_s in pools:
            print(f"[CLI] [Round {rnd}/{max_rounds}] Probing Colab GPU pool: {label} (timeout={wait_s}s)...", flush=True)
            t0 = time.perf_counter()
            status = "failed"
            note = ""
            try:
                cp = run_cmd([COLAB_EXE, "new", "-s", session, *extra_flags], check=False, stream=True, timeout=wait_s)
                if cp.returncode == 0:
                    print(f"[CLI] Provisioned GPU pool: {label} (round {rnd}, {time.perf_counter()-t0:.1f}s)", flush=True)
                    probe_log.append({"round": str(rnd), "pool": label, "status": "PROVISIONED", "elapsed_s": f"{time.perf_counter()-t0:.1f}"})
                    return label, probe_log
                note = (cp.stdout or "").strip().splitlines()[-1] if (cp.stdout or "").strip() else f"rc={cp.returncode}"
            except subprocess.TimeoutExpired as exc:
                status = "timeout"
                note = f"timeout after {wait_s}s"
                print(f"[CLI] Timed out after {wait_s}s waiting for {label}; checking usage before cycling...", flush=True)
            # Check if assignment actually went live right around timeout/error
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
            print(f"[CLI] Round {rnd} unavailable across pools; sleeping {sleep_between_rounds_s:.0f}s before round {rnd+1}...", flush=True)
            time.sleep(sleep_between_rounds_s)
    return None, probe_log


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo-root", type=Path, default=Path(__file__).resolve().parents[2])
    ap.add_argument("--bf16-out-dir", type=Path, default=Path(__file__).resolve().parent / "results_run1")
    ap.add_argument("--t4-out-dir", type=Path, default=Path(__file__).resolve().parent / "results_t4_fp16_exploratory")
    ap.add_argument("--bf16-only", action="store_true", help="Probe only the 5 valid BF16 pools; exit 75 if all unavailable.")
    ap.add_argument("--fallback-t4", action="store_true", help="If all 5 valid BF16 pools fail, run T4_FP16_EXPLORATORY into isolated t4-out-dir.")
    ap.add_argument("--bf16-rounds", type=int, default=1, help="Number of rounds across the 5 valid BF16 pools before stopping or falling back.")
    ap.add_argument("--max-wall-min-bf16", type=float, default=75.0)
    ap.add_argument("--max-wall-min-t4", type=float, default=90.0)
    args = ap.parse_args()

    if args.bf16_only and args.fallback_t4:
        raise ValueError("Cannot pass both --bf16-only and --fallback-t4")

    repo = args.repo_root.resolve()
    started_utc = dt.datetime.now(dt.timezone.utc).isoformat()

    u0 = run_cmd([COLAB_EXE, "usage"], check=True, stream=True, timeout=60)
    if "Active assignments: 0" not in u0.stdout:
        run_cmd([COLAB_EXE, "sessions"], check=False, stream=True, timeout=60)
        raise RuntimeError("Refusing to start while Active assignments != 0")

    session_created = False
    is_t4_fallback = False
    gpu_tier: str | None = None
    probe_log: list[dict[str, str]] = []
    out_dir: Path | None = None
    remote_rc = -1

    try:
        # Phase 1: Always probe the 5 valid BF16 pools first
        gpu_tier, bf16_log = try_provision_pools(SESSION_NAME, BF16_POOLS, max_rounds=max(1, int(args.bf16_rounds)))
        probe_log.extend(bf16_log)

        if gpu_tier is None:
            if args.fallback_t4:
                print("[CLI] All 5 valid BF16 pools unavailable right now -> falling back to T4 exploratory pool...", flush=True)
                gpu_tier, t4_log = try_provision_pools(SESSION_NAME, T4_POOLS, max_rounds=2, sleep_between_rounds_s=30.0)
                probe_log.extend(t4_log)
                if gpu_tier is None:
                    raise RuntimeError(f"Both BF16 pools and T4 fallback pools failed: {probe_log}")
                is_t4_fallback = True
            else:
                print("[CLI] All 5 valid BF16 pools unavailable (503/busy). Exiting cleanly with code 75 (EX_TEMPFAIL).", flush=True)
                raise SystemExit(EXIT_BF16_UNAVAILABLE)

        session_created = True

        # Select strictly isolated output directory & runtime profile based on GPU class
        if is_t4_fallback:
            out_dir = args.t4_out_dir.resolve()
            dtype_str = "fp16"
            run_tag = "T4_FP16_EXPLORATORY"
            micro_batch_size = 4
            eval_bucket_bs = 8
            gate0_decode_steps = 4
            max_wall_min = float(args.max_wall_min_t4)
        else:
            out_dir = args.bf16_out_dir.resolve()
            dtype_str = "bf16"
            run_tag = "OFFICIAL_BF16"
            micro_batch_size = 16
            eval_bucket_bs = 32 if any(k in gpu_tier for k in ("A100", "H100", "G4")) else 16
            gate0_decode_steps = 8
            max_wall_min = float(args.max_wall_min_bf16)

        out_dir.mkdir(parents=True, exist_ok=True)
        print(
            f"[CLI] Selected profile: gpu={gpu_tier} run_tag={run_tag} dtype={dtype_str} "
            f"micro_bs={micro_batch_size} eval_bs={eval_bucket_bs} g0_steps={gate0_decode_steps} "
            f"max_wall_min={max_wall_min} out_dir={out_dir}",
            flush=True,
        )

        # Compile-check remote driver BEFORE spending Colab exec time
        driver_src = render_remote_driver(
            dtype_str=dtype_str,
            run_tag=run_tag,
            micro_batch_size=micro_batch_size,
            eval_bucket_bs=eval_bucket_bs,
            gate0_decode_steps=gate0_decode_steps,
            max_wall_min=max_wall_min,
        )

        with tempfile.TemporaryDirectory() as td:
            prep_f = Path(td) / "_prep_stage11.py"
            prep_f.write_text(REMOTE_PREP_SCRIPT, encoding="utf-8")
            run_cmd([COLAB_EXE, "exec", "-s", SESSION_NAME, "--timeout", "600", "-f", str(prep_f)], stream=True, timeout=660)

            uploads = [
                (repo / "research/stage10/common/contracts.py", "/content/stage11_work/stage10/common/contracts.py"),
                (repo / "research/stage10/qwen/baselines.py", "/content/stage11_work/stage10/qwen/baselines.py"),
                (repo / "research/stage11_pilot/bridge_v11.py", "/content/stage11_work/stage11_pilot/bridge_v11.py"),
                (repo / "research/stage11_pilot/run_stage11_pilot.py", "/content/stage11_work/stage11_pilot/run_stage11_pilot.py"),
                (repo / "research/stage10/qwen/blind_inputs/train_atomic.jsonl", "/content/stage11_work/data/train_atomic.jsonl"),
                (repo / "research/stage10/qwen/blind_inputs/dev_atomic.jsonl", "/content/stage11_work/data/dev_atomic.jsonl"),
                (repo / "research/stage10/qwen/blind_inputs/gate0_pure_text_128.jsonl", "/content/stage11_work/data/gate0_pure_text_128.jsonl"),
            ]
            for local_p, remote_p in uploads:
                assert local_p.is_file(), f"Missing local file: {local_p}"
                run_cmd([COLAB_EXE, "upload", "-s", SESSION_NAME, str(local_p), remote_p], stream=True, timeout=180)

            driver = Path(td) / "_remote_driver_stage11.py"
            driver.write_text(driver_src, encoding="utf-8")
            exec_timeout = int(max_wall_min * 60 + 900)
            t0 = time.perf_counter()
            cp_exec = run_cmd(
                [COLAB_EXE, "exec", "-s", SESSION_NAME, "--timeout", str(exec_timeout), "-f", str(driver)],
                check=False,
                stream=True,
                timeout=exec_timeout + 300,
            )
            remote_rc = int(cp_exec.returncode)
            print(f"[CLI] Remote Stage 11 run finished (rc={remote_rc}) in {(time.perf_counter()-t0)/60.0:.2f} min", flush=True)

        local_tar = out_dir / "stage11_out.tar.gz"
        cp_dl = run_cmd([COLAB_EXE, "download", "-s", SESSION_NAME, "/content/stage11_out.tar.gz", str(local_tar)], check=False, stream=True, timeout=300)
        if cp_dl.returncode == 0 and local_tar.is_file():
            with tarfile.open(local_tar, "r:gz") as tf:
                try:
                    tf.extractall(out_dir, filter="data")
                except TypeError:
                    tf.extractall(out_dir)
            local_tar.unlink(missing_ok=True)
            print(f"[CLI] Extracted results into {out_dir}", flush=True)
            rc_file = out_dir / "remote_exit_code.txt"
            if rc_file.is_file():
                try:
                    remote_rc = int(rc_file.read_text(encoding="utf-8").strip())
                except ValueError:
                    pass
        else:
            print(f"[CLI] WARNING: Could not download /content/stage11_out.tar.gz (rc={cp_dl.returncode})", flush=True)

        meta = {
            "gpu_tier": gpu_tier,
            "is_t4_fallback": is_t4_fallback,
            "run_tag": run_tag,
            "dtype": dtype_str,
            "micro_batch_size": micro_batch_size,
            "eval_bucket_bs": eval_bucket_bs,
            "gate0_decode_steps": gate0_decode_steps,
            "max_wall_min": max_wall_min,
            "out_dir": str(out_dir),
            "remote_rc": remote_rc,
            "probe_log": probe_log,
            "started_utc": started_utc,
            "finished_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        }
        (out_dir / "launcher_meta.json").write_text(json.dumps(meta, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        if remote_rc != 0:
            raise SystemExit(remote_rc)
    finally:
        if session_created:
            print("[CLI] Shutting down Colab session...", flush=True)
            run_cmd([COLAB_EXE, "stop", "-s", SESSION_NAME], check=False, stream=True, timeout=120)
        print("[CLI] Verifying zero active Colab assignments...", flush=True)
        run_cmd([COLAB_EXE, "status"], check=False, stream=True, timeout=60)
        run_cmd([COLAB_EXE, "usage"], check=False, stream=True, timeout=60)


if __name__ == "__main__":
    main()
