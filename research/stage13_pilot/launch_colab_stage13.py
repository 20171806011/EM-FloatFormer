"""Zero-Leak Colab BF16 GPU CLI Launcher for EM-FloatFormer Stage 13 Pilot.

Policy & Guarantees:
  - Zero Windows drive-path literals anywhere in source; dynamically resolves ``colab``.
  - Refuses to start unless ``colab usage`` reports ``Active assignments: 0``.
  - Probes ONLY the 5 qualifying BF16 GPU pools (A100, A100-HM, H100, G4, L4).
    NEVER falls back to T4 FP16 (exits cleanly with code 75).
  - Supports ``--phase {1,2,3}``, uploads allowlisted Stage 10 inputs, Stage 12
    read-only ``locked_challenge_set/``, and ``research/stage13_pilot/`` modules.
  - Writes repo-relative POSIX paths in ``launcher_meta.json`` (HYGIENE_HITS == 0).
  - Guaranteed ``colab stop`` + ``colab usage`` check asserting ``Active assignments: 0``
    and ``0.00/hr`` in ``finally:``.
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

SESSION_NAME = "stage13_pilot"
EXIT_BF16_UNAVAILABLE = 75

BF16_POOLS: tuple[tuple[str, tuple[str, ...], int], ...] = (
    ("A100", ("--gpu", "A100"), 65),
    ("A100-HM", ("--gpu", "A100", "--high-mem"), 65),
    ("H100", ("--gpu", "H100"), 65),
    ("G4", ("--gpu", "G4"), 65),
    ("L4", ("--gpu", "L4"), 65),
)

REMOTE_WORK_ROOT = "/content/stage13_work"
REMOTE_OUT_DIR = "/content/stage13_out"
REMOTE_TAR_PATH = "/content/stage13_out.tar.gz"

_DRIVE_OR_PRIV_RE = re.compile(
    r"(?i)(?:[A-Z]:[/\\]|/(?:users|home|private/var|mnt/data|windows/temp)/)[^\s\"']*"
)

REMOTE_PREP_SCRIPT = r'''
import pathlib, subprocess, sys
for d in [
    "/content/stage13_work/research/stage10/common",
    "/content/stage13_work/research/stage10/qwen/blind_inputs",
    "/content/stage13_work/research/stage12_pilot/locked_challenge_set",
    "/content/stage13_work/research/stage13_pilot",
    "/content/stage13_out",
    "/content/hf_cache",
]:
    pathlib.Path(d).mkdir(parents=True, exist_ok=True)
import torch
print("GPU:", torch.cuda.get_device_name(0) if torch.cuda.is_available() else "NONE",
      "vram_gb:", round(torch.cuda.get_device_properties(0).total_memory / (1024**3), 2) if torch.cuda.is_available() else 0.0,
      "bf16_native:", bool(torch.cuda.is_bf16_supported()) if torch.cuda.is_available() else False,
      "torch:", torch.__version__, "cuda:", torch.version.cuda, flush=True)
if not torch.cuda.is_available() or not torch.cuda.is_bf16_supported():
    raise RuntimeError("Qualifying CUDA BF16 GPU is required for official Stage 13 execution")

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
import json, os, shutil, subprocess, sys, tarfile
from pathlib import Path

os.environ["HF_HOME"] = "/content/hf_cache"
os.environ["TOKENIZERS_PARALLELISM"] = "false"
os.environ["PYTORCH_CUDA_ALLOC_CONF"] = "expandable_segments:True"
os.environ["PYTHONPATH"] = "/content/stage13_work"

out_dir = Path("/content/stage13_out")
if out_dir.exists():
    shutil.rmtree(out_dir)
out_dir.mkdir(parents=True, exist_ok=True)
log_path = out_dir / "run.log"
extra_args = json.loads(__EXTRA_ARGS_JSON__)
cmd = [
    sys.executable, "-u",
    "/content/stage13_work/research/stage13_pilot/run_stage13_pilot.py",
    "--repo-root", "/content/stage13_work",
    "--output-dir", str(out_dir),
    "--phase", "__PHASE__",
    "--seed", "__SEED__",
    "--budget-minutes", "__BUDGET_MINUTES__",
    "--dtype", "bf16",
    "--micro-batch-size", "__MICRO_BATCH_SIZE__",
    "--eval-bucket-bs", "__EVAL_BUCKET_BS__",
    "--gate0-decode-steps", "__GATE0_DECODE_STEPS__",
] + extra_args
print("[REMOTE] Running:", " ".join(cmd), flush=True)
with log_path.open("w", encoding="utf-8") as lf:
    proc = subprocess.Popen(
        cmd,
        cwd="/content/stage13_work",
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
print(f"[REMOTE] run_stage13_pilot.py exited with rc={rc}", flush=True)
(out_dir / "remote_exit_code.txt").write_text(str(rc) + "\n", encoding="utf-8")

tar_path = Path("/content/stage13_out.tar.gz")
if tar_path.exists():
    tar_path.unlink()
with tarfile.open(tar_path, "w:gz") as tf:
    for p in sorted(out_dir.rglob("*")):
        if p.is_file():
            tf.add(p, arcname=p.relative_to(out_dir).as_posix())
print(f"[REMOTE] Packaged {tar_path} ({tar_path.stat().st_size} bytes)", flush=True)
if rc != 0:
    raise RuntimeError(f"run_stage13_pilot.py failed with rc={rc}")
'''


def resolve_colab_exe() -> str:
    """Resolve ``colab`` CLI dynamically without hardcoded drive paths."""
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


def _repo_rel_posix(path: Path, repo_root: Path) -> str:
    p = path.resolve()
    r = repo_root.resolve()
    try:
        return p.relative_to(r).as_posix()
    except ValueError:
        return _sanitize_text_for_hygiene(f"<EXTERNAL_OUT_DIR>/{p.name}")


def _sanitize_text_for_hygiene(text: str) -> str:
    cleaned = _DRIVE_OR_PRIV_RE.sub("<LOCAL_PATH>", str(text))
    for env_key in ("USERNAME", "USER"):
        u = os.environ.get(env_key, "").strip()
        if u and (len(u) >= 4 or not u.isascii()):
            cleaned = cleaned.replace(u, "<LOCAL_USER>")
    return cleaned


def _sanitize_probe_log(probe_log: Sequence[dict[str, str]]) -> list[dict[str, str]]:
    return [{k: _sanitize_text_for_hygiene(v) for k, v in row.items()} for row in probe_log]


def render_remote_driver(
    *,
    phase: int,
    seed: int,
    budget_minutes: float,
    micro_batch_size: int,
    eval_bucket_bs: int,
    gate0_decode_steps: int,
    extra_args: Sequence[str] = (),
) -> str:
    rendered = (
        REMOTE_EXEC_TEMPLATE.replace("__PHASE__", str(int(phase)))
        .replace("__SEED__", str(int(seed)))
        .replace("__BUDGET_MINUTES__", str(float(budget_minutes)))
        .replace("__MICRO_BATCH_SIZE__", str(int(micro_batch_size)))
        .replace("__EVAL_BUCKET_BS__", str(int(eval_bucket_bs)))
        .replace("__GATE0_DECODE_STEPS__", str(int(gate0_decode_steps)))
        .replace("__EXTRA_ARGS_JSON__", json.dumps(json.dumps(list(extra_args))))
    )
    compile(rendered, "<remote_driver_stage13>", "exec")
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
    colab_exe: str,
    session: str,
    *,
    max_rounds: int = 1,
    sleep_between_rounds_s: float = 45.0,
) -> tuple[str | None, list[dict[str, str]]]:
    probe_log: list[dict[str, str]] = []
    for rnd in range(1, max_rounds + 1):
        for label, extra_flags, wait_s in BF16_POOLS:
            print(
                f"[CLI] [Round {rnd}/{max_rounds}] Probing BF16 Colab GPU pool: {label} (timeout={wait_s}s)...",
                flush=True,
            )
            t0 = time.perf_counter()
            status = "failed"
            note = ""
            try:
                cp = run_cmd([colab_exe, "new", "-s", session, *extra_flags], check=False, stream=True, timeout=wait_s)
                if cp.returncode == 0:
                    print(
                        f"[CLI] Provisioned BF16 GPU pool: {label} (round {rnd}, {time.perf_counter()-t0:.1f}s)",
                        flush=True,
                    )
                    probe_log.append(
                        {"round": str(rnd), "pool": label, "status": "PROVISIONED", "elapsed_s": f"{time.perf_counter()-t0:.1f}"}
                    )
                    return label, probe_log
                note = (cp.stdout or "").strip().splitlines()[-1] if (cp.stdout or "").strip() else f"rc={cp.returncode}"
            except subprocess.TimeoutExpired:
                status = "timeout"
                note = f"timeout after {wait_s}s"
                print(f"[CLI] Timed out after {wait_s}s waiting for {label}; checking usage...", flush=True)

            u = run_cmd([colab_exe, "usage"], check=False, timeout=45)
            if "Active assignments: 0" not in (u.stdout or ""):
                sess = run_cmd([colab_exe, "sessions"], check=False, timeout=45)
                if session in (sess.stdout or ""):
                    print(f"[CLI] Reusing newly active session '{session}' ({label})!", flush=True)
                    probe_log.append(
                        {
                            "round": str(rnd),
                            "pool": label,
                            "status": "PROVISIONED_ON_RECHECK",
                            "elapsed_s": f"{time.perf_counter()-t0:.1f}",
                        }
                    )
                    return label, probe_log

            run_cmd([colab_exe, "stop", "-s", session], check=False, timeout=45)
            probe_log.append(
                {
                    "round": str(rnd),
                    "pool": label,
                    "status": status,
                    "elapsed_s": f"{time.perf_counter()-t0:.1f}",
                    "note": note[:200],
                }
            )
            time.sleep(5.0)
        if rnd < max_rounds:
            print(f"[CLI] Round {rnd} unavailable across BF16 pools; sleeping {sleep_between_rounds_s:.0f}s...", flush=True)
            time.sleep(sleep_between_rounds_s)
    return None, probe_log


def _build_upload_manifest(repo: Path, phase: int = 1) -> list[tuple[Path, str]]:
    uploads: list[tuple[Path, str]] = [
        (repo / "research/stage10/common/__init__.py", f"{REMOTE_WORK_ROOT}/research/stage10/common/__init__.py"),
        (repo / "research/stage10/common/contracts.py", f"{REMOTE_WORK_ROOT}/research/stage10/common/contracts.py"),
        (repo / "research/stage10/qwen/baselines.py", f"{REMOTE_WORK_ROOT}/research/stage10/qwen/baselines.py"),
        (
            repo / "research/stage10/qwen/blind_inputs/train_atomic.jsonl",
            f"{REMOTE_WORK_ROOT}/research/stage10/qwen/blind_inputs/train_atomic.jsonl",
        ),
        (
            repo / "research/stage10/qwen/blind_inputs/dev_atomic.jsonl",
            f"{REMOTE_WORK_ROOT}/research/stage10/qwen/blind_inputs/dev_atomic.jsonl",
        ),
        (
            repo / "research/stage10/qwen/blind_inputs/gate0_pure_text_128.jsonl",
            f"{REMOTE_WORK_ROOT}/research/stage10/qwen/blind_inputs/gate0_pure_text_128.jsonl",
        ),
        (
            repo / "research/stage12_pilot/locked_challenge_set/challenge_set.jsonl",
            f"{REMOTE_WORK_ROOT}/research/stage12_pilot/locked_challenge_set/challenge_set.jsonl",
        ),
        (
            repo / "research/stage12_pilot/locked_challenge_set/manifest.json",
            f"{REMOTE_WORK_ROOT}/research/stage12_pilot/locked_challenge_set/manifest.json",
        ),
        (
            repo / "research/stage12_pilot/locked_challenge_set/shortcut_precheck_report.json",
            f"{REMOTE_WORK_ROOT}/research/stage12_pilot/locked_challenge_set/shortcut_precheck_report.json",
        ),
    ]
    s13_files = [
        "__init__.py",
        "mock_backbone.py",
        "data_loader_v13.py",
        "packet_codec.py",
        "bridge_v13.py",
        "train_v13.py",
        "eval_v13.py",
        "challenge_set_v13.py",
        "run_stage13_pilot.py",
    ]
    if int(phase) >= 2:
        s13_files.extend(["query_heads.py", "neural_worker_v13.py", "attribution_v13.py"])
    if int(phase) >= 3:
        s13_files.append("c5_channel_experiment.py")
    for rel in s13_files:
        uploads.append((repo / "research/stage13_pilot" / rel, f"{REMOTE_WORK_ROOT}/research/stage13_pilot/{rel}"))
    return uploads


def _execute_remote_phase(
    *,
    colab_exe: str,
    repo: Path,
    phase: int,
    seed: int,
    out_dir: Path,
    budget_minutes: float,
    gpu_tier: str,
    probe_log: list[dict[str, str]],
    micro_batch_size: int,
    eval_bucket_bs: int,
    gate0_decode_steps: int,
    extra_args: Sequence[str] = (),
) -> tuple[int, dict[str, Any]]:
    started_utc = dt.datetime.now(dt.timezone.utc).isoformat()
    out_dir.mkdir(parents=True, exist_ok=True)
    driver_src = render_remote_driver(
        phase=phase,
        seed=seed,
        budget_minutes=budget_minutes,
        micro_batch_size=micro_batch_size,
        eval_bucket_bs=eval_bucket_bs,
        gate0_decode_steps=gate0_decode_steps,
        extra_args=extra_args,
    )
    exec_timeout = int(float(budget_minutes) * 60.0 + 900)
    with tempfile.TemporaryDirectory() as td:
        driver = Path(td) / f"_remote_driver_stage13_p{phase}_seed{seed}.py"
        driver.write_text(driver_src, encoding="utf-8")
        t0 = time.perf_counter()
        cp_exec = run_cmd(
            [colab_exe, "exec", "-s", SESSION_NAME, "--timeout", str(exec_timeout), "-f", str(driver)],
            check=False,
            stream=True,
            timeout=exec_timeout + 300,
        )
        remote_rc = int(cp_exec.returncode)
        print(
            f"[CLI] Remote Stage 13 phase={phase} seed={seed} finished (rc={remote_rc}) "
            f"in {(time.perf_counter()-t0)/60.0:.2f} min",
            flush=True,
        )

    out_dir.mkdir(parents=True, exist_ok=True)
    local_tar = out_dir / "stage13_out.tar.gz"
    cp_dl = run_cmd(
        [colab_exe, "download", "-s", SESSION_NAME, REMOTE_TAR_PATH, str(local_tar)],
        check=False,
        stream=True,
        timeout=300,
    )
    if cp_dl.returncode == 0 and local_tar.is_file():
        out_dir.mkdir(parents=True, exist_ok=True)
        with tarfile.open(local_tar, "r:gz") as tf:
            try:
                tf.extractall(out_dir, filter="data")
            except TypeError:
                tf.extractall(out_dir)
        local_tar.unlink(missing_ok=True)
        print(f"[CLI] Extracted phase={phase} seed={seed} results into {out_dir}", flush=True)
        rc_file = out_dir / "remote_exit_code.txt"
        if rc_file.is_file():
            try:
                remote_rc = int(rc_file.read_text(encoding="utf-8").strip())
            except ValueError:
                pass
    else:
        print(f"[CLI] WARNING: Could not download {REMOTE_TAR_PATH} (rc={cp_dl.returncode})", flush=True)

    out_dir.mkdir(parents=True, exist_ok=True)
    meta = {
        "phase": int(phase),
        "seed": int(seed),
        "gpu_tier": gpu_tier,
        "dtype": "bf16",
        "budget_minutes": float(budget_minutes),
        "micro_batch_size": int(micro_batch_size),
        "eval_bucket_bs": int(eval_bucket_bs),
        "gate0_decode_steps": int(gate0_decode_steps),
        "out_dir": _sanitize_text_for_hygiene(_repo_rel_posix(out_dir, repo)),
        "remote_rc": int(remote_rc),
        "probe_log": _sanitize_probe_log(probe_log),
        "started_utc": started_utc,
        "finished_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
    }
    (out_dir / "launcher_meta.json").write_text(
        json.dumps(meta, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
    )

    report: dict[str, Any] = {}
    rep_path = out_dir / "stage13_report.json"
    if rep_path.is_file():
        report = json.loads(rep_path.read_text(encoding="utf-8"))
    return remote_rc, report


def _ensure_zero_active_assignments(colab_exe: str, session: str) -> None:
    u_fin = run_cmd([colab_exe, "usage"], check=False, stream=True, timeout=60)
    out_txt = u_fin.stdout or ""
    if ("Active assignments: 0" in out_txt) and ("0.00/hr" in out_txt):
        return
    print("[CLI] Emergency stop: Colab usage did not report zero active assignments!", flush=True)
    run_cmd([colab_exe, "stop", "-s", session], check=False, stream=True, timeout=120)
    u_re = run_cmd([colab_exe, "usage"], check=False, stream=True, timeout=60)
    re_txt = u_re.stdout or ""
    if ("Active assignments: 0" not in re_txt) or ("0.00/hr" not in re_txt):
        raise RuntimeError(f"Colab cleanup failed: Active assignments != 0 ({re_txt.strip()})")


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Stage 13 BF16-only Colab GPU Launcher.")
    ap.add_argument("--repo-root", type=Path, default=Path(__file__).resolve().parents[2])
    ap.add_argument("--phase", type=int, choices=(1, 2, 3), default=1)
    ap.add_argument("--seed", type=int, default=12001)
    ap.add_argument("--out-dir", type=Path, default=None)
    ap.add_argument("--bf16-rounds", type=int, default=1)
    ap.add_argument("--budget-minutes", type=float, default=45.0)
    ap.add_argument("--joint-steps", type=int, default=None)
    ap.add_argument("--intervention-frac", type=float, default=None)
    ap.add_argument("--ce-lambda", type=float, default=None)
    ap.add_argument("--margin-lambda", type=float, default=None)
    ap.add_argument("--lr-we", type=float, default=None)
    ap.add_argument("--lr-adapter", type=float, default=None)
    ap.add_argument("--lr-beta", type=float, default=None)
    ap.add_argument("--learn-beta", action="store_true")
    ap.add_argument("--format-steps", type=int, default=None)
    ap.add_argument("--adapter-steps", type=int, default=None)
    ap.add_argument("--calib-steps", type=int, default=None)
    ap.add_argument("--no-alternating", action="store_true")
    ap.add_argument("--active-layers", type=str, default=None)
    ap.add_argument("--rf-layers", type=str, default=None)
    ap.add_argument("--format-layers", type=str, default=None)
    ap.add_argument("--format-rank", type=str, default=None)
    ap.add_argument("--reader-layer", type=str, default=None)
    ap.add_argument("--reader-rank", type=int, default=None)
    ap.add_argument("--lr-reader", type=float, default=None)
    ap.add_argument("--beta-init", type=float, default=None)
    ap.add_argument("--num-knots", type=int, default=None)
    ap.add_argument("--micro-batch-size", type=int, default=None)
    ap.add_argument("--unit-mode", type=str, default=None)
    ap.add_argument("--encoding-mode", type=str, default=None)
    ap.add_argument("--no-run-ablations", action="store_true")
    ap.add_argument("--variants", type=str, default=None)
    args = ap.parse_args(argv)

    repo = args.repo_root.resolve()
    seed_tag = 1 if int(args.seed) == 12001 else int(args.seed)
    out_dir = (
        args.out_dir
        if args.out_dir is not None
        else (Path(__file__).resolve().parent / f"results_phase{int(args.phase)}_seed{seed_tag}")
    ).resolve()

    extra_args: list[str] = []
    if args.joint_steps is not None:
        extra_args.extend(["--joint-steps", str(int(args.joint_steps))])
    if args.adapter_steps is not None:
        extra_args.extend(["--adapter-steps", str(int(args.adapter_steps))])
    if args.intervention_frac is not None:
        extra_args.extend(["--intervention-frac", str(float(args.intervention_frac))])
    if args.ce_lambda is not None:
        extra_args.extend(["--ce-lambda", str(float(args.ce_lambda))])
    if args.margin_lambda is not None:
        extra_args.extend(["--margin-lambda", str(float(args.margin_lambda))])
    if args.lr_we is not None:
        extra_args.extend(["--lr-we", str(float(args.lr_we))])
    if args.lr_adapter is not None:
        extra_args.extend(["--lr-adapter", str(float(args.lr_adapter))])
    if args.lr_beta is not None:
        extra_args.extend(["--lr-beta", str(float(args.lr_beta))])
    if args.learn_beta:
        extra_args.append("--learn-beta")
    if args.format_steps is not None:
        extra_args.extend(["--format-steps", str(int(args.format_steps))])
    if args.calib_steps is not None:
        extra_args.extend(["--calib-steps", str(int(args.calib_steps))])
    if args.no_alternating:
        extra_args.append("--no-alternating")
    if args.active_layers is not None:
        extra_args.extend(["--active-layers", str(args.active_layers)])
    if args.rf_layers is not None:
        extra_args.extend(["--rf-layers", str(args.rf_layers)])
    if args.format_layers is not None:
        extra_args.extend(["--format-layers", str(args.format_layers)])
    if args.format_rank is not None:
        extra_args.extend(["--format-rank", str(args.format_rank)])
    if args.reader_layer is not None:
        extra_args.extend(["--reader-layer", str(args.reader_layer)])
    if args.reader_rank is not None:
        extra_args.extend(["--reader-rank", str(int(args.reader_rank))])
    if args.lr_reader is not None:
        extra_args.extend(["--lr-reader", str(float(args.lr_reader))])
    if args.beta_init is not None:
        extra_args.extend(["--beta-init", str(float(args.beta_init))])
    if args.num_knots is not None:
        extra_args.extend(["--num-knots", str(int(args.num_knots))])
    if args.unit_mode is not None:
        extra_args.extend(["--unit-mode", str(args.unit_mode)])
    if args.encoding_mode is not None:
        extra_args.extend(["--encoding-mode", str(args.encoding_mode)])
    if args.no_run_ablations:
        extra_args.append("--no-run-ablations")
    if args.variants is not None:
        extra_args.extend(["--variants", str(args.variants)])

    colab_exe = resolve_colab_exe()
    u0 = run_cmd([colab_exe, "usage"], check=True, stream=True, timeout=60)
    if "Active assignments: 0" not in u0.stdout:
        run_cmd([colab_exe, "sessions"], check=False, stream=True, timeout=60)
        raise RuntimeError("Refusing to start while Active assignments != 0")

    session_created = False
    try:
        session_created = True
        gpu_tier, probe_log = try_provision_bf16_pools(
            colab_exe, SESSION_NAME, max_rounds=max(1, int(args.bf16_rounds))
        )
        if gpu_tier is None:
            session_created = False
            print("[CLI] All 5 valid BF16 pools unavailable (no T4 fallback). Exiting with code 75.", flush=True)
            return EXIT_BF16_UNAVAILABLE

        if args.micro_batch_size is not None:
            micro_batch_size = int(args.micro_batch_size)
        else:
            micro_batch_size = 4 if any(k in gpu_tier for k in ("A100", "H100", "G4", "L4")) else 2
        eval_bucket_bs = 32 if any(k in gpu_tier for k in ("A100", "H100", "G4")) else 16
        gate0_decode_steps = 8

        with tempfile.TemporaryDirectory() as td:
            prep_f = Path(td) / "_prep_stage13.py"
            prep_f.write_text(REMOTE_PREP_SCRIPT, encoding="utf-8")
            for attempt in range(2):
                try:
                    cp_prep = run_cmd(
                        [colab_exe, "exec", "-s", SESSION_NAME, "--timeout", "180", "-f", str(prep_f)],
                        check=False,
                        stream=True,
                        timeout=210,
                    )
                    if cp_prep.returncode == 0:
                        break
                    if attempt == 1:
                        raise subprocess.CalledProcessError(cp_prep.returncode, cp_prep.args, output=cp_prep.stdout)
                except subprocess.TimeoutExpired:
                    if attempt == 1:
                        raise
                print("[CLI] Retrying _prep_stage13.py after transient connection issue...", flush=True)
                time.sleep(5.0)

        uploads = _build_upload_manifest(repo, phase=int(args.phase))
        for local_p, remote_p in uploads:
            if not local_p.is_file():
                raise FileNotFoundError(f"Missing local upload artifact: {local_p}")
            for up_try in range(3):
                cp_up = run_cmd(
                    [colab_exe, "upload", "-s", SESSION_NAME, str(local_p), remote_p],
                    check=False,
                    stream=True,
                    timeout=180,
                )
                if cp_up.returncode == 0:
                    break
                if up_try == 2:
                    raise subprocess.CalledProcessError(cp_up.returncode, cp_up.args, output=cp_up.stdout)
                print(f"[CLI] Retrying upload for {local_p.name}...", flush=True)
                time.sleep(3.0)

        rc, _rep = _execute_remote_phase(
            colab_exe=colab_exe,
            repo=repo,
            phase=int(args.phase),
            seed=int(args.seed),
            out_dir=out_dir,
            budget_minutes=float(args.budget_minutes),
            gpu_tier=gpu_tier,
            probe_log=probe_log,
            micro_batch_size=micro_batch_size,
            eval_bucket_bs=eval_bucket_bs,
            gate0_decode_steps=gate0_decode_steps,
            extra_args=extra_args,
        )
        return int(rc)
    finally:
        if session_created:
            print("[CLI] Shutting down Colab session...", flush=True)
            run_cmd([colab_exe, "stop", "-s", SESSION_NAME], check=False, stream=True, timeout=120)
        print("[CLI] Verifying zero active Colab assignments...", flush=True)
        run_cmd([colab_exe, "status"], check=False, stream=True, timeout=60)
        _ensure_zero_active_assignments(colab_exe, SESSION_NAME)


if __name__ == "__main__":
    raise SystemExit(main())
