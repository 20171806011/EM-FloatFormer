"""Zero-Leak Colab BF16 GPU CLI Launcher for EM-FloatFormer Stage 14A Qwen3.5-4B Verification.

Policy & Guarantees:
  - Uses shared ``colab_utils`` resilient BF16 provisioning, upload/prep/download retries,
    optional Google Drive cache mount, and fast kernel prebuilt wheel probe.
  - Zero Windows drive-path literals anywhere in source; dynamically resolves ``colab``.
  - Refuses to start unless ``colab usage`` reports ``Active assignments: 0`` and ``0.00/hr``.
  - Probes ONLY qualifying BF16 GPU pools (A100, L4, A100-HM, H100, G4).
    NEVER falls back to T4 FP16 (exits cleanly with code 75).
  - Uploads ONLY ``research/stage14_open_signal/`` modules.
  - Writes repo-relative POSIX paths in ``launcher_meta.json`` (HYGIENE_HITS == 0).
  - Guaranteed ``colab stop`` + ``colab usage`` asserting ``Active assignments: 0`` and ``0.00/hr``.
"""
from __future__ import annotations

import argparse
import datetime as dt
import json
import shutil
import tempfile
from pathlib import Path
from typing import Sequence

from .colab_utils import (
    ColabBF16Session,
    DEFAULT_BF16_POOLS,
    EXIT_BF16_UNAVAILABLE,
    download_tar_and_extract,
    probe_optional_fast_wheels_snippet,
    repo_rel_posix,
    resolve_colab_exe,
    run_cmd,
    run_remote_prep,
    sanitize_log_file,
    sanitize_probe_log,
    setup_remote_cache,
    try_provision_bf16_pools,
    upload_files_with_retries,
)

SESSION_NAME = "stage14a_verify"
BF16_POOLS = DEFAULT_BF16_POOLS

REMOTE_WORK_ROOT = "/content/stage14a_work"
REMOTE_OUT_DIR = "/content/stage14a_out"
REMOTE_TAR_PATH = "/content/stage14a_out.tar.gz"
REMOTE_WHEEL_PROBE_PATH = "/content/kernel_wheel_probe.json"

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

os.environ["HF_HOME"] = "__HF_HOME__"
os.environ["STAGE14_PUBLIC_CACHE_DIR"] = "__PUBLIC_CACHE_DIR__"
os.environ["TOKENIZERS_PARALLELISM"] = "false"
os.environ["PYTORCH_CUDA_ALLOC_CONF"] = "expandable_segments:True"
os.environ["PYTHONPATH"] = "/content/stage14a_work"

out_dir = Path("/content/stage14a_out")
if out_dir.exists():
    shutil.rmtree(out_dir)
out_dir.mkdir(parents=True, exist_ok=True)
wheel_probe = Path("/content/kernel_wheel_probe.json")
if wheel_probe.is_file():
    shutil.copy2(wheel_probe, out_dir / "kernel_wheel_probe.json")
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


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Stage 14A Qwen/Qwen3.5-4B Colab BF16 verification launcher")
    ap.add_argument("--repo-root", type=str, default=str(Path(__file__).resolve().parents[2]))
    ap.add_argument("--out-dir", type=str, default="research/stage14_open_signal/results_stage14a_gpu")
    ap.add_argument("--num-prompts", type=int, default=256)
    ap.add_argument("--decode-steps", type=int, default=32)
    ap.add_argument("--batch-size", type=int, default=16)
    ap.add_argument("--bench-seq-len", type=int, default=2048)
    ap.add_argument("--bf16-rounds", type=int, default=3)
    ap.add_argument("--sleep-between-rounds-s", type=float, default=45.0)
    ap.add_argument("--use-drive-cache", action="store_true", help="Attempt colab drivemount for persistent HF/data cache")
    ap.add_argument(
        "--probe-fast-kernels",
        action=argparse.BooleanOptionalAction,
        default=False,
        help="Optional isolated trial: probe prebuilt --only-binary :all: wheels for flash-linear-attention and causal-conv1d during prep",
    )
    ap.add_argument("--reuse-session", type=str, default="", help="Optional already-provisioned BF16 session name to reuse and cleanly release on exit")
    args = ap.parse_args(argv)

    repo = Path(args.repo_root).resolve()
    out_dir = Path(args.out_dir)
    if not out_dir.is_absolute():
        out_dir = repo / out_dir
    out_dir.mkdir(parents=True, exist_ok=True)
    colab_exe = resolve_colab_exe()

    started_utc = dt.datetime.now(dt.timezone.utc).isoformat()
    try:
        ctx = ColabBF16Session(
            colab_exe,
            SESSION_NAME,
            reuse_session=args.reuse_session,
            pools=BF16_POOLS,
            max_rounds=max(1, int(args.bf16_rounds)),
            sleep_between_rounds_s=float(args.sleep_between_rounds_s),
        )
    except Exception as exc:
        print(f"[CLI] {exc}", flush=True)
        return 2

    rc = 1
    try:
        with ctx as sess:
            if sess.gpu_tier is None:
                print("[CLI] No qualifying BF16 GPU pool available; exiting cleanly (75).", flush=True)
                return EXIT_BF16_UNAVAILABLE

            session_name = sess.session

            # 0. Optional Drive mount / remote cache configuration
            cache_cfg = setup_remote_cache(
                colab_exe,
                session_name,
                use_drive=bool(args.use_drive_cache),
                require_drive=False,
            )

            # 1. Prep remote environment & check transformers>=5.24.0 + optional fast kernel wheels
            prep_script = REMOTE_PREP_SCRIPT
            if args.probe_fast_kernels:
                prep_script = prep_script + "\n" + probe_optional_fast_wheels_snippet(REMOTE_WHEEL_PROBE_PATH)
            run_remote_prep(colab_exe, session_name, prep_script, max_attempts=3, timeout_s=600)

            # 2. Upload stage14_open_signal modules with retries
            s14_files = [
                "__init__.py",
                "iq_frontend.py",
                "gated_lora.py",
                "analytic_sim.py",
                "public_datasets.py",
                "run_stage14a_qwen_verify.py",
            ]
            with tempfile.TemporaryDirectory() as td:
                empty_init = Path(td) / "__init__.py"
                empty_init.write_text("", encoding="utf-8")
                uploads: list[tuple[Path, str]] = [
                    (empty_init, f"{REMOTE_WORK_ROOT}/research/__init__.py"),
                ]
                for rel in s14_files:
                    uploads.append(
                        (
                            repo / "research/stage14_open_signal" / rel,
                            f"{REMOTE_WORK_ROOT}/research/stage14_open_signal/{rel}",
                        )
                    )
                upload_files_with_retries(colab_exe, session_name, uploads, max_attempts=3, timeout_s=180)

            # 3. Execute remote verification
            driver_src = (
                REMOTE_EXEC_TEMPLATE.replace("__HF_HOME__", cache_cfg.hf_home)
                .replace("__PUBLIC_CACHE_DIR__", cache_cfg.public_cache_dir)
                .replace("__NUM_PROMPTS__", str(int(args.num_prompts)))
                .replace("__DECODE_STEPS__", str(int(args.decode_steps)))
                .replace("__BATCH_SIZE__", str(int(args.batch_size)))
                .replace("__BENCH_SEQ_LEN__", str(int(args.bench_seq_len)))
            )
            compile(driver_src, "<remote_driver_stage14a>", "exec")
            with tempfile.TemporaryDirectory() as td:
                drv = Path(td) / "_driver_stage14a.py"
                drv.write_text(driver_src, encoding="utf-8")
                run_cmd(
                    [colab_exe, "exec", "-s", session_name, "--timeout", "1800", "-f", str(drv)],
                    check=False,
                    stream=True,
                    timeout=1900,
                )

            # 4. Download results tarball with retries and inspect remote_exit_code.txt
            dl_ok, remote_rc = download_tar_and_extract(
                colab_exe,
                session_name,
                REMOTE_TAR_PATH,
                out_dir,
                max_attempts=3,
                timeout_s=300,
            )
            sanitize_log_file(out_dir / "run.log")

            report_ok = (out_dir / "stage14a_qwen_report.json").is_file()
            telemetry_ok = (out_dir / "stage14a_step5_telemetry.json").is_file()
            if dl_ok and remote_rc == 0 and report_ok and telemetry_ok:
                rc = 0
            else:
                rc = remote_rc if (remote_rc is not None and remote_rc != 0) else 1

            meta = {
                "schema": "stage14a_colab_launcher_meta_v2",
                "started_utc": started_utc,
                "finished_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
                "gpu_tier": sess.gpu_tier,
                "drive_mounted": cache_cfg.drive_mounted,
                "out_dir_rel": repo_rel_posix(out_dir, repo),
                "download_ok": dl_ok,
                "remote_rc": remote_rc,
                "report_present": report_ok,
                "telemetry_present": telemetry_ok,
                "launcher_rc": rc,
                "probe_log": sanitize_probe_log(sess.probe_log),
            }
            (out_dir / "launcher_meta.json").write_text(json.dumps(meta, indent=2), encoding="utf-8")
    except RuntimeError as exc:
        print(f"[CLI] {exc}", flush=True)
        return 2

    return rc


if __name__ == "__main__":
    raise SystemExit(main())
