"""Zero-Leak Colab BF16 GPU CLI Launcher for EM-FloatFormer Stage 14B (Frozen-Base Frontend Alignment).

Policy & Guarantees:
  - Uses shared ``colab_utils`` resilient BF16 provisioning, tarball upload/download retries,
    and persistent Google Drive cache mount (``/content/drive/MyDrive/em_floatformer_stage14_cache``).
  - Refuses to start unless ``colab usage`` reports ``Active assignments: 0`` and ``0.00/hr``.
  - Probes ONLY qualifying BF16 GPU pools (A100, L4, A100-HM, H100, G4); NEVER downgrades to T4.
  - Saves Stage 14B checkpoints (``full`` & ``raw_only``) externally to Drive/checkpoints/stage14b/
    (never inside git repo) and downloads ONLY reports, plots, and sanitized logs.
  - Guaranteed ``colab stop`` + ``colab usage`` asserting ``Active assignments: 0`` and ``0.00/hr``.
"""
from __future__ import annotations

import argparse
import datetime as dt
import json
import tempfile
from pathlib import Path
from typing import Sequence

from .colab_utils import (
    ColabBF16Session,
    DEFAULT_BF16_POOLS,
    EXIT_BF16_UNAVAILABLE,
    download_tar_and_extract,
    repo_rel_posix,
    resolve_colab_exe,
    run_cmd,
    run_remote_prep,
    sanitize_log_file,
    sanitize_probe_log,
    setup_remote_cache,
    upload_tar_bundle_with_retries,
)
from .public_datasets import default_external_cache_dir

SESSION_NAME = "stage14b_align"
BF16_POOLS = DEFAULT_BF16_POOLS

REMOTE_WORK_ROOT = "/content/stage14b_work"
REMOTE_OUT_DIR = "/content/stage14b_out"
REMOTE_TAR_PATH = "/content/stage14b_out.tar.gz"
REMOTE_CKPT_TAR_PATH = "/content/stage14b_checkpoints.tar.gz"

REMOTE_PREP_SCRIPT = r'''
import pathlib, subprocess, sys
for d in [
    "/content/stage14b_work/research/stage14_open_signal/configs",
    "/content/stage14b_work/research/stage14_open_signal/results_stage14a_gpu",
    "/content/stage14b_out",
    "/content/hf_cache",
]:
    pathlib.Path(d).mkdir(parents=True, exist_ok=True)
import torch
print("GPU:", torch.cuda.get_device_name(0) if torch.cuda.is_available() else "NONE",
      "vram_gb:", round(torch.cuda.get_device_properties(0).total_memory / (1024**3), 2) if torch.cuda.is_available() else 0.0,
      "bf16_native:", bool(torch.cuda.is_bf16_supported()) if torch.cuda.is_available() else False,
      "torch:", torch.__version__, "cuda:", torch.version.cuda, flush=True)
if not torch.cuda.is_available() or not torch.cuda.is_bf16_supported():
    raise RuntimeError("Qualifying CUDA BF16 GPU is required for Stage 14B alignment")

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
os.environ["PYTHONPATH"] = "/content/stage14b_work"

out_dir = Path("/content/stage14b_out")
if out_dir.exists():
    shutil.rmtree(out_dir)
out_dir.mkdir(parents=True, exist_ok=True)
ckpt_dir = Path("__CHECKPOINTS_DIR__") / "stage14b"
ckpt_dir.mkdir(parents=True, exist_ok=True)
log_path = out_dir / "run.log"

cmd = [
    sys.executable, "-u", "-m", "research.stage14_open_signal.stage14b_align",
    "--config", "/content/stage14b_work/research/stage14_open_signal/configs/stage14b_align.json",
    "--output-dir", str(out_dir),
    "--checkpoint-dir", str(ckpt_dir),
    "--step5-telemetry", "/content/stage14b_work/research/stage14_open_signal/results_stage14a_gpu/stage14a_step5_telemetry.json",
]
print("[REMOTE] Running:", " ".join(cmd), flush=True)
with log_path.open("w", encoding="utf-8") as lf:
    proc = subprocess.Popen(
        cmd,
        cwd="/content/stage14b_work",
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
print(f"[REMOTE] stage14b_align exited with rc={rc}", flush=True)
(out_dir / "remote_exit_code.txt").write_text(str(rc) + "\n", encoding="utf-8")

allowed_names = {
    "stage14b_report.json",
    "STAGE14B_REPORT.md",
    "stage14b_summary.png",
    "stage14b_reversibility_c5.png",
    "run.log",
    "remote_exit_code.txt",
}
tar_path = Path("/content/stage14b_out.tar.gz")
if tar_path.exists():
    tar_path.unlink()
with tarfile.open(tar_path, "w:gz") as tf:
    for p in sorted(out_dir.rglob("*")):
        if p.is_file() and p.name in allowed_names:
            tf.add(p, arcname=p.relative_to(out_dir).as_posix())
print(f"[REMOTE] Packaged {tar_path} ({tar_path.stat().st_size} bytes)", flush=True)

ckpt_tar = Path("/content/stage14b_checkpoints.tar.gz")
if ckpt_tar.exists():
    ckpt_tar.unlink()
with tarfile.open(ckpt_tar, "w:gz") as tf:
    for p in sorted(ckpt_dir.glob("*_final.pt")):
        if p.is_file():
            tf.add(p, arcname=p.name)
if ckpt_tar.is_file():
    print(f"[REMOTE] Packaged checkpoints {ckpt_tar} ({ckpt_tar.stat().st_size} bytes)", flush=True)

if rc != 0:
    raise RuntimeError(f"stage14b_align failed with rc={rc}")
'''


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Stage 14B Frozen-Base Frontend Alignment Colab BF16 Launcher")
    ap.add_argument("--repo-root", type=str, default=str(Path(__file__).resolve().parents[2]))
    ap.add_argument("--out-dir", type=str, default="research/stage14_open_signal/results_stage14b")
    ap.add_argument("--bf16-rounds", type=int, default=3)
    ap.add_argument("--sleep-between-rounds-s", type=float, default=45.0)
    ap.add_argument(
        "--use-drive-cache",
        action=argparse.BooleanOptionalAction,
        default=True,
        help="Mount Google Drive for persistent HF/checkpoint cache",
    )
    ap.add_argument("--require-drive", action="store_true", help="Fail if Google Drive mount is unavailable")
    ap.add_argument("--reuse-session", type=str, default="", help="Optional existing BF16 session name to reuse")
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
            cache_cfg = setup_remote_cache(
                colab_exe,
                session_name,
                use_drive=bool(args.use_drive_cache),
                require_drive=bool(args.require_drive),
            )
            run_remote_prep(colab_exe, session_name, REMOTE_PREP_SCRIPT, max_attempts=3, timeout_s=600)

            s14_dir = repo / "research" / "stage14_open_signal"
            bundle_files: list[tuple[Path, str]] = [
                (s14_dir / "__init__.py", "research/stage14_open_signal/__init__.py"),
                (s14_dir / "iq_frontend.py", "research/stage14_open_signal/iq_frontend.py"),
                (s14_dir / "gated_lora.py", "research/stage14_open_signal/gated_lora.py"),
                (s14_dir / "analytic_sim.py", "research/stage14_open_signal/analytic_sim.py"),
                (s14_dir / "atomic_suite.py", "research/stage14_open_signal/atomic_suite.py"),
                (s14_dir / "structured_eval.py", "research/stage14_open_signal/structured_eval.py"),
                (s14_dir / "public_datasets.py", "research/stage14_open_signal/public_datasets.py"),
                (s14_dir / "plotting.py", "research/stage14_open_signal/plotting.py"),
                (s14_dir / "stage14b_align.py", "research/stage14_open_signal/stage14b_align.py"),
                (
                    s14_dir / "configs" / "stage14b_align.json",
                    "research/stage14_open_signal/configs/stage14b_align.json",
                ),
                (
                    s14_dir / "results_stage14a_gpu" / "stage14a_step5_telemetry.json",
                    "research/stage14_open_signal/results_stage14a_gpu/stage14a_step5_telemetry.json",
                ),
            ]
            with tempfile.TemporaryDirectory() as td:
                empty_init = Path(td) / "__init__.py"
                empty_init.write_text("", encoding="utf-8")
                bundle_files.insert(0, (empty_init, "research/__init__.py"))
                upload_tar_bundle_with_retries(
                    colab_exe,
                    session_name,
                    bundle_files,
                    REMOTE_WORK_ROOT,
                    max_attempts=3,
                    timeout_s=240,
                )

            driver_src = (
                REMOTE_EXEC_TEMPLATE.replace("__HF_HOME__", cache_cfg.hf_home)
                .replace("__PUBLIC_CACHE_DIR__", cache_cfg.public_cache_dir)
                .replace("__CHECKPOINTS_DIR__", cache_cfg.checkpoints_dir)
            )
            compile(driver_src, "<remote_driver_stage14b>", "exec")
            with tempfile.TemporaryDirectory() as td:
                drv = Path(td) / "_driver_stage14b.py"
                drv.write_text(driver_src, encoding="utf-8")
                run_cmd(
                    [colab_exe, "exec", "-s", session_name, "--timeout", "1800", "-f", str(drv)],
                    check=False,
                    stream=True,
                    timeout=10800,
                )

            dl_ok, remote_rc = download_tar_and_extract(
                colab_exe,
                session_name,
                REMOTE_TAR_PATH,
                out_dir,
                max_attempts=3,
                timeout_s=300,
            )
            sanitize_log_file(out_dir / "run.log")

            ext_ckpt_dir = default_external_cache_dir(repo) / "checkpoints" / "stage14b"
            ext_ckpt_dir.mkdir(parents=True, exist_ok=True)
            ckpt_dl_ok, _ = download_tar_and_extract(
                colab_exe,
                session_name,
                REMOTE_CKPT_TAR_PATH,
                ext_ckpt_dir,
                max_attempts=2,
                timeout_s=300,
            )
            (ext_ckpt_dir / "remote_exit_code.txt").unlink(missing_ok=True)

            report_ok = (out_dir / "stage14b_report.json").is_file()
            md_ok = (out_dir / "STAGE14B_REPORT.md").is_file()
            if dl_ok and remote_rc == 0 and report_ok and md_ok:
                rc = 0
            else:
                rc = remote_rc if (remote_rc is not None and remote_rc != 0) else 1

            meta = {
                "schema": "stage14b_colab_launcher_meta_v1",
                "started_utc": started_utc,
                "finished_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
                "gpu_tier": sess.gpu_tier,
                "drive_mounted": cache_cfg.drive_mounted,
                "checkpoints_dir": f"{cache_cfg.checkpoints_dir}/stage14b",
                "external_checkpoint_backup_downloaded": bool(ckpt_dl_ok),
                "external_checkpoint_cache_label": "em_floatformer_stage14/checkpoints/stage14b",
                "out_dir_rel": repo_rel_posix(out_dir, repo),
                "download_ok": dl_ok,
                "remote_rc": remote_rc,
                "report_present": report_ok,
                "markdown_present": md_ok,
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
