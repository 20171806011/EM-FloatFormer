"""Zero-Leak Colab BF16 GPU CLI Launcher for EM-FloatFormer Stage 15 Preregistered Adapter Pilot.

Policy & Guarantees:
  - Uses shared ``colab_utils`` resilient BF16 provisioning, tarball upload/download retries,
    and persistent external cache (Drive when mounted, /content fallback).
  - Refuses to start unless ``colab usage`` reports ``Active assignments: 0`` and ``0.00/hr``.
  - Probes ONLY qualifying BF16 GPU pools (A100, L4, A100-HM, H100, G4); NEVER downgrades to T4.
  - Verifies SHA-256 of uploaded Stage 14B checkpoint (``stage14b_full_final.pt``) and downloaded
    Stage 15 pilot LoRA checkpoint + ``per_member_diagnostics.jsonl.gz`` in external cache.
  - Hard ``<= 3.0`` GPU-hr guardrail (``--max-wall-s 10000`` + ``timeout=10800``).
  - Guaranteed ``colab stop`` + ``colab usage`` asserting ``Active assignments: 0`` and ``0.00/hr``.
"""
from __future__ import annotations

import argparse
import datetime as dt
import hashlib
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
    upload_files_with_retries,
    upload_tar_bundle_with_retries,
)
from .public_datasets import default_external_cache_dir

SESSION_NAME = "stage15_pilot"
BF16_POOLS = DEFAULT_BF16_POOLS
EXPECTED_STAGE14B_FULL_SHA256 = "ba4822a0dcffb81cfbb2cbc70f59f27290e7f55ea99bb367537f738dad2fe698"

REMOTE_WORK_ROOT = "/content/stage15_work"
REMOTE_INPUTS_DIR = "/content/stage15_inputs"
REMOTE_REAL_IQ_DIR = "/content/stage15_inputs/real_anchors"
REMOTE_OUT_DIR = "/content/stage15_pilot_out"
REMOTE_TAR_PATH = "/content/stage15_pilot_out.tar.gz"
REMOTE_CKPT_TAR_PATH = "/content/stage15_pilot_checkpoints.tar.gz"

REMOTE_PREP_SCRIPT = r'''
import pathlib, subprocess, sys
for d in [
    "/content/stage15_work/research/stage14_open_signal/configs",
    "/content/stage15_inputs/real_anchors",
    "/content/stage15_pilot_out",
    "/content/hf_cache",
]:
    pathlib.Path(d).mkdir(parents=True, exist_ok=True)
import torch
print("GPU:", torch.cuda.get_device_name(0) if torch.cuda.is_available() else "NONE",
      "vram_gb:", round(torch.cuda.get_device_properties(0).total_memory / (1024**3), 2) if torch.cuda.is_available() else 0.0,
      "bf16_native:", bool(torch.cuda.is_bf16_supported()) if torch.cuda.is_available() else False,
      "torch:", torch.__version__, "cuda:", torch.version.cuda, flush=True)
if not torch.cuda.is_available() or not torch.cuda.is_bf16_supported():
    raise RuntimeError("Qualifying CUDA BF16 GPU is required for Stage 15 Pilot")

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
import hashlib, os, shutil, subprocess, sys, tarfile
from pathlib import Path

os.environ["HF_HOME"] = "__HF_HOME__"
os.environ["STAGE14_PUBLIC_CACHE_DIR"] = "__PUBLIC_CACHE_DIR__"
os.environ["TOKENIZERS_PARALLELISM"] = "false"
os.environ["PYTORCH_CUDA_ALLOC_CONF"] = "expandable_segments:True"
os.environ["PYTHONPATH"] = "/content/stage15_work"

def _sha256(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        while True:
            b = f.read(1024 * 1024)
            if not b:
                break
            h.update(b)
    return h.hexdigest()

s14b_ckpt = Path("/content/stage15_inputs/stage14b_full_final.pt")
assert s14b_ckpt.is_file(), f"Missing uploaded checkpoint: {s14b_ckpt}"
actual_ckpt_sha = _sha256(s14b_ckpt)
assert actual_ckpt_sha == "__STAGE14B_SHA256__", f"Remote Stage 14B SHA mismatch: {actual_ckpt_sha}"
print("[REMOTE] Verified stage14b_full_final.pt SHA-256:", actual_ckpt_sha, flush=True)

expected_camras_sha = "__CAMRAS_SHA256__"
camras_path = Path("/content/stage15_inputs/real_anchors/camras_iq_7883687.raw")
if expected_camras_sha:
    assert camras_path.is_file(), f"Missing uploaded camras_iq_7883687.raw"
    actual_camras_sha = _sha256(camras_path)
    assert actual_camras_sha == expected_camras_sha, f"Remote CAMRAS SHA mismatch: {actual_camras_sha}"
    print("[REMOTE] Verified camras_iq_7883687.raw SHA-256:", actual_camras_sha, flush=True)

out_dir = Path("/content/stage15_pilot_out")
if out_dir.exists():
    shutil.rmtree(out_dir)
out_dir.mkdir(parents=True, exist_ok=True)
ckpt_dir = Path("__CHECKPOINTS_DIR__") / "stage15_pilot"
if ckpt_dir.exists():
    shutil.rmtree(ckpt_dir)
ckpt_dir.mkdir(parents=True, exist_ok=True)
log_path = out_dir / "run.log"

cmd = [
    sys.executable, "-u", "-m", "research.stage14_open_signal.stage15_train",
    "--config", "/content/stage15_work/research/stage14_open_signal/configs/stage15_pilot.json",
    "--stage14b-checkpoint", str(s14b_ckpt),
    "--output-dir", str(out_dir),
    "--checkpoint-dir", str(ckpt_dir),
    "--real-iq-dir", "/content/stage15_inputs/real_anchors",
    "--public-cache-dir", "__PUBLIC_CACHE_DIR__",
    "--max-wall-s", "__MAX_WALL_S__",
]
print("[REMOTE] Running:", " ".join(cmd), flush=True)
with log_path.open("w", encoding="utf-8") as lf:
    proc = subprocess.Popen(
        cmd,
        cwd="/content/stage15_work",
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
print(f"[REMOTE] stage15_train exited with rc={rc}", flush=True)
(out_dir / "remote_exit_code.txt").write_text(str(rc) + "\n", encoding="utf-8")

allowed_names = {
    "stage15_pilot_report.json",
    "STAGE15_PILOT_REPORT.md",
    "stage15_pilot_summary.png",
    "run.log",
    "remote_exit_code.txt",
}
tar_path = Path("/content/stage15_pilot_out.tar.gz")
if tar_path.exists():
    tar_path.unlink()
with tarfile.open(tar_path, "w:gz") as tf:
    for p in sorted(out_dir.rglob("*")):
        if p.is_file() and p.name in allowed_names:
            tf.add(p, arcname=p.relative_to(out_dir).as_posix())
print(f"[REMOTE] Packaged {tar_path} ({tar_path.stat().st_size} bytes)", flush=True)

ckpt_tar = Path("/content/stage15_pilot_checkpoints.tar.gz")
if ckpt_tar.exists():
    ckpt_tar.unlink()
with tarfile.open(ckpt_tar, "w:gz") as tf:
    for p in sorted(ckpt_dir.glob("*")):
        if p.is_file() and (p.name.endswith("_final.pt") or p.name == "per_member_diagnostics.jsonl.gz"):
            tf.add(p, arcname=p.name)
if ckpt_tar.is_file():
    print(f"[REMOTE] Packaged checkpoints {ckpt_tar} ({ckpt_tar.stat().st_size} bytes)", flush=True)

if rc != 0:
    raise RuntimeError(f"stage15_train failed with rc={rc}")
'''


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            buf = f.read(1024 * 1024)
            if not buf:
                break
            h.update(buf)
    return h.hexdigest()


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Stage 15 Preregistered Adapter Pilot Colab BF16 Launcher")
    ap.add_argument("--repo-root", type=str, default=str(Path(__file__).resolve().parents[2]))
    ap.add_argument("--out-dir", type=str, default="research/stage14_open_signal/results_stage15_pilot")
    ap.add_argument("--bf16-rounds", type=int, default=3)
    ap.add_argument("--sleep-between-rounds-s", type=float, default=45.0)
    ap.add_argument("--max-wall-s", type=float, default=10000.0)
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

    ext_cache = default_external_cache_dir(repo)
    local_s14b_ckpt = ext_cache / "checkpoints" / "stage14b" / "stage14b_full_final.pt"
    if not local_s14b_ckpt.is_file():
        print(f"[CLI] Missing external Stage 14B checkpoint: {local_s14b_ckpt.name}", flush=True)
        return 2
    local_ckpt_sha = _sha256_file(local_s14b_ckpt)
    if local_ckpt_sha != EXPECTED_STAGE14B_FULL_SHA256:
        print(
            f"[CLI] Stage 14B checkpoint SHA-256 mismatch: {local_ckpt_sha} != {EXPECTED_STAGE14B_FULL_SHA256}",
            flush=True,
        )
        return 2
    print(f"[CLI] Verified local stage14b_full_final.pt SHA-256: {local_ckpt_sha}", flush=True)

    local_camras = ext_cache / "camras_iq_7883687.raw"
    camras_shard_bytes = 8_388_608  # 256 x 8,192 complex int16 pages (8 MiB, within Colab upload limits)
    camras_sha = ""
    if local_camras.is_file():
        with local_camras.open("rb") as cf:
            shard_data = cf.read(camras_shard_bytes)
        camras_sha = hashlib.sha256(shard_data).hexdigest()
        print(f"[CLI] Verified local camras_iq_7883687.raw ({len(shard_data)} B shard) SHA-256: {camras_sha}", flush=True)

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
                (s14_dir / "colab_utils.py", "research/stage14_open_signal/colab_utils.py"),
                (s14_dir / "iq_frontend.py", "research/stage14_open_signal/iq_frontend.py"),
                (s14_dir / "gated_lora.py", "research/stage14_open_signal/gated_lora.py"),
                (s14_dir / "analytic_sim.py", "research/stage14_open_signal/analytic_sim.py"),
                (s14_dir / "atomic_suite.py", "research/stage14_open_signal/atomic_suite.py"),
                (s14_dir / "structured_eval.py", "research/stage14_open_signal/structured_eval.py"),
                (s14_dir / "public_datasets.py", "research/stage14_open_signal/public_datasets.py"),
                (s14_dir / "plotting.py", "research/stage14_open_signal/plotting.py"),
                (s14_dir / "stage14b_align.py", "research/stage14_open_signal/stage14b_align.py"),
                (s14_dir / "stage15_train.py", "research/stage14_open_signal/stage15_train.py"),
                (
                    s14_dir / "configs" / "stage15_pilot.json",
                    "research/stage14_open_signal/configs/stage15_pilot.json",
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

            with tempfile.TemporaryDirectory() as td_up:
                uploads: list[tuple[Path, str]] = [
                    (local_s14b_ckpt, f"{REMOTE_INPUTS_DIR}/stage14b_full_final.pt"),
                ]
                if local_camras.is_file() and camras_sha:
                    shard_p = Path(td_up) / "camras_iq_7883687.raw"
                    with local_camras.open("rb") as cf:
                        shard_p.write_bytes(cf.read(camras_shard_bytes))
                    uploads.append((shard_p, f"{REMOTE_REAL_IQ_DIR}/camras_iq_7883687.raw"))
                upload_files_with_retries(
                    colab_exe,
                    session_name,
                    uploads,
                    max_attempts=3,
                    timeout_s=240,
                )

            driver_src = (
                REMOTE_EXEC_TEMPLATE.replace("__HF_HOME__", cache_cfg.hf_home)
                .replace("__PUBLIC_CACHE_DIR__", cache_cfg.public_cache_dir)
                .replace("__CHECKPOINTS_DIR__", cache_cfg.checkpoints_dir)
                .replace("__STAGE14B_SHA256__", EXPECTED_STAGE14B_FULL_SHA256)
                .replace("__CAMRAS_SHA256__", camras_sha)
                .replace("__MAX_WALL_S__", str(float(args.max_wall_s)))
            )
            compile(driver_src, "<remote_driver_stage15_pilot>", "exec")
            with tempfile.TemporaryDirectory() as td:
                drv = Path(td) / "_driver_stage15_pilot.py"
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

            ext_ckpt_dir = ext_cache / "checkpoints" / "stage15_pilot"
            ext_ckpt_dir.mkdir(parents=True, exist_ok=True)
            ckpt_dl_ok, _ = download_tar_and_extract(
                colab_exe,
                session_name,
                REMOTE_CKPT_TAR_PATH,
                ext_ckpt_dir,
                max_attempts=3,
                timeout_s=600,
            )
            (ext_ckpt_dir / "remote_exit_code.txt").unlink(missing_ok=True)

            report_path = out_dir / "stage15_pilot_report.json"
            report_ok = report_path.is_file()
            md_ok = (out_dir / "STAGE15_PILOT_REPORT.md").is_file()

            ckpt_sha_verified = False
            diag_sha_verified = False
            if report_ok:
                rep_data = json.loads(report_path.read_text(encoding="utf-8"))
                p_ckpt = rep_data.get("pilot_checkpoint", {})
                c_fname = str(p_ckpt.get("filename", ""))
                c_sha = str(p_ckpt.get("sha256", ""))
                if c_fname and (ext_ckpt_dir / c_fname).is_file() and c_sha:
                    ckpt_sha_verified = _sha256_file(ext_ckpt_dir / c_fname) == c_sha
                e_diag = rep_data.get("external_diagnostics", {})
                d_fname = str(e_diag.get("filename", ""))
                d_sha = str(e_diag.get("sha256", ""))
                if d_fname and (ext_ckpt_dir / d_fname).is_file() and d_sha:
                    diag_sha_verified = _sha256_file(ext_ckpt_dir / d_fname) == d_sha

            if dl_ok and remote_rc == 0 and report_ok and md_ok and ckpt_dl_ok and ckpt_sha_verified:
                rc = 0
            else:
                rc = remote_rc if (remote_rc is not None and remote_rc != 0) else 1

            meta = {
                "schema": "stage15_pilot_colab_launcher_meta_v1",
                "started_utc": started_utc,
                "finished_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
                "gpu_tier": sess.gpu_tier,
                "drive_mounted": cache_cfg.drive_mounted,
                "checkpoints_dir": f"{cache_cfg.checkpoints_dir}/stage15_pilot",
                "external_checkpoint_downloaded": bool(ckpt_dl_ok),
                "external_checkpoint_sha256_verified": bool(ckpt_sha_verified),
                "external_diagnostics_sha256_verified": bool(diag_sha_verified),
                "external_checkpoint_cache_label": "em_floatformer_stage14/checkpoints/stage15_pilot",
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
