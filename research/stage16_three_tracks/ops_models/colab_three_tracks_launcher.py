"""Zero-Leak Colab Pro+ BF16 GPU CLI Launcher for Stage 16 Three-Track Execution.

Orchestrates Track 1 (3-column frozen hosts: 0.5B / 3B / 4B) and Track 2
(Stage 3B strict raw-only 307D rank-32 residual bridge) on qualifying Colab BF16
GPUs (`A100`, `L4`, `A100-HM`, `H100`, `G4`) with:
  - Strict reuse of `research/stage14_open_signal/colab_utils.py` (read-only).
  - Zero T4 FP16 fallback (`EXIT_BF16_UNAVAILABLE = 75`).
  - Pre-start and post-stop `Active assignments: 0` + `0.00/hr` billing guards.
  - Explicit `--dry-run` and `--stage-bundle-only` offline verification modes.
  - Recursive `sanitize_log_file` cleanup across all downloaded logs/JSONs.
"""
from __future__ import annotations

import argparse
import datetime as dt
import json
from pathlib import Path
import sys
import tarfile
import tempfile
from typing import Any, Sequence

REPO_ROOT = Path(__file__).resolve().parents[3]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from research.stage14_open_signal.colab_utils import (  # noqa: E402
    ColabBF16Session,
    DEFAULT_BF16_POOLS,
    EXIT_BF16_UNAVAILABLE,
    _validate_bf16_pools,
    download_tar_and_extract,
    probe_optional_fast_wheels_snippet,
    repo_rel_posix,
    resolve_colab_exe,
    run_cmd,
    run_remote_prep,
    sanitize_for_hygiene,
    sanitize_log_file,
    sanitize_probe_log,
    setup_remote_cache,
    upload_tar_bundle_with_retries,
)

SESSION_NAME = "stage16_three_tracks"
BF16_POOLS = DEFAULT_BF16_POOLS

REMOTE_WORK_ROOT = "/content/stage16_work"
REMOTE_OUT_DIR = "/content/stage16_out"
REMOTE_TAR_PATH = "/content/stage16_out.tar.gz"
REMOTE_WHEEL_PROBE_PATH = "/content/kernel_wheel_probe.json"

REQUIRED_SHARED_FILES: tuple[str, ...] = (
    "research/stage14_open_signal/__init__.py",
    "research/stage14_open_signal/iq_frontend.py",
    "research/stage14_open_signal/gated_lora.py",
    "research/stage15_track_ca/c5_blind/__init__.py",
    "research/stage15_track_ca/c5_blind/c5_panel.py",
    "research/stage16_three_tracks/__init__.py",
)

PACKAGE_INIT_STUBS: tuple[str, ...] = (
    "research/__init__.py",
    "research/stage14_open_signal/__init__.py",
    "research/stage15_track_ca/__init__.py",
    "research/stage16_three_tracks/__init__.py",
    "research/stage16_three_tracks/ops_models/__init__.py",
)

BUNDLE_STAGE16_SUBDIRS: tuple[str, ...] = (
    "research/stage16_three_tracks/ops_models",
    "research/stage16_three_tracks/track1_frozen_hosts",
    "research/stage16_three_tracks/track2_stage3b_bridge",
)

REMOTE_PREP_SCRIPT = r'''
import pathlib, subprocess, sys
for d in [
    "/content/stage16_work/research/stage16_three_tracks",
    "/content/stage16_out",
    "/content/hf_cache",
]:
    pathlib.Path(d).mkdir(parents=True, exist_ok=True)

import torch
print(
    "GPU:",
    torch.cuda.get_device_name(0) if torch.cuda.is_available() else "NONE",
    "vram_gb:",
    round(torch.cuda.get_device_properties(0).total_memory / (1024**3), 2)
    if torch.cuda.is_available()
    else 0.0,
    "bf16_native:",
    bool(torch.cuda.is_bf16_supported()) if torch.cuda.is_available() else False,
    "torch:",
    torch.__version__,
    "cuda:",
    torch.version.cuda,
    flush=True,
)
if not torch.cuda.is_available() or not torch.cuda.is_bf16_supported():
    raise RuntimeError("Qualifying CUDA BF16 GPU is required for Stage 16 execution")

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
    subprocess.check_call(
        [sys.executable, "-m", "pip", "install", "-q", "--upgrade", "transformers>=5.24.0", "accelerate"]
    )
    ver = subprocess.check_output(
        [
            sys.executable,
            "-c",
            "import transformers; from transformers import Qwen3_5ForConditionalGeneration; print(transformers.__version__)",
        ],
        text=True,
    ).strip()
    print("Upgraded transformers OK:", ver, flush=True)
'''

REMOTE_EXEC_TEMPLATE = r'''
import json, os, shutil, subprocess, sys, tarfile
from pathlib import Path

os.environ["HF_HOME"] = "__HF_HOME__"
os.environ["STAGE16_PUBLIC_CACHE_DIR"] = "__PUBLIC_CACHE_DIR__"
os.environ["TOKENIZERS_PARALLELISM"] = "false"
os.environ["PYTORCH_CUDA_ALLOC_CONF"] = "expandable_segments:True"
os.environ["PYTHONPATH"] = "/content/stage16_work"

out_dir = Path("/content/stage16_out")
if out_dir.exists():
    shutil.rmtree(out_dir)
out_dir.mkdir(parents=True, exist_ok=True)
wheel_probe = Path("/content/kernel_wheel_probe.json")
if wheel_probe.is_file():
    shutil.copy2(wheel_probe, out_dir / "kernel_wheel_probe.json")

import torch
if not torch.cuda.is_available() or not torch.cuda.is_bf16_supported():
    raise RuntimeError("Qualifying CUDA BF16 GPU unavailable inside remote exec")
torch.backends.cuda.matmul.allow_tf32 = False
torch.backends.cudnn.allow_tf32 = False

mode = "__MODE__"
columns = __COLUMNS_JSON__
log_path = out_dir / "run.log"

commands = []
if mode in ("track1", "all"):
    commands.append((
        "track1",
        [
            sys.executable, "-u", "-m",
            "research.stage16_three_tracks.track1_frozen_hosts.track1_runner",
            "--columns", *columns,
            "--n-roots", "32",
            "--snr-db", "10.0",
            "--device", "cuda",
            "--dtype", "bfloat16",
            "--include-icl",
            "--include-beta-sensitivity",
            "--output-dir", str(out_dir),
        ],
    ))
if mode in ("track2", "all"):
    commands.append((
        "track2",
        [
            sys.executable, "-u", "-m",
            "research.stage16_three_tracks.track2_stage3b_bridge.stage3b_trainer_eval",
            "--columns", *columns,
            "--device", "cuda",
            "--dtype", "bfloat16",
            "--output-dir", str(out_dir),
        ],
    ))

rc_map = {}
overall_rc = 0
with log_path.open("w", encoding="utf-8") as lf:
    for tag, cmd in commands:
        banner = f"[REMOTE] Running ({tag}): " + " ".join(cmd) + "\n"
        sys.stdout.write(banner)
        sys.stdout.flush()
        lf.write(banner)
        lf.flush()
        proc = subprocess.Popen(
            cmd,
            cwd="/content/stage16_work",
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
        rc_map[tag] = int(rc)
        msg = f"[REMOTE] {tag} exited with rc={rc}\n"
        sys.stdout.write(msg)
        sys.stdout.flush()
        lf.write(msg)
        lf.flush()
        if rc != 0 and overall_rc == 0:
            overall_rc = int(rc)

(out_dir / "remote_task_exit_codes.json").write_text(
    json.dumps(rc_map, indent=2) + "\n", encoding="utf-8"
)
(out_dir / "remote_exit_code.txt").write_text(str(overall_rc) + "\n", encoding="utf-8")

tar_path = Path("/content/stage16_out.tar.gz")
if tar_path.exists():
    tar_path.unlink()
with tarfile.open(tar_path, "w:gz") as tf:
    for p in sorted(out_dir.rglob("*")):
        if p.is_file():
            tf.add(p, arcname=p.relative_to(out_dir).as_posix())
print(f"[REMOTE] Packaged {tar_path} ({tar_path.stat().st_size} bytes)", flush=True)
if overall_rc != 0:
    raise RuntimeError(f"Stage 16 remote execution failed with rc={overall_rc}: {rc_map}")
'''


def collect_bundle_files(
    repo_root: Path,
    stub_dir: Path,
    *,
    require_track_runners: bool = False,
) -> list[tuple[Path, str]]:
    """Collect deterministic `(local_path, archive_rel)` pairs for Colab upload."""
    repo = Path(repo_root).resolve()
    stub_root = Path(stub_dir)
    stub_root.mkdir(parents=True, exist_ok=True)
    files_by_arc: dict[str, Path] = {}

    for rel in REQUIRED_SHARED_FILES:
        lp = repo / rel
        if not lp.is_file():
            raise FileNotFoundError(f"Missing required bundle dependency: {rel}")
        files_by_arc[rel] = lp

    for stub_rel in PACKAGE_INIT_STUBS:
        lp = repo / stub_rel
        if lp.is_file():
            files_by_arc[stub_rel] = lp
        elif stub_rel not in files_by_arc:
            stub_file = stub_root / stub_rel
            stub_file.parent.mkdir(parents=True, exist_ok=True)
            stub_file.write_text("", encoding="utf-8", newline="\n")
            files_by_arc[stub_rel] = stub_file

    for sub_rel in BUNDLE_STAGE16_SUBDIRS:
        sub_dir = repo / sub_rel
        if not sub_dir.is_dir():
            continue
        for py_file in sorted(sub_dir.rglob("*.py")):
            if "__pycache__" in py_file.parts or py_file.is_symlink():
                continue
            arc = py_file.relative_to(repo).as_posix()
            files_by_arc[arc] = py_file

    if require_track_runners:
        for runner_rel in (
            "research/stage16_three_tracks/track1_frozen_hosts/track1_runner.py",
            "research/stage16_three_tracks/track2_stage3b_bridge/stage3b_trainer_eval.py",
        ):
            if runner_rel not in files_by_arc:
                raise FileNotFoundError(f"Missing required track runner in bundle: {runner_rel}")

    return [(files_by_arc[arc], arc) for arc in sorted(files_by_arc)]


def build_stage_bundle_tar(
    files: Sequence[tuple[Path, str]],
    out_tar: Path,
) -> dict[str, Any]:
    """Write a deterministic `.tar.gz` bundle locally (for `--stage-bundle-only` or upload)."""
    out_tar = Path(out_tar)
    out_tar.parent.mkdir(parents=True, exist_ok=True)
    members: list[str] = []
    with tarfile.open(out_tar, "w:gz") as tf:
        for local_p, arc_rel in files:
            lp = Path(local_p)
            if not lp.is_file() or lp.is_symlink():
                raise ValueError(f"Invalid bundle source file: {arc_rel}")
            arc = str(arc_rel).lstrip("/").replace("\\", "/")
            if ".." in Path(arc).parts:
                raise ValueError(f"Unsafe archive relative path: {arc_rel!r}")
            tf.add(lp, arcname=arc)
            members.append(arc)
    return {
        "member_count": len(members),
        "members": members,
        "tar_bytes": int(out_tar.stat().st_size),
    }


def build_remote_prep_script(*, probe_fast_kernels: bool = False) -> str:
    script = REMOTE_PREP_SCRIPT
    if probe_fast_kernels:
        script = script + "\n" + probe_optional_fast_wheels_snippet(REMOTE_WHEEL_PROBE_PATH)
    compile(script, "<remote_prep_stage16>", "exec")
    return script


def build_remote_exec_script(
    *,
    hf_home: str,
    public_cache_dir: str,
    mode: str,
    columns: Sequence[str],
) -> str:
    cols = [c.upper() for c in columns]
    src = (
        REMOTE_EXEC_TEMPLATE.replace("__HF_HOME__", hf_home)
        .replace("__PUBLIC_CACHE_DIR__", public_cache_dir)
        .replace("__MODE__", mode)
        .replace("__COLUMNS_JSON__", json.dumps(cols))
    )
    compile(src, "<remote_exec_stage16>", "exec")
    return src


def sanitize_downloaded_outputs(out_dir: Path) -> list[str]:
    """Run `sanitize_log_file` on all downloaded logs, text files, and JSON/JSONL artifacts."""
    sanitized_rels: list[str] = []
    for p in sorted(Path(out_dir).rglob("*")):
        if not p.is_file():
            continue
        if p.suffix.lower() in {".log", ".txt", ".json", ".jsonl"}:
            sanitize_log_file(p)
            sanitized_rels.append(p.relative_to(out_dir).as_posix())
    return sanitized_rels


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Stage 16 Three-Track Colab BF16 GPU Launcher")
    ap.add_argument("--repo-root", type=str, default=str(REPO_ROOT))
    ap.add_argument("--mode", choices=("track1", "track2", "all"), default="all")
    ap.add_argument("--columns", nargs="+", choices=("A", "B", "C"), default=["A", "B", "C"])
    ap.add_argument(
        "--use-drive-cache",
        action=argparse.BooleanOptionalAction,
        default=True,
        help="Attempt colab drivemount for persistent HF/data cache (default: True)",
    )
    ap.add_argument(
        "--reuse-session",
        type=str,
        default="",
        help="Optional already-provisioned BF16 session name to reuse and release on exit",
    )
    ap.add_argument("--dry-run", action="store_true", help="Validate bundle & scripts offline without touching Colab")
    ap.add_argument(
        "--stage-bundle-only",
        action="store_true",
        help="Build local stage bundle tarball & manifest offline without touching Colab",
    )
    ap.add_argument("--out-dir", type=str, default="research/stage16_three_tracks/results")
    ap.add_argument("--bf16-rounds", type=int, default=3)
    ap.add_argument("--sleep-between-rounds-s", type=float, default=45.0)
    ap.add_argument(
        "--probe-fast-kernels",
        action=argparse.BooleanOptionalAction,
        default=False,
        help="Probe prebuilt --only-binary :all: wheels for flash-linear-attention & causal-conv1d",
    )
    ap.add_argument("--timeout-s", type=int, default=3600)
    args = ap.parse_args(argv)

    _validate_bf16_pools(BF16_POOLS)
    repo = Path(args.repo_root).resolve()
    out_dir = Path(args.out_dir)
    if not out_dir.is_absolute():
        out_dir = repo / out_dir
    out_dir.mkdir(parents=True, exist_ok=True)

    prep_script = build_remote_prep_script(probe_fast_kernels=bool(args.probe_fast_kernels))
    exec_script = build_remote_exec_script(
        hf_home="/content/hf_cache",
        public_cache_dir="/content/public_datasets",
        mode=str(args.mode),
        columns=args.columns,
    )

    if args.dry_run or args.stage_bundle_only:
        with tempfile.TemporaryDirectory() as td:
            files = collect_bundle_files(repo, Path(td), require_track_runners=False)
            bundle_info: dict[str, Any] = {
                "member_count": len(files),
                "members": [arc for _lp, arc in files],
            }
            if args.stage_bundle_only:
                bundle_tar = out_dir / "stage16_bundle.tar.gz"
                bundle_info = build_stage_bundle_tar(files, bundle_tar)
                bundle_info["tar_rel"] = repo_rel_posix(bundle_tar, repo)

        plan = {
            "schema": "stage16_colab_dry_run_v1",
            "mode": str(args.mode),
            "columns": [c.upper() for c in args.columns],
            "use_drive_cache": bool(args.use_drive_cache),
            "bf16_pools": [label for label, _flags, _w in BF16_POOLS],
            "exit_bf16_unavailable": EXIT_BF16_UNAVAILABLE,
            "t4_fp16_forbidden": True,
            "prep_script_compiled": True,
            "exec_script_compiled": True,
            "bundle": bundle_info,
            "out_dir_rel": repo_rel_posix(out_dir, repo),
        }
        plan_path = out_dir / "colab_dry_run_plan.json"
        plan_path.write_text(
            sanitize_for_hygiene(json.dumps(plan, indent=2, allow_nan=False)) + "\n",
            encoding="utf-8",
            newline="\n",
        )
        print(json.dumps(plan, indent=2, allow_nan=False))
        return 0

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
        print(f"[CLI] {sanitize_for_hygiene(repr(exc))}", flush=True)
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
                require_drive=False,
            )

            run_remote_prep(colab_exe, session_name, prep_script, max_attempts=3, timeout_s=600)

            with tempfile.TemporaryDirectory() as td:
                bundle_files = collect_bundle_files(repo, Path(td), require_track_runners=True)
                upload_tar_bundle_with_retries(
                    colab_exe,
                    session_name,
                    bundle_files,
                    REMOTE_WORK_ROOT,
                    max_attempts=3,
                    timeout_s=240,
                )

            driver_src = build_remote_exec_script(
                hf_home=cache_cfg.hf_home,
                public_cache_dir=cache_cfg.public_cache_dir,
                mode=str(args.mode),
                columns=args.columns,
            )
            with tempfile.TemporaryDirectory() as td:
                drv = Path(td) / "_driver_stage16.py"
                drv.write_text(driver_src, encoding="utf-8", newline="\n")
                run_cmd(
                    [colab_exe, "exec", "-s", session_name, "--timeout", str(int(args.timeout_s)), "-f", str(drv)],
                    check=False,
                    stream=True,
                    timeout=int(args.timeout_s) + 120,
                )

            dl_ok, remote_rc = download_tar_and_extract(
                colab_exe,
                session_name,
                REMOTE_TAR_PATH,
                out_dir,
                max_attempts=3,
                timeout_s=300,
            )
            sanitized_files = sanitize_downloaded_outputs(out_dir)

            if dl_ok and remote_rc == 0:
                rc = 0
            else:
                rc = remote_rc if (remote_rc is not None and remote_rc != 0) else 1

            meta = {
                "schema": "stage16_colab_launcher_meta_v1",
                "started_utc": started_utc,
                "finished_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
                "mode": str(args.mode),
                "columns": [c.upper() for c in args.columns],
                "gpu_tier": sess.gpu_tier,
                "drive_mounted": cache_cfg.drive_mounted,
                "out_dir_rel": repo_rel_posix(out_dir, repo),
                "download_ok": dl_ok,
                "remote_rc": remote_rc,
                "sanitized_files": sanitized_files,
                "launcher_rc": rc,
                "probe_log": sanitize_probe_log(sess.probe_log),
            }
            (out_dir / "colab_launcher_meta.json").write_text(
                sanitize_for_hygiene(json.dumps(meta, indent=2, allow_nan=False)) + "\n",
                encoding="utf-8",
                newline="\n",
            )
    except RuntimeError as exc:
        print(f"[CLI] {sanitize_for_hygiene(repr(exc))}", flush=True)
        return 2

    return rc


if __name__ == "__main__":
    raise SystemExit(main())
