"""Verified HuggingFace + ModelScope Mirror Fetcher (Stage 16 M4).

Protocol:
  1. Check local HF hub cache (`~/.cache/huggingface/hub/models--<org>--<name>/snapshots/<rev>/`)
     first; if every pinned file matches exact byte size and SHA-256, return immediately.
  2. Primary: HuggingFace Hub `snapshot_download` into an isolated staging directory.
  3. Fallback: ModelScope mirror download into `~/.cache/modelscope_staging/<repo>/`,
     verifying EVERY file's exact byte size and SHA-256 against ``model_manifest.py``
     (fail closed on any mismatch).
  4. Promote verified files directly into `~/.cache/huggingface/hub/models--.../snapshots/<rev>/`
     as regular files (NEVER Windows symlinks) and write `refs/main` cleanly.
  5. Sanitize any local filesystem paths via `colab_utils.sanitize_for_hygiene` before
     emitting logs or JSON receipts.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import sys
from typing import Any, Sequence
import urllib.request

REPO_ROOT = Path(__file__).resolve().parents[3]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from research.stage14_open_signal.colab_utils import sanitize_for_hygiene  # noqa: E402
from research.stage16_three_tracks.ops_models.model_manifest import (  # noqa: E402
    PinnedFileSpec,
    PinnedModelManifest,
    get_model_manifest,
    hf_model_cache_dir,
    hf_snapshot_dir,
    verify_file_digest,
    verify_snapshot_dir,
)

DEFAULT_MODELSCOPE_BASE_URL = "https://modelscope.cn/models"


def default_hf_hub_root() -> Path:
    """Resolve the local HuggingFace Hub cache directory."""
    hub_env = os.environ.get("HF_HUB_CACHE", "").strip()
    if hub_env:
        return Path(hub_env)
    hf_home = os.environ.get("HF_HOME", "").strip()
    if hf_home:
        return Path(hf_home) / "hub"
    return Path.home() / ".cache" / "huggingface" / "hub"


def default_modelscope_staging_root() -> Path:
    """Resolve the isolated ModelScope staging directory outside the repository."""
    return Path.home() / ".cache" / "modelscope_staging"


def _repo_staging_dir(staging_root: Path, repo_id: str) -> Path:
    return Path(staging_root) / repo_id.replace("/", "--")


def _sanitize_dict(obj: Any) -> Any:
    if isinstance(obj, str):
        return sanitize_for_hygiene(obj, preserve_json_escapes=False)
    if isinstance(obj, list):
        return [_sanitize_dict(x) for x in obj]
    if isinstance(obj, tuple):
        return [_sanitize_dict(x) for x in obj]
    if isinstance(obj, dict):
        return {
            sanitize_for_hygiene(str(k), preserve_json_escapes=False): _sanitize_dict(v)
            for k, v in obj.items()
        }
    return obj


def _write_refs_main(cache_dir: Path, revision: str) -> Path:
    refs_dir = cache_dir / "refs"
    refs_dir.mkdir(parents=True, exist_ok=True)
    main_ref = refs_dir / "main"
    if main_ref.is_symlink():
        main_ref.unlink()
    tmp_ref = refs_dir / ".main.part"
    tmp_ref.write_bytes(revision.encode("ascii"))
    os.replace(tmp_ref, main_ref)
    return main_ref


def inspect_local_hf_cache(
    repo_or_col: str,
    *,
    hub_root: Path | None = None,
    verify_hashes: bool = True,
) -> dict[str, Any]:
    """Inspect local HF snapshot cache for one pinned model without network calls."""
    manifest = get_model_manifest(repo_or_col)
    resolved_hub = Path(hub_root) if hub_root is not None else default_hf_hub_root()
    cache_dir = hf_model_cache_dir(resolved_hub, manifest.repo_id)
    snap_dir = hf_snapshot_dir(resolved_hub, manifest.repo_id, manifest.revision)
    ref_main = cache_dir / "refs" / "main"
    ref_val = ref_main.read_text(encoding="utf-8", errors="replace").strip() if ref_main.is_file() else None

    if not snap_dir.is_dir():
        return _sanitize_dict(
            {
                "column": manifest.column,
                "repo_id": manifest.repo_id,
                "revision": manifest.revision,
                "status": "MISSING",
                "verified": False,
                "refs_main": ref_val,
                "snapshot_dir": str(snap_dir),
                "total_bytes": manifest.total_bytes,
            }
        )

    if not verify_hashes:
        present = [f.filename for f in manifest.files if (snap_dir / f.filename).is_file()]
        all_present = len(present) == len(manifest.files)
        return _sanitize_dict(
            {
                "column": manifest.column,
                "repo_id": manifest.repo_id,
                "revision": manifest.revision,
                "status": "PRESENT_UNHASHED" if all_present else "INCOMPLETE",
                "verified": False,
                "present_files": len(present),
                "expected_files": len(manifest.files),
                "refs_main": ref_val,
                "snapshot_dir": str(snap_dir),
            }
        )

    try:
        blobs_dir = cache_dir / "blobs"
        report = verify_snapshot_dir(
            snap_dir,
            manifest,
            allow_blob_symlink_dir=(blobs_dir if blobs_dir.is_dir() else None),
        )
    except Exception as exc:
        return _sanitize_dict(
            {
                "column": manifest.column,
                "repo_id": manifest.repo_id,
                "revision": manifest.revision,
                "status": "INVALID_OR_INCOMPLETE",
                "verified": False,
                "refs_main": ref_val,
                "snapshot_dir": str(snap_dir),
                "error": repr(exc),
            }
        )

    return _sanitize_dict(
        {
            "column": manifest.column,
            "repo_id": manifest.repo_id,
            "revision": manifest.revision,
            "status": "CACHED_VERIFIED",
            "verified": True,
            "refs_main": ref_val,
            "snapshot_dir": str(snap_dir),
            "verified_files": report["verified_files"],
            "total_bytes": report["total_bytes"],
        }
    )


def stage_and_promote_verified_files(
    staging_dir: Path,
    manifest: PinnedModelManifest,
    *,
    hub_root: Path | None = None,
    move_files: bool = False,
) -> dict[str, Any]:
    """Fail-closed verify all files in ``staging_dir`` and promote to HF cache with zero symlinks."""
    staged = Path(staging_dir)
    verify_snapshot_dir(staged, manifest)

    resolved_hub = Path(hub_root) if hub_root is not None else default_hf_hub_root()
    cache_dir = hf_model_cache_dir(resolved_hub, manifest.repo_id)
    snap_dir = hf_snapshot_dir(resolved_hub, manifest.repo_id, manifest.revision)
    if snap_dir.is_symlink():
        raise ValueError("Target HF snapshot directory must not be a symlink")
    snap_dir.mkdir(parents=True, exist_ok=True)

    for spec in manifest.files:
        src = staged / spec.filename
        dst = snap_dir / spec.filename
        if dst.is_symlink():
            dst.unlink()
        tmp_dst = snap_dir / f".{spec.filename}.promote_tmp"
        if tmp_dst.is_symlink() or tmp_dst.exists():
            tmp_dst.unlink()

        if move_files:
            shutil.move(str(src), str(tmp_dst))
        else:
            shutil.copyfile(str(src), str(tmp_dst))
        os.replace(tmp_dst, dst)

        if dst.is_symlink():
            raise RuntimeError(f"Symlink unexpectedly created for {spec.filename}")

    _write_refs_main(cache_dir, manifest.revision)
    post_report = verify_snapshot_dir(snap_dir, manifest)

    return _sanitize_dict(
        {
            "column": manifest.column,
            "repo_id": manifest.repo_id,
            "revision": manifest.revision,
            "status": "PROMOTED_VERIFIED",
            "verified": True,
            "symlinks_created": 0,
            "refs_main": manifest.revision,
            "snapshot_dir": str(snap_dir),
            "verified_files": post_report["verified_files"],
            "total_bytes": post_report["total_bytes"],
        }
    )


def _stream_download_verified(
    url: str,
    dest_path: Path,
    spec: PinnedFileSpec,
    *,
    timeout_s: float = 30.0,
    chunk_size: int = 4 * 1024 * 1024,
) -> None:
    """Download one file via HTTP(S) streaming and fail-close on size/SHA-256 mismatch."""
    dest_path.parent.mkdir(parents=True, exist_ok=True)
    if dest_path.is_file() and not dest_path.is_symlink():
        try:
            verify_file_digest(dest_path, spec)
            return
        except Exception:
            dest_path.unlink()

    part_path = dest_path.parent / f".{spec.filename}.part"
    if part_path.exists() or part_path.is_symlink():
        part_path.unlink()

    req = urllib.request.Request(url, headers={"User-Agent": "EM-FloatFormer-VerifiedFetcher/1.0"})
    h = hashlib.sha256()
    n_bytes = 0
    try:
        with urllib.request.urlopen(req, timeout=float(timeout_s)) as resp, part_path.open("wb") as out_f:
            while True:
                buf = resp.read(chunk_size)
                if not buf:
                    break
                out_f.write(buf)
                h.update(buf)
                n_bytes += len(buf)
                if n_bytes > spec.size_bytes:
                    raise ValueError(
                        f"Stream exceeded expected byte size for {spec.filename}: "
                        f">{spec.size_bytes}"
                    )
        if n_bytes != spec.size_bytes:
            raise ValueError(
                f"Downloaded size mismatch for {spec.filename}: "
                f"expected {spec.size_bytes}, got {n_bytes}"
            )
        digest = h.hexdigest()
        if digest != spec.sha256:
            raise ValueError(
                f"Downloaded SHA-256 mismatch for {spec.filename}: "
                f"expected {spec.sha256}, got {digest}"
            )
        os.replace(part_path, dest_path)
    finally:
        if part_path.exists() or part_path.is_symlink():
            part_path.unlink(missing_ok=True)


def _download_from_modelscope_mirror(
    manifest: PinnedModelManifest,
    staging_dir: Path,
    *,
    base_url: str = DEFAULT_MODELSCOPE_BASE_URL,
    timeout_s: float = 30.0,
) -> None:
    """Download all pinned files from ModelScope into ``staging_dir`` and fail-close verify."""
    staging_dir.mkdir(parents=True, exist_ok=True)
    try:
        from modelscope.hub.snapshot_download import snapshot_download as ms_snapshot_download  # type: ignore

        ms_snapshot_download(
            model_id=manifest.repo_id,
            local_dir=str(staging_dir),
            allow_file_pattern=list(manifest.filenames),
        )
    except Exception:
        pass

    for spec in manifest.files:
        target = staging_dir / spec.filename
        if target.is_file() and not target.is_symlink():
            try:
                verify_file_digest(target, spec)
                continue
            except Exception:
                target.unlink()
        url = f"{base_url.rstrip('/')}/{manifest.repo_id}/resolve/master/{spec.filename}"
        _stream_download_verified(url, target, spec, timeout_s=timeout_s)

    verify_snapshot_dir(staging_dir, manifest)


def _download_from_hf_primary(
    manifest: PinnedModelManifest,
    staging_dir: Path,
    *,
    timeout_s: float = 30.0,
) -> None:
    """Primary HuggingFace Hub snapshot_download into an isolated staging dir."""
    from huggingface_hub import snapshot_download

    staging_dir.mkdir(parents=True, exist_ok=True)
    snapshot_download(
        repo_id=manifest.repo_id,
        revision=manifest.revision,
        local_dir=str(staging_dir),
        allow_patterns=list(manifest.filenames),
        etag_timeout=float(timeout_s),
    )
    verify_snapshot_dir(staging_dir, manifest)


def fetch_verified_model(
    repo_or_col: str,
    *,
    hub_root: Path | None = None,
    staging_root: Path | None = None,
    allow_network: bool = True,
    prefer_mirror: bool = False,
    timeout_s: float = 30.0,
    move_from_staging: bool = True,
) -> dict[str, Any]:
    """Ensure a pinned model snapshot is present, SHA-256 verified, and symlink-free in HF cache."""
    manifest = get_model_manifest(repo_or_col)
    resolved_hub = Path(hub_root) if hub_root is not None else default_hf_hub_root()
    resolved_staging_root = (
        Path(staging_root) if staging_root is not None else default_modelscope_staging_root()
    )

    cached = inspect_local_hf_cache(manifest.repo_id, hub_root=resolved_hub, verify_hashes=True)
    if cached["verified"]:
        cache_dir = hf_model_cache_dir(resolved_hub, manifest.repo_id)
        if cached.get("refs_main") != manifest.revision:
            _write_refs_main(cache_dir, manifest.revision)
            cached["refs_main"] = manifest.revision
        cached["source"] = "local_hf_cache"
        return _sanitize_dict(cached)

    if not allow_network:
        raise FileNotFoundError(
            f"Model {manifest.repo_id}@{manifest.revision} not verified in local HF cache "
            f"and allow_network=False ({cached.get('status')})"
        )

    errors: list[str] = []
    if not prefer_mirror:
        hf_stage = _repo_staging_dir(resolved_staging_root / "_hf_primary", manifest.repo_id)
        try:
            _download_from_hf_primary(manifest, hf_stage, timeout_s=timeout_s)
            res = stage_and_promote_verified_files(
                hf_stage,
                manifest,
                hub_root=resolved_hub,
                move_files=move_from_staging,
            )
            res["source"] = "huggingface_primary"
            return _sanitize_dict(res)
        except Exception as exc:
            errors.append(f"hf_primary: {sanitize_for_hygiene(repr(exc))}")

    ms_stage = _repo_staging_dir(resolved_staging_root, manifest.repo_id)
    try:
        _download_from_modelscope_mirror(manifest, ms_stage, timeout_s=timeout_s)
        res = stage_and_promote_verified_files(
            ms_stage,
            manifest,
            hub_root=resolved_hub,
            move_files=move_from_staging,
        )
        res["source"] = "modelscope_mirror_verified_against_hf"
        if errors:
            res["fallback_reasons"] = errors
        return _sanitize_dict(res)
    except Exception as exc:
        errors.append(f"modelscope_mirror: {sanitize_for_hygiene(repr(exc))}")
        raise RuntimeError(
            f"Verified fetch failed for {manifest.repo_id}@{manifest.revision}: "
            + " | ".join(errors)
        ) from exc


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Verify or fetch pinned Stage 16 models")
    ap.add_argument("--models", nargs="+", default=["A", "B", "C"], help="Columns (A/B/C) or HF repo IDs")
    ap.add_argument("--check-only", action="store_true", help="Inspect local HF cache without network")
    ap.add_argument("--prefer-mirror", action="store_true", help="Skip HF primary and use ModelScope mirror directly")
    ap.add_argument("--timeout", type=float, default=30.0)
    ap.add_argument("--out", type=Path, default=None, help="Optional sanitized JSON receipt path")
    args = ap.parse_args(argv)

    results: list[dict[str, Any]] = []
    for item in args.models:
        if args.check_only:
            results.append(inspect_local_hf_cache(item, verify_hashes=True))
        else:
            results.append(
                fetch_verified_model(
                    item,
                    allow_network=True,
                    prefer_mirror=bool(args.prefer_mirror),
                    timeout_s=float(args.timeout),
                )
            )

    payload = _sanitize_dict({"models": results})
    text = json.dumps(payload, indent=2, allow_nan=False) + "\n"
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(text, encoding="utf-8", newline="\n")
    print(text, end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
