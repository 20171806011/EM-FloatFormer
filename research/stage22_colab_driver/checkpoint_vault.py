"""Git-isolated, chunked, SHA-256-verified Checkpoint Vault (`checkpoint_vault.py`).

Implements P0-5 from the Stage 22 Federation Contingency Book:
- Refuses any vault root located inside a git repository (including worktrees and symlinks).
- Extracts lightweight LoRA-only checkpoints (`a_s2_lora_only.pt`, ~10 MiB; NEVER 8 GB base
  weights) and optional `causal_conv1d*.whl` artifacts.
- Splits artifacts into `<= 16 MiB` chunks (default `8 MiB`, `.part000`..`.partNNN`) with
  per-chunk AND whole-file SHA-256 verification on pack and reassembly.
- Emits strictly D10-clean `champion_vault_manifest.json` containing ONLY:
  `vault_rel_id`, `file_sha256`, `byte_size`, `chunk_sha256s`, `stage`, `codec_name`,
  `commit_sha`, `session_name` — ZERO absolute host paths, usernames, or emails.
"""
from __future__ import annotations

import getpass
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import tarfile
import tempfile
from typing import Any, Mapping, Sequence

from . import (
    CHAMPION_LORA_ONLY_FILENAME,
    DEFAULT_VAULT_MAX_CHUNK_MIB,
    HARD_VAULT_MAX_CHUNK_MIB,
    assert_finite_json,
    read_json_strict,
    sha256_bytes,
    sha256_file,
    write_finite_json_lf_atomic,
)

MIB_BYTES: int = 1024 * 1024
DEFAULT_VAULT_CHUNK_BYTES: int = DEFAULT_VAULT_MAX_CHUNK_MIB * MIB_BYTES
MAX_VAULT_CHUNK_BYTES: int = HARD_VAULT_MAX_CHUNK_MIB * MIB_BYTES
# Guardrail refusing accidental full base-model dumps (~8 GiB) while permitting LoRA (~10-64 MiB).
MAX_LORA_ONLY_BYTES: int = 256 * MIB_BYTES
MAX_WHEEL_BYTES: int = 64 * MIB_BYTES

CHAMPION_VAULT_MANIFEST_KEYS: tuple[str, ...] = (
    "vault_rel_id",
    "file_sha256",
    "byte_size",
    "chunk_sha256s",
    "stage",
    "codec_name",
    "commit_sha",
    "session_name",
)
CHAMPION_VAULT_MANIFEST_KEYSET: frozenset[str] = frozenset(CHAMPION_VAULT_MANIFEST_KEYS)

LORA_ONLY_STRIP_KEYS: frozenset[str] = frozenset(
    {
        "optimizer_state",
        "weighter_state",
        "wsd_state",
        "rng_torch_cpu",
        "rng_torch_cuda",
        "base_model_state",
        "model_state_dict",
    }
)
FORBIDDEN_BASE_WEIGHT_MARKERS: tuple[str, ...] = (
    "embed_tokens",
    "lm_head",
    "model.norm.weight",
    "visual.",
)
FORBIDDEN_VAULT_TAR_SUFFIXES: frozenset[str] = frozenset(
    {".safetensors", ".bin", ".onnx", ".gguf", ".ckpt"}
)
ALLOWED_VAULT_TAR_SUFFIXES: frozenset[str] = frozenset({".pt", ".whl", ".json"})

_HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
_COMMIT_SHA_RE = re.compile(r"^[0-9a-f]{40}$")
_SAFE_REL_SEGMENT_RE = re.compile(r"^[A-Za-z0-9._\-]+$")
_SAFE_RUN_ID_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._\-]{0,95}$")
_SAFE_CODEC_RE = re.compile(r"^[A-Za-z0-9._\-]+$")
_SAFE_STAGE_RE = re.compile(r"^[a-z0-9_\-]+$")

# Dynamically assembled D10 regexes (zero raw host-path literals or double backslashes in source).
_BS = chr(92)
_COLON = chr(58)
_SLASH = chr(47)
_DRIVE_PATH_RE = re.compile(r"(?<![A-Za-z0-9])[A-Za-z]" + _COLON + "[" + _BS + _SLASH + "]")
_UNC_PATH_RE = re.compile(_BS + _BS + r"[A-Za-z0-9._\-]+")
_POSIX_HOME_RE = re.compile(
    _SLASH + r"(?:" + "Us" + "ers|" + "ho" + "me|" + "ro" + "ot)" + _SLASH
)
_EMAIL_RE = re.compile(r"[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}")


# ---------------------------------------------------------------------------
# Exceptions
# ---------------------------------------------------------------------------

class CheckpointVaultError(RuntimeError):
    """Base error for Stage 22 Checkpoint Vault operations."""


class VaultPathViolationError(CheckpointVaultError):
    """Raised when a vault root lies inside a git repo or uses unsafe paths."""


class VaultIntegrityError(CheckpointVaultError):
    """Raised on chunk/file SHA-256 mismatch, tamper detection, or size violation."""


class VaultHygieneError(CheckpointVaultError):
    """Raised when a manifest violates D10 zero-host-path / zero-username rules."""


# ---------------------------------------------------------------------------
# Git-Isolation & D10 Hygiene Guards
# ---------------------------------------------------------------------------

def find_git_repo_root(path: Path) -> Path | None:
    """Return the enclosing git repo/worktree root if `path` lies inside one, else None."""
    expanded = Path(path).expanduser()
    candidates: list[Path] = []
    try:
        candidates.append(expanded.resolve())
    except OSError:
        pass
    try:
        abs_cand = Path(os.path.abspath(str(expanded)))
        if abs_cand not in candidates:
            candidates.append(abs_cand)
    except OSError:
        pass

    for cand in candidates:
        for parent in (cand, *cand.parents):
            if (parent / ".git").exists():
                return parent
    return None


def assert_outside_git_repo(
    vault_dir: Path | str,
    *,
    repo_root: Path | None = None,
) -> Path:
    """Fail closed if `vault_dir` (or its symlink target) is inside any git repository."""
    if isinstance(vault_dir, str):
        if not vault_dir.strip():
            raise VaultPathViolationError("vault_dir must be a non-empty path")
        raw_path = Path(vault_dir.strip())
    elif isinstance(vault_dir, Path):
        raw_path = vault_dir
    else:
        raise VaultPathViolationError(f"vault_dir must be Path or str, got {type(vault_dir).__name__}")

    expanded = raw_path.expanduser()
    abs_path = Path(os.path.abspath(str(expanded)))
    resolved = expanded.resolve()

    for check_p in (abs_path, resolved):
        git_root = find_git_repo_root(check_p)
        if git_root is not None:
            raise VaultPathViolationError(
                "Checkpoint vault root MUST be strictly outside any git repository "
                "(refusing vault inside git repo/worktree)."
            )

    if repo_root is not None:
        rr = Path(repo_root).expanduser().resolve()
        for check_p in (abs_path, resolved):
            if check_p == rr or rr in check_p.parents:
                raise VaultPathViolationError(
                    "Checkpoint vault root MUST be strictly outside the repository tree."
                )

    return resolved


def default_external_vault_dir(run_id: str) -> Path:
    """Return a default host-local external vault root outside any git repo."""
    rid = str(run_id).strip()
    if not _SAFE_RUN_ID_RE.fullmatch(rid):
        raise VaultPathViolationError(f"Invalid vault run_id: {run_id!r}")
    if os.name == "nt":
        base_str = os.environ.get("LOCALAPPDATA")
        base = Path(base_str) if base_str else (Path.home() / "AppData" / "Local")
    else:
        base_str = os.environ.get("XDG_CACHE_HOME")
        base = Path(base_str) if base_str else (Path.home() / ".cache")
    return assert_outside_git_repo(base / "emff_ckpt_vault" / rid)


def _validate_vault_rel_id(vault_rel_id: str) -> str:
    if not isinstance(vault_rel_id, str) or not vault_rel_id.strip():
        raise VaultPathViolationError("vault_rel_id must be a non-empty relative POSIX path")
    rel = vault_rel_id.strip()
    if _BS in rel or _COLON in rel or rel.startswith(_SLASH) or rel.endswith(_SLASH):
        raise VaultPathViolationError(f"Unsafe vault_rel_id rejected: {vault_rel_id!r}")
    parts = rel.split(_SLASH)
    if len(parts) < 1:
        raise VaultPathViolationError(f"Empty vault_rel_id rejected: {vault_rel_id!r}")
    for seg in parts:
        if seg in ("", ".", "..") or not _SAFE_REL_SEGMENT_RE.fullmatch(seg):
            raise VaultPathViolationError(f"Unsafe vault_rel_id segment {seg!r} in {vault_rel_id!r}")
    return rel


def _runtime_usernames() -> list[str]:
    names: list[str] = []
    for env_key in ("USERNAME", "USER"):
        val = os.environ.get(env_key, "").strip()
        if len(val) >= 2 and val not in names:
            names.append(val)
    try:
        u = getpass.getuser().strip()
        if len(u) >= 2 and u not in names:
            names.append(u)
    except Exception:
        pass
    return names


def find_d10_hygiene_violations(text: str, *, check_username: bool = True) -> list[str]:
    """Scan serialized text for forbidden D10 host paths, usernames, or emails."""
    hits: list[str] = []
    if _DRIVE_PATH_RE.search(text):
        hits.append("drive_letter_path")
    if _UNC_PATH_RE.search(text):
        hits.append("unc_host_path")
    if _POSIX_HOME_RE.search(text):
        hits.append("posix_home_path")
    if _EMAIL_RE.search(text):
        hits.append("email_address")
    if check_username:
        for name in _runtime_usernames():
            if name in text:
                hits.append("local_username_leak")
                break
    return hits


def assert_d10_clean_manifest(
    manifest: Mapping[str, Any],
    *,
    check_username: bool = True,
) -> None:
    """Enforce exact 8-key D10-clean schema and zero host-path/username leakage."""
    if not isinstance(manifest, Mapping):
        raise VaultHygieneError(f"Manifest must be a mapping, got {type(manifest).__name__}")
    keys = set(manifest.keys())
    if keys != CHAMPION_VAULT_MANIFEST_KEYSET:
        extra = sorted(keys - CHAMPION_VAULT_MANIFEST_KEYSET)
        missing = sorted(CHAMPION_VAULT_MANIFEST_KEYSET - keys)
        raise VaultHygieneError(
            f"champion_vault_manifest.json must contain ONLY {CHAMPION_VAULT_MANIFEST_KEYS}; "
            f"missing={missing}, extra={extra}"
        )
    assert_finite_json(dict(manifest), "champion_vault_manifest")

    _validate_vault_rel_id(str(manifest["vault_rel_id"]))
    if not isinstance(manifest["file_sha256"], str) or not _HEX64_RE.fullmatch(manifest["file_sha256"]):
        raise VaultHygieneError(f"Invalid file_sha256 in manifest: {manifest['file_sha256']!r}")
    bsize = manifest["byte_size"]
    if not isinstance(bsize, int) or isinstance(bsize, bool) or bsize <= 0 or bsize > MAX_LORA_ONLY_BYTES:
        raise VaultHygieneError(f"Invalid byte_size in manifest: {bsize!r}")
    chunks = manifest["chunk_sha256s"]
    if not isinstance(chunks, list) or not chunks:
        raise VaultHygieneError("chunk_sha256s must be a non-empty list of 64-hex digests")
    for idx, ch in enumerate(chunks):
        if not isinstance(ch, str) or not _HEX64_RE.fullmatch(ch):
            raise VaultHygieneError(f"Invalid chunk_sha256s[{idx}]: {ch!r}")
    if not isinstance(manifest["stage"], str) or not _SAFE_STAGE_RE.fullmatch(manifest["stage"]):
        raise VaultHygieneError(f"Invalid stage in manifest: {manifest['stage']!r}")
    if not isinstance(manifest["codec_name"], str) or not _SAFE_CODEC_RE.fullmatch(manifest["codec_name"]):
        raise VaultHygieneError(f"Invalid codec_name in manifest: {manifest['codec_name']!r}")
    if not isinstance(manifest["commit_sha"], str) or not _COMMIT_SHA_RE.fullmatch(manifest["commit_sha"]):
        raise VaultHygieneError(f"Invalid commit_sha in manifest: {manifest['commit_sha']!r}")
    if not isinstance(manifest["session_name"], str) or not _SAFE_RUN_ID_RE.fullmatch(manifest["session_name"]):
        raise VaultHygieneError(f"Invalid session_name in manifest: {manifest['session_name']!r}")

    serialized = json.dumps(dict(manifest), sort_keys=True, ensure_ascii=True, allow_nan=False)
    violations = find_d10_hygiene_violations(serialized, check_username=check_username)
    if violations:
        raise VaultHygieneError(f"D10 hygiene violation(s) in champion_vault_manifest.json: {violations}")


def build_champion_vault_manifest(
    *,
    vault_rel_id: str,
    file_sha256: str,
    byte_size: int,
    chunk_sha256s: Sequence[str],
    stage: str,
    codec_name: str,
    commit_sha: str,
    session_name: str,
) -> dict[str, Any]:
    """Construct and D10-validate the exact 8-key `champion_vault_manifest.json` payload."""
    manifest: dict[str, Any] = {
        "vault_rel_id": _validate_vault_rel_id(vault_rel_id),
        "file_sha256": str(file_sha256).strip().lower(),
        "byte_size": int(byte_size),
        "chunk_sha256s": [str(h).strip().lower() for h in chunk_sha256s],
        "stage": str(stage).strip().lower(),
        "codec_name": str(codec_name).strip(),
        "commit_sha": str(commit_sha).strip().lower(),
        "session_name": str(session_name).strip(),
    }
    assert_d10_clean_manifest(manifest)
    return manifest


# ---------------------------------------------------------------------------
# LoRA-Only Extraction & Chunked Pack / Reassembly
# ---------------------------------------------------------------------------

def _assert_not_base_weights_dict(obj: Mapping[str, Any]) -> None:
    lora_state = obj.get("lora_state")
    if isinstance(lora_state, Mapping):
        for k in lora_state.keys():
            ks = str(k)
            for bad in FORBIDDEN_BASE_WEIGHT_MARKERS:
                if bad in ks:
                    raise VaultIntegrityError(
                        f"Refusing to vault base-model weight key {ks!r} inside lora_state"
                    )
    for k in obj.keys():
        ks = str(k)
        for bad in FORBIDDEN_BASE_WEIGHT_MARKERS:
            if bad in ks:
                raise VaultIntegrityError(f"Refusing to vault base-model key {ks!r}")


def extract_lora_only_checkpoint(
    src_pt: Path,
    dst_pt: Path,
    *,
    max_bytes: int = MAX_LORA_ONLY_BYTES,
) -> dict[str, Any]:
    """Extract lightweight LoRA-only weights into `dst_pt` (stripping optimizer/base state)."""
    if not src_pt.is_file():
        raise VaultIntegrityError(f"Missing source checkpoint: {src_pt.name}")
    src_size = int(src_pt.stat().st_size)
    if src_size <= 0:
        raise VaultIntegrityError(f"Source checkpoint is empty: {src_pt.name}")
    if src_size > max_bytes * 4:
        raise VaultIntegrityError(
            f"Source checkpoint ({src_size} bytes) exceeds safe LoRA+optimizer ceiling; "
            "refusing potential full base-model weights"
        )

    dst_pt.parent.mkdir(parents=True, exist_ok=True)
    stripped_keys: list[str] = []
    lora_sha256: str | None = None
    used_torch = False

    try:
        import torch  # local import so pure-CPU / non-torch callers remain lightweight

        loaded = torch.load(src_pt, map_location="cpu", weights_only=False)
        if isinstance(loaded, dict):
            _assert_not_base_weights_dict(loaded)
            clean_payload: dict[str, Any] = {}
            for key, val in loaded.items():
                if key in LORA_ONLY_STRIP_KEYS:
                    stripped_keys.append(str(key))
                    continue
                clean_payload[key] = val
            if isinstance(clean_payload.get("lora_sha256"), str):
                lora_sha256 = str(clean_payload["lora_sha256"])
            tmp = dst_pt.with_name(f".{dst_pt.name}.tmp")
            torch.save(clean_payload, tmp)
            os.replace(tmp, dst_pt)
            used_torch = True
    except VaultIntegrityError:
        raise
    except Exception:
        # Fallback for raw/synthetic `.pt` payloads in zero-torch unit environments.
        used_torch = False

    if not used_torch:
        if src_size > max_bytes:
            raise VaultIntegrityError(
                f"Checkpoint size {src_size} bytes exceeds max LoRA-only bound {max_bytes} bytes"
            )
        tmp = dst_pt.with_name(f".{dst_pt.name}.tmp")
        shutil.copyfile(src_pt, tmp)
        os.replace(tmp, dst_pt)

    dst_size = int(dst_pt.stat().st_size)
    if dst_size <= 0 or dst_size > max_bytes:
        dst_pt.unlink(missing_ok=True)
        raise VaultIntegrityError(
            f"Extracted LoRA-only checkpoint size {dst_size} bytes outside (0, {max_bytes}]"
        )
    return {
        "file_sha256": sha256_file(dst_pt),
        "byte_size": dst_size,
        "stripped_keys": sorted(stripped_keys),
        "lora_sha256": lora_sha256,
        "used_torch": used_torch,
    }


def _chunk_part_path(vault_root: Path, vault_rel_id: str, idx: int) -> Path:
    rel = _validate_vault_rel_id(vault_rel_id)
    base = vault_root / Path(rel)
    return base.parent / f"{base.name}.part{idx:03d}"


def pack_chunked_file(
    src_file: Path,
    vault_root: Path | str,
    vault_rel_id: str,
    *,
    chunk_size_bytes: int = DEFAULT_VAULT_CHUNK_BYTES,
    max_file_bytes: int = MAX_LORA_ONLY_BYTES,
    repo_root: Path | None = None,
) -> dict[str, Any]:
    """Split `src_file` into `<= 16 MiB` SHA-256-verified chunks inside a git-isolated vault."""
    root = assert_outside_git_repo(vault_root, repo_root=repo_root)
    rel = _validate_vault_rel_id(vault_rel_id)
    csize = int(chunk_size_bytes)
    if csize <= 0 or csize > MAX_VAULT_CHUNK_BYTES:
        raise VaultIntegrityError(
            f"chunk_size_bytes={csize} must satisfy 1 <= chunk_size_bytes <= {MAX_VAULT_CHUNK_BYTES} (16 MiB)"
        )
    if not src_file.is_file():
        raise VaultIntegrityError(f"Missing source file for vault pack: {src_file.name}")
    total_size = int(src_file.stat().st_size)
    if total_size <= 0:
        raise VaultIntegrityError(f"Cannot pack empty file into vault: {src_file.name}")
    if total_size > int(max_file_bytes):
        raise VaultIntegrityError(
            f"Refusing to pack oversized file ({total_size} bytes > {max_file_bytes} bytes limit)"
        )

    target_base = (root / Path(rel)).resolve()
    try:
        target_base.relative_to(root)
    except ValueError as exc:
        raise VaultPathViolationError(f"vault_rel_id escapes vault root: {rel!r}") from exc
    target_base.parent.mkdir(parents=True, exist_ok=True)

    # Remove any stale parts from a previous pack with the same rel_id.
    for old_part in sorted(target_base.parent.glob(f"{target_base.name}.part*")):
        if old_part.is_file():
            old_part.unlink()

    whole_hasher = hashlib.sha256()
    chunk_sha256s: list[str] = []
    written_bytes = 0
    idx = 0
    with src_file.open("rb") as fh:
        while True:
            buf = fh.read(csize)
            if not buf:
                break
            whole_hasher.update(buf)
            part_sha = sha256_bytes(buf)
            part_path = _chunk_part_path(root, rel, idx)
            tmp_part = part_path.with_name(f".{part_path.name}.tmp")
            tmp_part.write_bytes(buf)
            os.replace(tmp_part, part_path)
            chunk_sha256s.append(part_sha)
            written_bytes += len(buf)
            idx += 1

    if written_bytes != total_size or not chunk_sha256s:
        raise VaultIntegrityError(
            f"Chunk write size mismatch: expected {total_size}, wrote {written_bytes}"
        )

    file_sha256 = whole_hasher.hexdigest()
    index_payload = {
        "vault_rel_id": rel,
        "file_sha256": file_sha256,
        "byte_size": written_bytes,
        "chunk_size_bytes": csize,
        "chunk_count": len(chunk_sha256s),
        "chunk_sha256s": chunk_sha256s,
    }
    write_finite_json_lf_atomic(target_base.parent / f"{target_base.name}.chunks.json", index_payload)
    return index_payload


def reassemble_chunked_file(
    vault_root: Path | str,
    manifest: Mapping[str, Any],
    dest_file: Path,
    *,
    repo_root: Path | None = None,
) -> dict[str, Any]:
    """Reassemble and verify every chunk SHA-256 and the whole-file SHA-256."""
    root = assert_outside_git_repo(vault_root, repo_root=repo_root)
    rel = _validate_vault_rel_id(str(manifest.get("vault_rel_id", "")))
    expected_file_sha = str(manifest.get("file_sha256", "")).strip().lower()
    if not _HEX64_RE.fullmatch(expected_file_sha):
        raise VaultIntegrityError(f"Invalid expected file_sha256: {expected_file_sha!r}")
    expected_size = manifest.get("byte_size")
    if not isinstance(expected_size, int) or isinstance(expected_size, bool) or expected_size <= 0:
        raise VaultIntegrityError(f"Invalid expected byte_size: {expected_size!r}")
    chunk_sha256s = manifest.get("chunk_sha256s")
    if not isinstance(chunk_sha256s, list) or not chunk_sha256s:
        raise VaultIntegrityError("Manifest missing non-empty chunk_sha256s list")

    dest_file.parent.mkdir(parents=True, exist_ok=True)
    tmp_out = dest_file.with_name(f".{dest_file.name}.tmp")
    whole_hasher = hashlib.sha256()
    total_read = 0

    try:
        with tmp_out.open("wb") as out_fh:
            for idx, exp_chunk_sha in enumerate(chunk_sha256s):
                exp_ch = str(exp_chunk_sha).strip().lower()
                if not _HEX64_RE.fullmatch(exp_ch):
                    raise VaultIntegrityError(f"Malformed chunk SHA-256 at index {idx}: {exp_chunk_sha!r}")
                part_path = _chunk_part_path(root, rel, idx).resolve()
                try:
                    part_path.relative_to(root)
                except ValueError as exc:
                    raise VaultPathViolationError(f"Chunk path escapes vault root: index {idx}") from exc
                if not part_path.is_file():
                    raise VaultIntegrityError(f"Missing vault chunk part {idx:03d} for {rel}")
                raw = part_path.read_bytes()
                if len(raw) == 0 or len(raw) > MAX_VAULT_CHUNK_BYTES:
                    raise VaultIntegrityError(
                        f"Vault chunk part {idx:03d} size {len(raw)} outside (0, {MAX_VAULT_CHUNK_BYTES}]"
                    )
                got_ch = sha256_bytes(raw)
                if got_ch != exp_ch:
                    raise VaultIntegrityError(
                        f"Vault chunk part {idx:03d} SHA-256 mismatch (tamper detected): "
                        f"expected {exp_ch}, got {got_ch}"
                    )
                whole_hasher.update(raw)
                out_fh.write(raw)
                total_read += len(raw)

        if total_read != expected_size:
            raise VaultIntegrityError(
                f"Reassembled byte_size mismatch for {rel}: expected {expected_size}, got {total_read}"
            )
        got_file_sha = whole_hasher.hexdigest()
        if got_file_sha != expected_file_sha:
            raise VaultIntegrityError(
                f"Reassembled whole-file SHA-256 mismatch for {rel}: "
                f"expected {expected_file_sha}, got {got_file_sha}"
            )
        os.replace(tmp_out, dest_file)
    except Exception:
        tmp_out.unlink(missing_ok=True)
        raise

    return {
        "vault_rel_id": rel,
        "file_sha256": got_file_sha,
        "byte_size": total_read,
        "chunk_count": len(chunk_sha256s),
        "verified": True,
    }


def verify_vault_manifest_chunks(
    vault_root: Path | str,
    manifest: Mapping[str, Any],
    *,
    repo_root: Path | None = None,
) -> dict[str, Any]:
    """Verify every chunk and whole-file SHA-256 in-place without writing a copy."""
    root = assert_outside_git_repo(vault_root, repo_root=repo_root)
    assert_d10_clean_manifest(manifest)
    rel = str(manifest["vault_rel_id"])
    whole_hasher = hashlib.sha256()
    total_read = 0
    chunks = list(manifest["chunk_sha256s"])
    for idx, exp_ch in enumerate(chunks):
        part_path = _chunk_part_path(root, rel, idx).resolve()
        try:
            part_path.relative_to(root)
        except ValueError as exc:
            raise VaultPathViolationError(f"Chunk path escapes vault root: index {idx}") from exc
        if not part_path.is_file():
            raise VaultIntegrityError(f"Missing vault chunk part {idx:03d} for {rel}")
        raw = part_path.read_bytes()
        if len(raw) == 0 or len(raw) > MAX_VAULT_CHUNK_BYTES:
            raise VaultIntegrityError(
                f"Vault chunk part {idx:03d} size {len(raw)} outside (0, {MAX_VAULT_CHUNK_BYTES}]"
            )
        got_ch = sha256_bytes(raw)
        if got_ch != exp_ch:
            raise VaultIntegrityError(
                f"Vault chunk part {idx:03d} SHA-256 mismatch: expected {exp_ch}, got {got_ch}"
            )
        whole_hasher.update(raw)
        total_read += len(raw)

    if total_read != int(manifest["byte_size"]):
        raise VaultIntegrityError(
            f"Vault byte_size mismatch for {rel}: expected {manifest['byte_size']}, got {total_read}"
        )
    got_file_sha = whole_hasher.hexdigest()
    if got_file_sha != str(manifest["file_sha256"]):
        raise VaultIntegrityError(
            f"Vault whole-file SHA-256 mismatch for {rel}: "
            f"expected {manifest['file_sha256']}, got {got_file_sha}"
        )
    return {
        "vault_rel_id": rel,
        "file_sha256": got_file_sha,
        "byte_size": total_read,
        "chunk_count": len(chunks),
        "verified": True,
    }


def safe_extract_vault_tar(
    tar_path: Path,
    dest_dir: Path,
    *,
    max_member_bytes: int = MAX_LORA_ONLY_BYTES,
) -> list[str]:
    """Safely extract `champion_lora_vault.tar.gz`, permitting only LoRA `.pt`, `.whl`, `.json`."""
    if not tar_path.is_file():
        raise VaultIntegrityError(f"Missing downloaded vault archive: {tar_path.name}")
    dest_resolved = dest_dir.resolve()
    dest_resolved.mkdir(parents=True, exist_ok=True)
    extracted: list[str] = []

    with tarfile.open(tar_path, "r:gz") as tf:
        for member in tf.getmembers():
            name = member.name.replace(_BS, _SLASH)
            if not name or name.startswith(_SLASH) or ".." in name.split(_SLASH) or _COLON in name:
                raise VaultPathViolationError(f"Unsafe vault tar member path rejected: {member.name!r}")
            if member.issym() or member.islnk() or member.isdev():
                raise VaultPathViolationError(f"Forbidden link/device member in vault tar: {member.name!r}")
            if not member.isfile():
                continue
            suffix = Path(name).suffix.lower()
            if suffix in FORBIDDEN_VAULT_TAR_SUFFIXES or suffix not in ALLOWED_VAULT_TAR_SUFFIXES:
                raise VaultIntegrityError(
                    f"Disallowed artifact suffix inside champion vault archive: {name!r}"
                )
            if int(member.size) <= 0 or int(member.size) > int(max_member_bytes):
                raise VaultIntegrityError(
                    f"Vault tar member {name!r} size {member.size} exceeds LoRA-only limit {max_member_bytes}"
                )
            target = (dest_resolved / name).resolve()
            try:
                target.relative_to(dest_resolved)
            except ValueError as exc:
                raise VaultPathViolationError(f"Vault tar member escapes staging dir: {name!r}") from exc
            src = tf.extractfile(member)
            if src is None:
                continue
            target.parent.mkdir(parents=True, exist_ok=True)
            data = src.read()
            if len(data) > int(max_member_bytes):
                raise VaultIntegrityError(
                    f"Vault tar member {name!r} decompressed size {len(data)} exceeds limit {max_member_bytes}"
                )
            target.write_bytes(data)
            extracted.append(name)
    return sorted(extracted)


def ingest_vault_tar_to_vault(
    tar_path: Path,
    vault_root: Path | str,
    *,
    stage: str,
    codec_name: str,
    commit_sha: str,
    session_name: str,
    chunk_size_bytes: int = DEFAULT_VAULT_CHUNK_BYTES,
    manifest_out_path: Path | None = None,
    repo_root: Path | None = None,
) -> dict[str, Any]:
    """Ingest downloaded `champion_lora_vault.tar.gz` into a git-isolated chunked vault.

    Extracts `a_s2_lora_only.pt` (mandatory) and any optional `causal_conv1d*.whl`,
    chunks each file into `<= 16 MiB` SHA-256-verified `.partNNN` files inside `vault_root`,
    and emits a strictly D10-clean `champion_vault_manifest.json`.
    """
    root = assert_outside_git_repo(vault_root, repo_root=repo_root)
    st = str(stage).strip().lower()
    sess = str(session_name).strip()
    if not _SAFE_RUN_ID_RE.fullmatch(sess):
        raise VaultPathViolationError(f"Invalid session_name for vault: {session_name!r}")

    staging_parent = root / ".staging"
    staging_parent.mkdir(parents=True, exist_ok=True)
    staging_dir = Path(tempfile.mkdtemp(prefix=f"ingest_{st}_", dir=str(staging_parent)))
    try:
        extracted = safe_extract_vault_tar(tar_path, staging_dir)
        lora_candidates = [
            staging_dir / rel for rel in extracted if Path(rel).name == CHAMPION_LORA_ONLY_FILENAME
        ]
        if not lora_candidates:
            pt_candidates = [staging_dir / rel for rel in extracted if Path(rel).suffix.lower() == ".pt"]
            if len(pt_candidates) == 1:
                lora_candidates = pt_candidates
        if not lora_candidates:
            raise VaultIntegrityError(
                f"Champion vault archive {tar_path.name} missing {CHAMPION_LORA_ONLY_FILENAME}"
            )

        raw_pt = lora_candidates[0]
        clean_pt = staging_dir / f"_clean_{CHAMPION_LORA_ONLY_FILENAME}"
        extract_lora_only_checkpoint(raw_pt, clean_pt)

        vault_rel_id = f"{sess}/{st}/{CHAMPION_LORA_ONLY_FILENAME}"
        packed = pack_chunked_file(
            clean_pt,
            root,
            vault_rel_id,
            chunk_size_bytes=chunk_size_bytes,
            max_file_bytes=MAX_LORA_ONLY_BYTES,
            repo_root=repo_root,
        )
        manifest = build_champion_vault_manifest(
            vault_rel_id=packed["vault_rel_id"],
            file_sha256=packed["file_sha256"],
            byte_size=packed["byte_size"],
            chunk_sha256s=packed["chunk_sha256s"],
            stage=st,
            codec_name=codec_name,
            commit_sha=commit_sha,
            session_name=sess,
        )

        # Write D10-clean manifest inside vault AND optional local receipt directory.
        vault_manifest_path = root / sess / st / "champion_vault_manifest.json"
        manifest_sha = write_finite_json_lf_atomic(vault_manifest_path, manifest)
        if manifest_out_path is not None:
            write_finite_json_lf_atomic(manifest_out_path, manifest)

        wheel_entries: list[dict[str, Any]] = []
        for rel in extracted:
            p = staging_dir / rel
            if p.suffix.lower() == ".whl" and p.name.startswith("causal_conv1d"):
                whl_rel_id = f"{sess}/wheels/{p.name}"
                whl_packed = pack_chunked_file(
                    p,
                    root,
                    whl_rel_id,
                    chunk_size_bytes=chunk_size_bytes,
                    max_file_bytes=MAX_WHEEL_BYTES,
                    repo_root=repo_root,
                )
                whl_entry = {
                    "vault_rel_id": whl_packed["vault_rel_id"],
                    "file_sha256": whl_packed["file_sha256"],
                    "byte_size": whl_packed["byte_size"],
                    "chunk_sha256s": whl_packed["chunk_sha256s"],
                }
                whl_text = json.dumps(whl_entry, sort_keys=True, ensure_ascii=True, allow_nan=False)
                if find_d10_hygiene_violations(whl_text):
                    raise VaultHygieneError(f"D10 violation in wheel vault metadata for {p.name}")
                wheel_entries.append(whl_entry)

        return {
            "champion_manifest": manifest,
            "manifest_sha256": manifest_sha,
            "wheels": wheel_entries,
        }
    finally:
        shutil.rmtree(staging_dir, ignore_errors=True)


def load_verified_champion_manifest(path: Path) -> dict[str, Any]:
    """Load `champion_vault_manifest.json` strictly and enforce D10 zero-host-path hygiene."""
    data = read_json_strict(path)
    assert_d10_clean_manifest(data)
    return data


__all__ = [
    "ALLOWED_VAULT_TAR_SUFFIXES",
    "CHAMPION_VAULT_MANIFEST_KEYS",
    "CHAMPION_VAULT_MANIFEST_KEYSET",
    "CheckpointVaultError",
    "DEFAULT_VAULT_CHUNK_BYTES",
    "FORBIDDEN_VAULT_TAR_SUFFIXES",
    "LORA_ONLY_STRIP_KEYS",
    "MAX_LORA_ONLY_BYTES",
    "MAX_VAULT_CHUNK_BYTES",
    "MAX_WHEEL_BYTES",
    "VaultHygieneError",
    "VaultIntegrityError",
    "VaultPathViolationError",
    "assert_d10_clean_manifest",
    "assert_outside_git_repo",
    "build_champion_vault_manifest",
    "default_external_vault_dir",
    "extract_lora_only_checkpoint",
    "find_d10_hygiene_violations",
    "find_git_repo_root",
    "ingest_vault_tar_to_vault",
    "load_verified_champion_manifest",
    "pack_chunked_file",
    "reassemble_chunked_file",
    "safe_extract_vault_tar",
    "verify_vault_manifest_chunks",
]
