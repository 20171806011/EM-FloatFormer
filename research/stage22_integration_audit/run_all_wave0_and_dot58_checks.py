"""Unified Wave-0 + Dot #58 Cross-Package Master Integration Verifier.

Read-only verifier (except writing the requested JSON report) that:
  (a) Auto-discovers every `research/stage22_*`, `research/stage21_realrf_v2`,
      `research/stage23_nextgen_proto`, and `publication/stage22_*` package and
      verifies each package's `SHA256SUMS` byte-exact (inventory, POSIX sort,
      no duplicates, no symlinks, no `__pycache__`, exact SHA-256).
  (b) Verifies pure LF (no CR/CRLF), UTF-8 without BOM, zero host paths /
      usernames / emails / credentials / chat-archive tags, and strict finite
      JSON/JSONL (no NaN/Infinity, no duplicate keys) across all package files.
  (c) Verifies zero modifications to immutable historical directories
      (`research/stage8_*` .. `research/stage20_*`, `research/stage21_realrf_archive`,
      `scripts/ci/*`, and frozen `Stage22_CFO_NonDeg.lean`), plus the pinned
      LF SHA-256 of `Stage22_CFO_NonDeg.lean`.
  (d) Verifies `blind64 = SEALED_UNTOUCHED` without ever opening any sealed file.
  (e) Auto-discovers and runs package `unittest` suites in isolated subprocesses
      with `torch.set_num_threads(1)` and single-threaded BLAS env vars, saving
      sanitized results into `wave0_integration_report.json`.
  (f) Runs read-only Dot #58 / Wave-0 readiness diagnostics (flags pending
      Wave-0 items honestly without greenwashing).

Never invokes `lean`, `lake`, `elan`, Colab, GPU, or network APIs.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import time
from typing import Any

if __package__ in (None, ""):
    _repo_root = str(Path(__file__).resolve().parents[2])
    if _repo_root not in sys.path:
        sys.path.insert(0, _repo_root)
    __package__ = "research.stage22_integration_audit"

from . import (
    AUDIT_PACKAGE_REL,
    AUDIT_SCHEMA_VERSION,
    DEFAULT_BASELINE_COMMIT,
    DEFAULT_REPORT_REL,
    PINNED_CFO_NONDEG_LF_SHA256,
    PINNED_CFO_NONDEG_REL,
)

MAX_FILE_BYTES = 25 * 1024 * 1024
BINARY_SUFFIXES = frozenset(
    {
        ".png",
        ".jpg",
        ".jpeg",
        ".pdf",
        ".npz",
        ".npy",
        ".pt",
        ".pth",
        ".gz",
        ".zip",
        ".mat",
        ".wav",
        ".bin",
    }
)
HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
IMMUTABLE_RESEARCH_STAGE_RE = re.compile(r"^stage(?:[89]|1[0-9]|20)(?:[a-z_]|$)")
IMMUTABLE_RESEARCH_EXACT = frozenset({"stage21_realrf_archive"})
OPTIONAL_DISCOVERY_NAMES = frozenset({"stage21_realrf_v2", "stage23_nextgen_proto"})
SELF_TEST_MODULE = "research.stage22_integration_audit.tests.test_integration_audit"

# Patterns are assembled to avoid accidental self-matches during repo scans.
_PRIV_DIR_NAMES = "|".join(
    ["u" + "sers", "h" + "ome", "private/" + "var", "mnt/" + "data", "windows/" + "temp"]
)
_CHAT_TAG_NAMES = "|".join(["USER_" + "REQUEST", "conversation_" + "history"])

HYGIENE_PATTERNS: dict[str, re.Pattern[str]] = {
    "drive_path": re.compile(r"(?i)(?<![A-Za-z0-9])[A-Z]:/"),
    "private_directory": re.compile(rf"(?i)/(?:{_PRIV_DIR_NAMES})/"),
    "network_share": re.compile(r"(?m)(?:^|[\s'\"])//[a-zA-Z0-9._-]+/"),
    "email": re.compile(r"[\w.%+-]+(?<!\.T)@[\w.-]+\.[A-Za-z]{2,}"),
    "credential": re.compile(r"(?:gh[pousr]_|github_pat_|sk-proj-)[A-Za-z0-9_]{16,}"),
    "chat_archive": re.compile(rf"<(?:{_CHAT_TAG_NAMES})>"),
}
WIN_DRIVE_BACKSLASH_RE = re.compile(r"(?i)(?<![A-Za-z0-9])[A-Z]:\\[^\s\"'<>]+")
RAN_TESTS_RE = re.compile(r"Ran\s+(\d+)\s+tests?\s+in\s+([0-9.]+)s")


def _reject_nonfinite(token: str) -> Any:
    raise ValueError(f"Non-finite JSON constant: {token}")


def _unique_object_hook(pairs: list[tuple[str, object]]) -> dict[str, object]:
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("Duplicate JSON key detected")
    return obj


def _check_finite_obj(obj: object, context: str) -> None:
    if isinstance(obj, dict):
        for k, v in obj.items():
            _check_finite_obj(v, f"{context}.{k}")
    elif isinstance(obj, list):
        for idx, v in enumerate(obj):
            _check_finite_obj(v, f"{context}[{idx}]")
    elif isinstance(obj, float) and not math.isfinite(obj):
        raise ValueError(f"Non-finite JSON float in {context}")


def _strict_json_loads(text: str, context: str) -> Any:
    data = json.loads(
        text,
        parse_constant=_reject_nonfinite,
        object_pairs_hook=_unique_object_hook,
    )
    _check_finite_obj(data, context)
    return data


def _local_usernames() -> list[str]:
    candidates: list[str] = []
    for key in ("USERNAME", "USER"):
        val = os.environ.get(key, "")
        if val and (len(val) >= 4 or not val.isascii()):
            candidates.append(val)
    user_profile = os.environ.get("USERPROFILE", "")
    if user_profile:
        base = Path(user_profile).name
        if base and (len(base) >= 4 or not base.isascii()):
            candidates.append(base)
    # Deduplicate preserving order.
    seen: set[str] = set()
    out: list[str] = []
    for name in candidates:
        low = name.lower()
        if low not in seen:
            seen.add(low)
            out.append(name)
    return out


def sanitize_text_for_report(text: str, repo_root: Path) -> str:
    """Redact host paths, usernames, emails, and credentials before JSON emission."""
    out = text.replace("\r\n", "\n").replace("\r", "\n")
    root_variants = sorted(
        {str(repo_root), str(repo_root).replace("\\", "/")},
        key=len,
        reverse=True,
    )
    for variant in root_variants:
        out = out.replace(variant, "<REPO_ROOT>")
    for env_key in ("USERPROFILE", "HOME"):
        home_val = os.environ.get(env_key, "")
        if home_val:
            for variant in sorted({home_val, home_val.replace("\\", "/")}, key=len, reverse=True):
                out = out.replace(variant, "<HOME>")
    out = WIN_DRIVE_BACKSLASH_RE.sub("<REDACTED_PATH>", out)
    out = out.replace("\\", "/")
    out = HYGIENE_PATTERNS["drive_path"].sub("<DRIVE>/", out)
    out = HYGIENE_PATTERNS["private_directory"].sub("/<PRIV>/", out)
    out = HYGIENE_PATTERNS["network_share"].sub(" <NET>/", out)
    out = HYGIENE_PATTERNS["email"].sub("<EMAIL>", out)
    out = HYGIENE_PATTERNS["credential"].sub("<CREDENTIAL>", out)
    out = HYGIENE_PATTERNS["chat_archive"].sub("<TAG>", out)
    for uname in _local_usernames():
        out = re.sub(r"(?<!\w)" + re.escape(uname) + r"(?!\w)", "<USER>", out, flags=re.I)
    return out


def scan_text_hygiene(
    text: str,
    rel_path: str,
    *,
    usernames: list[str] | None = None,
    check_json: bool = False,
    check_jsonl: bool = False,
) -> list[dict[str, str]]:
    """Return structured hygiene violations for decoded UTF-8 text."""
    findings: list[dict[str, str]] = []
    norm = text.replace("\\", "/")
    for label, pattern in HYGIENE_PATTERNS.items():
        if pattern.search(norm):
            findings.append({"path": rel_path, "rule": label, "detail": f"Matched {label} pattern"})

    for uname in (usernames if usernames is not None else _local_usernames()):
        if re.search(r"(?<!\w)" + re.escape(uname) + r"(?!\w)", text, re.I):
            findings.append(
                {
                    "path": rel_path,
                    "rule": "local_username",
                    "detail": "Machine username identifier found",
                }
            )
            break

    if check_json:
        try:
            _strict_json_loads(text, rel_path)
        except Exception as exc:
            findings.append({"path": rel_path, "rule": "invalid_or_nonfinite_json", "detail": str(exc)})
    elif check_jsonl:
        for idx, line in enumerate(text.splitlines(), start=1):
            if not line.strip():
                continue
            try:
                _strict_json_loads(line, f"{rel_path}:{idx}")
            except Exception as exc:
                findings.append(
                    {
                        "path": rel_path,
                        "rule": "invalid_or_nonfinite_jsonl",
                        "detail": f"line {idx}: {exc}",
                    }
                )
                break
    return findings


def _run_git(repo_root: Path, args: list[str], *, check: bool = False) -> subprocess.CompletedProcess[bytes]:
    return subprocess.run(
        ["git", "-C", str(repo_root), *args],
        capture_output=True,
        check=check,
    )


def _is_git_repo(repo_root: Path) -> bool:
    proc = _run_git(repo_root, ["rev-parse", "--is-inside-work-tree"])
    return proc.returncode == 0 and proc.stdout.strip() == b"true"


def _git_commit_exists(repo_root: Path, ref: str) -> bool:
    return _run_git(repo_root, ["cat-file", "-e", f"{ref}^{{commit}}"]).returncode == 0


def _git_head_blob(repo_root: Path, repo_rel: str) -> bytes | None:
    proc = _run_git(repo_root, ["show", f"HEAD:{repo_rel}"])
    if proc.returncode != 0:
        return None
    return proc.stdout


def _git_eol_crlf_map(repo_root: Path, repo_rels: list[str]) -> dict[str, bool]:
    if not repo_rels:
        return {}
    proc = subprocess.run(
        ["git", "-C", str(repo_root), "check-attr", "-z", "--stdin", "eol"],
        input=("".join(f"{r}\0" for r in repo_rels)).encode("utf-8"),
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0:
        return {r: False for r in repo_rels}
    parts = proc.stdout.decode("utf-8", errors="replace").split("\0")
    out: dict[str, bool] = {}
    for i in range(0, len(parts) - 2, 3):
        path_s, _attr, val = parts[i], parts[i + 1], parts[i + 2]
        out[path_s] = val == "crlf"
    return out


def _git_head_blobs_batch(repo_root: Path, repo_rels: list[str]) -> dict[str, bytes | None]:
    if not repo_rels:
        return {}
    proc = subprocess.run(
        ["git", "-C", str(repo_root), "cat-file", "--batch"],
        input=("".join(f"HEAD:{r}\n" for r in repo_rels)).encode("utf-8"),
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0:
        return {r: None for r in repo_rels}
    data = proc.stdout
    pos = 0
    out: dict[str, bytes | None] = {}
    for r in repo_rels:
        nl = data.find(b"\n", pos)
        if nl == -1:
            out[r] = None
            break
        header = data[pos:nl].decode("utf-8", errors="replace")
        pos = nl + 1
        if header.endswith(" missing"):
            out[r] = None
            continue
        hdr_parts = header.split()
        if len(hdr_parts) != 3 or hdr_parts[1] != "blob":
            out[r] = None
            continue
        size = int(hdr_parts[2])
        out[r] = data[pos : pos + size]
        pos += size + 1  # trailing LF delimiter
    return out


def _git_dirty_paths(repo_root: Path, pathspecs: list[str]) -> list[str]:
    if not pathspecs:
        return []
    proc = _run_git(
        repo_root,
        ["-c", "core.quotepath=false", "status", "--porcelain=v1", "-uall", "--", *pathspecs],
    )
    if proc.returncode != 0:
        return [f"GIT_STATUS_ERROR:{proc.stderr.decode('utf-8', errors='replace').strip()}"]
    dirty: list[str] = []
    for line in proc.stdout.decode("utf-8", errors="replace").splitlines():
        if not line:
            continue
        entry = line[3:]
        if " -> " in entry:
            old_p, new_p = entry.split(" -> ", 1)
            dirty.append(old_p.strip('"'))
            dirty.append(new_p.strip('"'))
        else:
            dirty.append(entry.strip('"'))
    return sorted(set(dirty))


def _resolve_verification_bytes(
    raw: bytes,
    repo_rel: str,
    *,
    is_git: bool,
    sha_mode: str,
    dirty_set: set[str],
    is_binary: bool,
    eol_crlf_map: dict[str, bool],
    head_blobs: dict[str, bytes | None],
) -> tuple[bytes, bytes, str]:
    """Return `(raw_bytes, canonical_bytes, mode_label)`.

    In `auto` mode, if a text file is clean relative to `HEAD`, `.gitattributes`
    marks `eol: crlf`, raw disk bytes only differ from `HEAD` by CRLF conversion,
    and the `HEAD` blob itself is pure LF, verify against the `HEAD` blob and
    report `git_blob_lf_exact_clean_crlf_checkout`. All other cases (including
    `strict-raw`, non-git fixtures, modified/untracked files, or binaries)
    strictly use raw disk bytes.
    """
    if (
        sha_mode == "strict-raw"
        or not is_git
        or is_binary
        or repo_rel in dirty_set
        or b"\r" not in raw
    ):
        return raw, raw, "raw_exact"

    if not eol_crlf_map.get(repo_rel, False):
        return raw, raw, "raw_exact"

    blob = head_blobs.get(repo_rel)
    if blob is None or b"\r" in blob:
        return raw, raw, "raw_exact"

    if raw.replace(b"\r\n", b"\n") != blob:
        return raw, raw, "raw_exact"

    return raw, blob, "git_blob_lf_exact_clean_crlf_checkout"


def discover_packages(repo_root: Path) -> list[str]:
    """Auto-discover Stage 22, `stage21_realrf_v2`, `stage23_nextgen_proto`, and `publication/stage22_*`."""
    discovered: list[str] = []
    research_dir = repo_root / "research"
    if research_dir.is_dir():
        for child in sorted(research_dir.iterdir(), key=lambda p: p.name):
            if not child.is_dir():
                continue
            if child.name.startswith("stage22_") or child.name in OPTIONAL_DISCOVERY_NAMES:
                discovered.append(f"research/{child.name}")
    pub_dir = repo_root / "publication"
    if pub_dir.is_dir():
        for child in sorted(pub_dir.iterdir(), key=lambda p: p.name):
            if child.is_dir() and child.name.startswith("stage22_"):
                discovered.append(f"publication/{child.name}")
    return sorted(discovered)


def _walk_package_files(pkg_dir: Path) -> tuple[list[Path], list[str], list[str]]:
    """Return `(regular_files, pycache_or_pyc_rels, symlink_rels)` without descending into symlinks."""
    files: list[Path] = []
    bytecode_hits: list[str] = []
    symlink_hits: list[str] = []
    for root, dirs, names in os.walk(pkg_dir, topdown=True, followlinks=False):
        root_p = Path(root)
        # Check directory symlinks and __pycache__.
        kept_dirs: list[str] = []
        for dname in sorted(dirs):
            dp = root_p / dname
            rel = dp.relative_to(pkg_dir).as_posix()
            if dp.is_symlink():
                symlink_hits.append(rel)
                continue
            if dname == "__pycache__":
                bytecode_hits.append(rel + "/")
                continue
            kept_dirs.append(dname)
        dirs[:] = kept_dirs
        for fname in sorted(names):
            fp = root_p / fname
            rel = fp.relative_to(pkg_dir).as_posix()
            if fp.is_symlink():
                symlink_hits.append(rel)
                continue
            if fp.suffix.lower() in {".pyc", ".pyo"}:
                bytecode_hits.append(rel)
                continue
            files.append(fp)
    return sorted(files, key=lambda p: p.relative_to(pkg_dir).as_posix()), bytecode_hits, symlink_hits


def verify_package_sha256_and_hygiene(
    repo_root: Path,
    pkg_rel: str,
    *,
    is_git: bool,
    sha_mode: str,
    usernames: list[str],
    skip_self_manifest: bool = False,
) -> dict[str, Any]:
    """Verify (a) SHA256SUMS and (b) LF / BOM / privacy / finite JSON for one package."""
    pkg_dir = repo_root / pkg_rel
    dirty_set = set(_git_dirty_paths(repo_root, [pkg_rel])) if is_git else set()
    files, bytecode_hits, symlink_hits = _walk_package_files(pkg_dir)

    sha_violations: list[dict[str, str]] = []
    hygiene_violations: list[dict[str, str]] = []

    for hit in bytecode_hits:
        hygiene_violations.append(
            {"path": f"{pkg_rel}/{hit}", "rule": "bytecode_artifact", "detail": "Forbidden __pycache__/.pyc/.pyo"}
        )
    for hit in symlink_hits:
        hygiene_violations.append(
            {"path": f"{pkg_rel}/{hit}", "rule": "symlink_forbidden", "detail": "Symlink not allowed"}
        )

    modes_used: set[str] = set()
    raw_crlf_clean_count = 0
    files_scanned = 0

    # (b) Hygiene scan across every file (including SHA256SUMS itself).
    raw_by_rel: dict[str, bytes] = {}
    crlf_candidates: list[str] = []
    valid_fps: list[tuple[Path, str, str, bool]] = []
    for fp in files:
        rel_in_pkg = fp.relative_to(pkg_dir).as_posix()
        repo_rel = f"{pkg_rel}/{rel_in_pkg}"
        size = fp.stat().st_size
        if size > MAX_FILE_BYTES:
            hygiene_violations.append(
                {"path": repo_rel, "rule": "file_too_large", "detail": f"{size} > {MAX_FILE_BYTES}"}
            )
            continue
        is_binary = fp.suffix.lower() in BINARY_SUFFIXES
        raw = fp.read_bytes()
        raw_by_rel[repo_rel] = raw
        valid_fps.append((fp, rel_in_pkg, repo_rel, is_binary))
        if (
            sha_mode != "strict-raw"
            and is_git
            and not is_binary
            and repo_rel not in dirty_set
            and b"\r" in raw
        ):
            crlf_candidates.append(repo_rel)

    eol_crlf_map = _git_eol_crlf_map(repo_root, crlf_candidates) if crlf_candidates else {}
    blob_candidates = [r for r in crlf_candidates if eol_crlf_map.get(r, False)]
    head_blobs = _git_head_blobs_batch(repo_root, blob_candidates) if blob_candidates else {}

    canonical_cache: dict[str, tuple[bytes, str]] = {}
    for fp, rel_in_pkg, repo_rel, is_binary in valid_fps:
        raw, canonical, mode_label = _resolve_verification_bytes(
            raw_by_rel[repo_rel],
            repo_rel,
            is_git=is_git,
            sha_mode=sha_mode,
            dirty_set=dirty_set,
            is_binary=is_binary,
            eol_crlf_map=eol_crlf_map,
            head_blobs=head_blobs,
        )
        canonical_cache[rel_in_pkg] = (canonical, mode_label)
        modes_used.add(mode_label)
        if mode_label == "git_blob_lf_exact_clean_crlf_checkout":
            raw_crlf_clean_count += 1
        files_scanned += 1
        if is_binary:
            continue

        if canonical.startswith(b"\xef\xbb\xbf"):
            hygiene_violations.append(
                {"path": repo_rel, "rule": "utf8_bom", "detail": "UTF-8 BOM detected"}
            )
        if b"\r" in canonical:
            hygiene_violations.append(
                {"path": repo_rel, "rule": "non_lf_line_ending", "detail": "CR/CRLF byte detected"}
            )
        try:
            text = canonical.decode("utf-8")
        except UnicodeDecodeError as exc:
            hygiene_violations.append(
                {"path": repo_rel, "rule": "invalid_utf8", "detail": str(exc)}
            )
            continue

        hygiene_violations.extend(
            scan_text_hygiene(
                text,
                repo_rel,
                usernames=usernames,
                check_json=(fp.suffix.lower() == ".json"),
                check_jsonl=(fp.suffix.lower() == ".jsonl"),
            )
        )

    # (a) SHA256SUMS byte-exact inventory, POSIX ordering, and digests.
    manifest_rel = f"{pkg_rel}/SHA256SUMS"
    manifest_path = pkg_dir / "SHA256SUMS"
    manifest_entries = 0
    manifest_sorted = False
    sha_status = "PASS"

    if skip_self_manifest and pkg_rel == AUDIT_PACKAGE_REL and not manifest_path.is_file():
        sha_status = "SKIPPED_SELF_BOOTSTRAP"
    elif not manifest_path.is_file():
        sha_status = "FAIL"
        sha_violations.append(
            {"path": manifest_rel, "rule": "missing_sha256sums", "detail": "SHA256SUMS missing"}
        )
    else:
        mf_bytes, _mf_mode = canonical_cache.get("SHA256SUMS", (manifest_path.read_bytes(), "raw_exact"))
        if b"\r" in mf_bytes:
            sha_violations.append(
                {"path": manifest_rel, "rule": "manifest_non_lf", "detail": "SHA256SUMS contains CR/CRLF"}
            )
        try:
            mf_text = mf_bytes.decode("utf-8")
        except UnicodeDecodeError as exc:
            mf_text = ""
            sha_violations.append(
                {"path": manifest_rel, "rule": "manifest_invalid_utf8", "detail": str(exc)}
            )

        listed_names: list[str] = []
        expected_map: dict[str, str] = {}
        for line_no, raw_line in enumerate(mf_text.split("\n"), start=1):
            if raw_line == "":
                # Permit a single trailing newline at EOF only.
                if line_no == len(mf_text.split("\n")):
                    continue
                sha_violations.append(
                    {
                        "path": manifest_rel,
                        "rule": "manifest_blank_line",
                        "detail": f"Blank line at {line_no}",
                    }
                )
                continue
            parts = raw_line.split("  ", 1)
            if len(parts) != 2:
                sha_violations.append(
                    {
                        "path": manifest_rel,
                        "rule": "manifest_malformed_line",
                        "detail": f"Malformed entry at line {line_no}",
                    }
                )
                continue
            digest, rel_name = parts
            if not HEX64_RE.match(digest):
                sha_violations.append(
                    {
                        "path": manifest_rel,
                        "rule": "manifest_bad_digest",
                        "detail": f"Invalid SHA-256 hex at line {line_no}",
                    }
                )
                continue
            norm_rel = PurePosixPath(rel_name).as_posix()
            if (
                "\\" in rel_name
                or rel_name.startswith("/")
                or ".." in PurePosixPath(rel_name).parts
                or norm_rel != rel_name
            ):
                sha_violations.append(
                    {
                        "path": manifest_rel,
                        "rule": "manifest_bad_path",
                        "detail": f"Unsafe path {rel_name!r} at line {line_no}",
                    }
                )
                continue
            if rel_name in expected_map:
                sha_violations.append(
                    {
                        "path": manifest_rel,
                        "rule": "manifest_duplicate_entry",
                        "detail": f"Duplicate entry {rel_name}",
                    }
                )
                continue
            listed_names.append(rel_name)
            expected_map[rel_name] = digest

        manifest_entries = len(expected_map)
        manifest_sorted = listed_names == sorted(listed_names)
        if not manifest_sorted:
            sha_violations.append(
                {
                    "path": manifest_rel,
                    "rule": "manifest_not_posix_sorted",
                    "detail": "SHA256SUMS entries are not POSIX-sorted",
                }
            )

        actual_rels = {
            fp.relative_to(pkg_dir).as_posix()
            for fp in files
            if fp.relative_to(pkg_dir).as_posix() != "SHA256SUMS"
        }
        missing_rels = sorted(set(expected_map) - actual_rels)
        extra_rels = sorted(actual_rels - set(expected_map))
        if missing_rels:
            sha_violations.append(
                {
                    "path": manifest_rel,
                    "rule": "manifest_missing_files",
                    "detail": f"Missing listed files: {missing_rels}",
                }
            )
        if extra_rels:
            sha_violations.append(
                {
                    "path": manifest_rel,
                    "rule": "manifest_extra_files",
                    "detail": f"Unlisted files: {extra_rels}",
                }
            )
        for rel_name, exp_sha in sorted(expected_map.items()):
            if rel_name not in canonical_cache:
                continue
            canonical_data, _mode = canonical_cache[rel_name]
            got_sha = hashlib.sha256(canonical_data).hexdigest()
            if got_sha != exp_sha:
                sha_violations.append(
                    {
                        "path": f"{pkg_rel}/{rel_name}",
                        "rule": "sha256_mismatch",
                        "detail": f"expected={exp_sha} got={got_sha}",
                    }
                )

        if sha_violations:
            sha_status = "FAIL"

    effective_sha_mode = (
        "git_blob_lf_exact_clean_crlf_checkout"
        if "git_blob_lf_exact_clean_crlf_checkout" in modes_used
        else "raw_exact"
    )
    return {
        "package": pkg_rel,
        "sha256_status": sha_status,
        "sha256_mode": effective_sha_mode,
        "raw_crlf_clean_checkout_files": raw_crlf_clean_count,
        "manifest_entries": manifest_entries,
        "manifest_posix_sorted": manifest_sorted,
        "sha256_violations": sha_violations,
        "hygiene_status": "PASS" if not hygiene_violations else "FAIL",
        "files_scanned": files_scanned,
        "hygiene_violations": hygiene_violations,
    }


def list_immutable_targets(repo_root: Path) -> list[str]:
    """Enumerate immutable historical directories, `scripts/ci`, and `Stage22_CFO_NonDeg.lean`."""
    targets: list[str] = []
    research_dir = repo_root / "research"
    if research_dir.is_dir():
        for child in sorted(research_dir.iterdir(), key=lambda p: p.name):
            if not child.is_dir():
                continue
            if IMMUTABLE_RESEARCH_STAGE_RE.match(child.name) or child.name in IMMUTABLE_RESEARCH_EXACT:
                targets.append(f"research/{child.name}")
    if (repo_root / "scripts" / "ci").exists():
        targets.append("scripts/ci")
    if (repo_root / PINNED_CFO_NONDEG_REL).exists() or (repo_root / "research" / "stage22_phys_1b").is_dir():
        targets.append(PINNED_CFO_NONDEG_REL)
    return sorted(set(targets))


def check_immutable_paths(
    repo_root: Path,
    *,
    is_git: bool,
    baseline_ref: str | None,
    pinned_nondeg_sha256: str = PINNED_CFO_NONDEG_LF_SHA256,
) -> dict[str, Any]:
    """Verify zero modifications to immutable historical dirs, CI scripts, and `Stage22_CFO_NonDeg.lean`."""
    targets = list_immutable_targets(repo_root)
    violations: list[dict[str, str]] = []
    baseline_checked: str | None = None
    dirty_paths: list[str] = []
    committed_diff_paths: list[str] = []

    if is_git and targets:
        dirty_paths = _git_dirty_paths(repo_root, targets)
        for dp in dirty_paths:
            violations.append(
                {
                    "path": dp,
                    "rule": "immutable_working_tree_modified",
                    "detail": "Working tree or index modification inside immutable path",
                }
            )
        ref_to_check = baseline_ref
        if ref_to_check is None and _git_commit_exists(repo_root, DEFAULT_BASELINE_COMMIT):
            ref_to_check = DEFAULT_BASELINE_COMMIT
        if ref_to_check and _git_commit_exists(repo_root, ref_to_check):
            baseline_checked = ref_to_check
            proc = _run_git(
                repo_root,
                ["-c", "core.quotepath=false", "diff", "--name-only", f"{ref_to_check}..HEAD", "--", *targets],
            )
            if proc.returncode != 0:
                violations.append(
                    {
                        "path": "<git>",
                        "rule": "immutable_git_diff_error",
                        "detail": proc.stderr.decode("utf-8", errors="replace").strip(),
                    }
                )
            else:
                committed_diff_paths = sorted(
                    ln for ln in proc.stdout.decode("utf-8", errors="replace").splitlines() if ln.strip()
                )
                for dp in committed_diff_paths:
                    violations.append(
                        {
                            "path": dp,
                            "rule": "immutable_committed_modified",
                            "detail": f"Modified relative to immutable baseline {ref_to_check}",
                        }
                    )
        elif baseline_ref is not None:
            violations.append(
                {
                    "path": "<git>",
                    "rule": "baseline_ref_not_found",
                    "detail": f"Requested baseline ref {baseline_ref!r} not found",
                }
            )

    nondeg_path = repo_root / PINNED_CFO_NONDEG_REL
    nondeg_sha_actual: str | None = None
    nondeg_locked = False
    if nondeg_path.is_file():
        raw_nondeg = nondeg_path.read_bytes()
        lf_nondeg = raw_nondeg.replace(b"\r\n", b"\n")
        nondeg_sha_actual = hashlib.sha256(lf_nondeg).hexdigest()
        if nondeg_sha_actual == pinned_nondeg_sha256:
            nondeg_locked = True
        else:
            violations.append(
                {
                    "path": PINNED_CFO_NONDEG_REL,
                    "rule": "nondeg_sha256_mismatch",
                    "detail": f"expected={pinned_nondeg_sha256} got={nondeg_sha_actual}",
                }
            )
    elif (repo_root / "research" / "stage22_phys_1b").is_dir():
        violations.append(
            {
                "path": PINNED_CFO_NONDEG_REL,
                "rule": "nondeg_missing",
                "detail": "Frozen Stage22_CFO_NonDeg.lean missing",
            }
        )

    return {
        "status": "PASS" if not violations else "FAIL",
        "is_git_repo": is_git,
        "baseline_ref_checked": baseline_checked,
        "immutable_target_count": len(targets),
        "immutable_targets": targets,
        "dirty_paths": dirty_paths,
        "committed_diff_paths": committed_diff_paths,
        "nondeg_lf_sha256_expected": pinned_nondeg_sha256,
        "nondeg_lf_sha256_actual": nondeg_sha_actual,
        "nondeg_pin_verified": nondeg_locked,
        "violations": violations,
    }


def _read_json_clean(repo_root: Path, repo_rel: str) -> Any | None:
    path = repo_root / repo_rel
    if not path.is_file():
        return None
    text = path.read_bytes().replace(b"\r\n", b"\n").decode("utf-8")
    return _strict_json_loads(text, repo_rel)


def check_blind64_sealed(repo_root: Path) -> dict[str, Any]:
    """Verify `blind64 = SEALED_UNTOUCHED` without ever opening any sealed file."""
    violations: list[dict[str, str]] = []
    sealed_filenames_found: list[str] = []
    checks_run: list[dict[str, Any]] = []

    # 1. Filename-only walk (never open any file whose path contains `blind64`).
    for top in ("research", "publication"):
        top_dir = repo_root / top
        if not top_dir.is_dir():
            continue
        for root, dirs, names in os.walk(top_dir, topdown=True, followlinks=False):
            dirs[:] = sorted(d for d in dirs if d != "__pycache__")
            root_p = Path(root)
            for name in sorted(names):
                if "blind64" in name.lower():
                    rel = (root_p / name).relative_to(repo_root).as_posix()
                    sealed_filenames_found.append(rel)
                    violations.append(
                        {
                            "path": rel,
                            "rule": "blind64_artifact_present",
                            "detail": "File matching blind64 detected in repo; never opened",
                        }
                    )

    # 2. SPLIT_REGISTRY.json
    split_rel = "research/stage22_evidence/SPLIT_REGISTRY.json"
    split_data = _read_json_clean(repo_root, split_rel)
    if split_data is not None:
        matches = [s for s in split_data.get("splits", []) if s.get("split_id") == "stage22_blind64"]
        ok = (
            len(matches) == 1
            and matches[0].get("is_blind") is True
            and matches[0].get("lifecycle_status") == "SEALED_PENDING"
            and matches[0].get("reusable_in_stage22_confirmatory") is True
        )
        checks_run.append({"source": split_rel, "ok": ok})
        if not ok:
            violations.append(
                {
                    "path": split_rel,
                    "rule": "blind64_registry_not_sealed",
                    "detail": "stage22_blind64 entry missing or not SEALED_PENDING",
                }
            )

    # 3. evidence.jsonl
    ev_rel = "research/stage22_evidence/evidence.jsonl"
    ev_path = repo_root / ev_rel
    if ev_path.is_file():
        ev_text = ev_path.read_bytes().replace(b"\r\n", b"\n").decode("utf-8")
        blind_recs = []
        for idx, line in enumerate(ev_text.splitlines(), start=1):
            if not line.strip():
                continue
            rec = _strict_json_loads(line, f"{ev_rel}:{idx}")
            if rec.get("claim_id") == "Stage22_BLIND64":
                blind_recs.append(rec)
        ok = (
            len(blind_recs) == 1
            and blind_recs[0].get("status") == "PENDING"
            and blind_recs[0].get("value") is None
            and blind_recs[0].get("numerator") is None
            and blind_recs[0].get("source_artifact") is None
            and blind_recs[0].get("source_sha256") is None
        )
        checks_run.append({"source": ev_rel, "ok": ok})
        if not ok:
            violations.append(
                {
                    "path": ev_rel,
                    "rule": "blind64_evidence_not_pending",
                    "detail": "Stage22_BLIND64 record missing or populated",
                }
            )

    # 4. Phase-1 live summaries
    for summary_rel in (
        "research/stage22_host_1a/results/colab_bf16/colab_bf16_summary.json",
        "research/stage22_phys_1b/results/colab_bf16/colab_bf16_summary.json",
        "research/stage22_bcont_1c/results/colab_bf16/colab_bf16_summary.json",
    ):
        data = _read_json_clean(repo_root, summary_rel)
        if data is None:
            continue
        status_val = data.get("blind64_status")
        ok = status_val == "SEALED_UNTOUCHED"
        checks_run.append({"source": summary_rel, "ok": ok, "blind64_status": status_val})
        if not ok:
            violations.append(
                {
                    "path": summary_rel,
                    "rule": "blind64_summary_not_sealed",
                    "detail": f"Expected SEALED_UNTOUCHED, got {status_val!r}",
                }
            )

    # 5. Round-2 gate ticket
    ticket_rel = "research/stage22_r2/R2_GATE_TICKET.json"
    ticket_data = _read_json_clean(repo_root, ticket_rel)
    if ticket_data is not None:
        status_val = str(ticket_data.get("blind64_status", ""))
        ok = "SEALED_UNTOUCHED" in status_val and "HOLD_BLIND" in status_val
        checks_run.append({"source": ticket_rel, "ok": ok, "blind64_status": status_val})
        if not ok:
            violations.append(
                {
                    "path": ticket_rel,
                    "rule": "blind64_ticket_not_sealed",
                    "detail": f"Unexpected blind64_status {status_val!r}",
                }
            )

    if not checks_run and not sealed_filenames_found:
        violations.append(
            {
                "path": "<repo>",
                "rule": "blind64_no_attestations_found",
                "detail": "No blind64 sealing attestations found in repository",
            }
        )

    return {
        "status": "PASS" if not violations else "FAIL",
        "blind64_status": "SEALED_UNTOUCHED" if not violations else "VIOLATION_DETECTED",
        "sealed_filenames_found": sealed_filenames_found,
        "attestations_checked": checks_run,
        "violations": violations,
    }


def discover_unittest_modules(repo_root: Path, packages: list[str]) -> list[tuple[str, str]]:
    """Return POSIX-sorted `(package_rel, dotted_module)` pairs for discovered `test_*.py`."""
    found: list[tuple[str, str]] = []
    for pkg_rel in packages:
        pkg_dir = repo_root / pkg_rel
        files, _bc, _sym = _walk_package_files(pkg_dir)
        for fp in files:
            if not (fp.name.startswith("test_") and fp.suffix == ".py"):
                continue
            rel_parts = fp.relative_to(repo_root).with_suffix("").parts
            module_name = ".".join(rel_parts)
            found.append((pkg_rel, module_name))
    return sorted(found, key=lambda item: item[1])


def run_discovered_unittests(
    repo_root: Path,
    packages: list[str],
    *,
    skip_tests: bool = False,
    include_self_test: bool = False,
    suite_timeout: int = 180,
    test_filter: str | None = None,
) -> dict[str, Any]:
    """Run discovered unittest suites in isolated subprocesses with `torch.set_num_threads(1)`."""
    discovered = discover_unittest_modules(repo_root, packages)
    filter_re = re.compile(test_filter) if test_filter else None

    env = dict(os.environ)
    env["OMP_NUM_THREADS"] = "1"
    env["MKL_NUM_THREADS"] = "1"
    env["OPENBLAS_NUM_THREADS"] = "1"
    env["NUMEXPR_NUM_THREADS"] = "1"
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env["KMP_DUPLICATE_LIB_OK"] = "TRUE"
    env["HF_HUB_OFFLINE"] = "1"
    env["TRANSFORMERS_OFFLINE"] = "1"

    bootstrap = (
        "import importlib.util, sys, unittest\n"
        "if importlib.util.find_spec('torch') is not None:\n"
        "    import torch\n"
        "    torch.set_num_threads(1)\n"
        "res = unittest.main(module=sys.argv[1], argv=[sys.argv[0]], exit=False)\n"
        "sys.exit(0 if res.result.wasSuccessful() else 1)\n"
    )

    results: list[dict[str, Any]] = []
    passed = 0
    failed = 0
    timed_out = 0
    skipped = 0

    for pkg_rel, mod_name in discovered:
        if filter_re and not filter_re.search(mod_name):
            skipped += 1
            results.append(
                {
                    "package": pkg_rel,
                    "module": mod_name,
                    "status": "SKIPPED_BY_FILTER",
                    "returncode": None,
                    "tests_run": 0,
                    "duration_seconds": 0.0,
                    "torch_num_threads_forced": 1,
                    "summary_tail": "",
                }
            )
            continue
        if mod_name == SELF_TEST_MODULE and not include_self_test:
            skipped += 1
            results.append(
                {
                    "package": pkg_rel,
                    "module": mod_name,
                    "status": "SKIPPED_SELF_RECURSION",
                    "returncode": None,
                    "tests_run": 0,
                    "duration_seconds": 0.0,
                    "torch_num_threads_forced": 1,
                    "summary_tail": "Skipped to prevent recursive self-invocation",
                }
            )
            continue
        if skip_tests:
            skipped += 1
            results.append(
                {
                    "package": pkg_rel,
                    "module": mod_name,
                    "status": "SKIPPED_BY_FLAG",
                    "returncode": None,
                    "tests_run": 0,
                    "duration_seconds": 0.0,
                    "torch_num_threads_forced": 1,
                    "summary_tail": "",
                }
            )
            continue

        t0 = time.monotonic()
        try:
            proc = subprocess.run(
                [sys.executable, "-u", "-B", "-c", bootstrap, mod_name],
                cwd=str(repo_root),
                env=env,
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                timeout=suite_timeout,
                check=False,
            )
            dt = round(time.monotonic() - t0, 3)
            stderr = proc.stderr or ""
            m = RAN_TESTS_RE.search(stderr)
            tests_run = int(m.group(1)) if m else 0
            raw_tail_lines = [ln for ln in stderr.splitlines() if ln.strip()][-6:]
            sanitized_tail = sanitize_text_for_report("\n".join(raw_tail_lines), repo_root)
            if proc.returncode == 0:
                status = "PASS"
                passed += 1
            else:
                status = "FAIL"
                failed += 1
            results.append(
                {
                    "package": pkg_rel,
                    "module": mod_name,
                    "status": status,
                    "returncode": proc.returncode,
                    "tests_run": tests_run,
                    "duration_seconds": dt,
                    "torch_num_threads_forced": 1,
                    "summary_tail": sanitized_tail[:600],
                }
            )
        except subprocess.TimeoutExpired:
            dt = round(time.monotonic() - t0, 3)
            timed_out += 1
            results.append(
                {
                    "package": pkg_rel,
                    "module": mod_name,
                    "status": "TIMEOUT",
                    "returncode": None,
                    "tests_run": 0,
                    "duration_seconds": dt,
                    "torch_num_threads_forced": 1,
                    "summary_tail": f"Exceeded suite timeout of {suite_timeout}s",
                }
            )

    if skip_tests:
        overall = "SKIPPED_BY_FLAG"
    elif failed == 0 and timed_out == 0:
        overall = "PASS"
    else:
        overall = "FAIL"

    return {
        "status": overall,
        "torch_num_threads_forced": 1,
        "suite_timeout_seconds": suite_timeout,
        "discovered_count": len(discovered),
        "passed_count": passed,
        "failed_count": failed,
        "timeout_count": timed_out,
        "skipped_count": skipped,
        "suites": results,
    }


def audit_dot58_wave0_readiness(repo_root: Path, packages: list[str]) -> dict[str, Any]:
    """Read-only Dot #58 + Wave-0 readiness summary (flags open blockers honestly)."""
    open_items: list[str] = []
    checks: dict[str, Any] = {}

    unwrap_rel = "research/stage22_phys_1b/formal/Stage22_CFO_Unwrap.lean"
    unwrap_exists = (repo_root / unwrap_rel).is_file()
    checks["cfo_unwrap_additive"] = {
        "path": unwrap_rel,
        "status": "PRESENT" if unwrap_exists else "PENDING_WAVE0",
    }
    if not unwrap_exists:
        open_items.append("Stage22_CFO_Unwrap.lean additive Cloud-CI module not yet landed")

    ticket_rel = "research/stage22_r2/R2_GATE_TICKET.json"
    ticket = _read_json_clean(repo_root, ticket_rel)
    if ticket is not None:
        root_metric = ticket.get("a_d0r_gate", {}).get("root_gate_metric")
        never_d0r = ticket.get("a_s2_policy", {}).get("never_from_a_d0r")
        s2_thresh = ticket.get("a_s2_policy", {}).get("dev_gate64_pass_rule", {}).get("exported_thresholds")
        exec_order = ticket.get("execution_order", [])
        legacy_c63_first = bool(exec_order) and str(exec_order[0]).startswith("compact63")
        checks["r2_gate_ticket"] = {
            "root_gate_metric": root_metric,
            "never_from_a_d0r": never_d0r,
            "a_s2_dev_gate64_thresholds_null": s2_thresh is None,
            "legacy_compact63_first": legacy_c63_first,
            "blind64_status": ticket.get("blind64_status"),
        }
        if root_metric != "comp_strict_roots":
            open_items.append(f"R2_GATE_TICKET root_gate_metric is {root_metric!r}, expected 'comp_strict_roots'")
        if s2_thresh is None:
            open_items.append("A-S2 dev_gate64 numeric thresholds still null in R2_GATE_TICKET.json")
        if legacy_c63_first:
            open_items.append("R2_GATE_TICKET execution_order still lists compact63 first (Dot #58 item 1)")

    preflight_rel = "research/stage22_host_1a_compact/results/compact63_cpu_preflight.json"
    preflight = _read_json_clean(repo_root, preflight_rel)
    if preflight is not None:
        op_counts = (
            preflight.get("a_s2_schedule", {}).get("balance", {}).get("b2_comp_op_counts", {})
        )
        has_dual_flip = any(k in op_counts and op_counts[k] > 0 for k in ("T12", "T1∧T2", "T1_AND_T2"))
        checks["a_s2_dual_flip_coverage"] = {
            "b2_comp_op_counts": op_counts,
            "has_dual_flip_t12": has_dual_flip,
        }
        if not has_dual_flip:
            open_items.append("A-S2 schedule has zero T1&T2 dual-flip pairs (Dot #58 item 2-3)")

    s22a_sum_rel = "research/stage22_host_1a/results/colab_bf16/colab_bf16_summary.json"
    s22a_sum = _read_json_clean(repo_root, s22a_sum_rel)
    if s22a_sum is not None:
        a_s1 = s22a_sum.get("a_s1", {})
        a_s1_status = a_s1.get("status")
        strict_acc = a_s1.get("strict_pair_acc")
        causal_drop = a_s1.get("matched_signal_shuffle", {}).get("signal_causal_drop")
        false_green = (
            a_s1_status == "PASS"
            and (
                (isinstance(strict_acc, (int, float)) and strict_acc < 0.25)
                or (isinstance(causal_drop, (int, float)) and causal_drop < 0.30)
            )
        )
        checks["phase1_a_s1_audit"] = {
            "archived_status": a_s1_status,
            "strict_pair_acc": strict_acc,
            "signal_causal_drop": causal_drop,
            "legacy_false_green_detected": false_green,
            "a_d0r_status": s22a_sum.get("a_d0r", {}).get("status"),
        }
        if false_green:
            open_items.append("Phase-1 A-S1 archived receipt has legacy PASS status below Dot #58 signal gate")

    bm_rel = "research/stage22_evidence/BASELINE_MANIFEST.json"
    bm = _read_json_clean(repo_root, bm_rel)
    s22a_mf = repo_root / "research/stage22_host_1a/SHA256SUMS"
    if bm is not None and s22a_mf.is_file():
        pinned_entries = {
            e.get("path"): e.get("sha256")
            for e in bm.get("archived_package_sha256_roots", [])
        }
        pinned_s22a = pinned_entries.get("research/stage22_host_1a/SHA256SUMS")
        current_s22a_lf = hashlib.sha256(s22a_mf.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
        matches_baseline = pinned_s22a == current_s22a_lf
        checks["evidence_baseline_drift"] = {
            "pinned_stage22_host_1a_sha256": pinned_s22a,
            "current_stage22_host_1a_lf_sha256": current_s22a_lf,
            "matches_d0978363_baseline": matches_baseline,
        }
        if not matches_baseline:
            open_items.append(
                "research/stage22_evidence/BASELINE_MANIFEST.json pins d0978363 stage22_host_1a/SHA256SUMS; post-1155372a update drifted"
            )

    ev_rel = "research/stage22_evidence/evidence.jsonl"
    ev_path = repo_root / ev_rel
    pending_count = 0
    if ev_path.is_file():
        for idx, line in enumerate(ev_path.read_bytes().replace(b"\r\n", b"\n").decode("utf-8").splitlines(), start=1):
            if not line.strip():
                continue
            rec = _strict_json_loads(line, f"{ev_rel}:{idx}")
            if rec.get("status") == "PENDING":
                pending_count += 1
        checks["evidence_pending_endpoints"] = {"pending_count": pending_count}

    rev_rel = "publication/stage22_review/cross_paper_audit.json"
    rev = _read_json_clean(repo_root, rev_rel)
    if rev is not None:
        badge = (
            rev.get("summary", {}).get("verdict")
            or rev.get("verdict")
            or rev.get("overall_status")
            or rev.get("badge")
        )
        legacy_cr_pass = isinstance(badge, str) and "CAMERA_READY_PASS" in badge and pending_count > 0
        checks["cross_paper_badge"] = {
            "badge": badge,
            "legacy_camera_ready_with_pending": legacy_cr_pass,
        }
        if legacy_cr_pass:
            open_items.append("cross_paper_audit.json still carries CAMERA_READY_PASS while PENDING endpoints remain")

    checks["optional_wave0_packages_present"] = [
        p for p in packages if Path(p).name in OPTIONAL_DISCOVERY_NAMES
    ]

    return {
        "dot58_verdict": "GO_WAVE0_CODE_AND_CLOUD_LEAN_CI / HOLD_WAVE_B_GPU / HOLD_E1 / HOLD_BLIND",
        "checks": checks,
        "open_wave0_item_count": len(open_items),
        "open_wave0_items": open_items,
    }


def run_integration_audit(
    repo_root: Path,
    *,
    sha_mode: str = "auto",
    baseline_ref: str | None = None,
    skip_tests: bool = False,
    include_self_test: bool = False,
    suite_timeout: int = 180,
    test_filter: str | None = None,
    skip_self_manifest: bool = False,
    pinned_nondeg_sha256: str = PINNED_CFO_NONDEG_LF_SHA256,
) -> dict[str, Any]:
    """Execute full Wave-0 + Dot #58 cross-package integration audit and return JSON-safe dict."""
    repo_root = repo_root.resolve()
    is_git = _is_git_repo(repo_root)
    head_commit: str | None = None
    if is_git:
        proc = _run_git(repo_root, ["rev-parse", "--short=8", "HEAD"])
        if proc.returncode == 0:
            head_commit = proc.stdout.decode("utf-8", errors="replace").strip()

    usernames = _local_usernames()
    packages = discover_packages(repo_root)

    pkg_results: list[dict[str, Any]] = []
    sha_fail_pkgs: list[str] = []
    hygiene_fail_pkgs: list[str] = []
    for pkg_rel in packages:
        res = verify_package_sha256_and_hygiene(
            repo_root,
            pkg_rel,
            is_git=is_git,
            sha_mode=sha_mode,
            usernames=usernames,
            skip_self_manifest=skip_self_manifest,
        )
        pkg_results.append(res)
        if res["sha256_status"] == "FAIL":
            sha_fail_pkgs.append(pkg_rel)
        if res["hygiene_status"] == "FAIL":
            hygiene_fail_pkgs.append(pkg_rel)

    immutable_res = check_immutable_paths(
        repo_root,
        is_git=is_git,
        baseline_ref=baseline_ref,
        pinned_nondeg_sha256=pinned_nondeg_sha256,
    )
    blind64_res = check_blind64_sealed(repo_root)
    unittest_res = run_discovered_unittests(
        repo_root,
        packages,
        skip_tests=skip_tests,
        include_self_test=include_self_test,
        suite_timeout=suite_timeout,
        test_filter=test_filter,
    )
    dot58_res = audit_dot58_wave0_readiness(repo_root, packages)

    hard_integrity_passed = (
        not sha_fail_pkgs
        and not hygiene_fail_pkgs
        and immutable_res["status"] == "PASS"
        and blind64_res["status"] == "PASS"
    )
    unittest_passed = unittest_res["status"] in ("PASS", "SKIPPED_BY_FLAG")
    overall_status = "PASS" if (hard_integrity_passed and unittest_passed) else "FAIL"

    report: dict[str, Any] = {
        "schema_version": AUDIT_SCHEMA_VERSION,
        "head_commit": head_commit,
        "sha_mode": sha_mode,
        "discovered_package_count": len(packages),
        "discovered_packages": packages,
        "hard_integrity_passed": hard_integrity_passed,
        "overall_status": overall_status,
        "summary": {
            "sha256_failed_packages": sha_fail_pkgs,
            "hygiene_failed_packages": hygiene_fail_pkgs,
            "immutable_status": immutable_res["status"],
            "blind64_status": blind64_res["blind64_status"],
            "unittest_status": unittest_res["status"],
            "dot58_open_wave0_items": dot58_res["open_wave0_item_count"],
        },
        "packages": pkg_results,
        "immutable_check": immutable_res,
        "blind64_check": blind64_res,
        "unittests": unittest_res,
        "dot58_wave0_readiness": dot58_res,
    }
    return report


def serialize_report_strict(report: dict[str, Any], usernames: list[str] | None = None) -> bytes:
    """Serialize report as pure-LF canonical UTF-8 JSON and self-audit for finiteness & privacy."""
    text = json.dumps(report, indent=2, sort_keys=True, allow_nan=False, ensure_ascii=False) + "\n"
    _strict_json_loads(text, "wave0_integration_report.json")
    if "\r" in text:
        raise ValueError("CR/CRLF leaked into serialized report")
    findings = scan_text_hygiene(text, "wave0_integration_report.json", usernames=usernames, check_json=True)
    if findings:
        raise ValueError(f"Self-hygiene check failed on serialized report: {findings}")
    return text.encode("utf-8")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=Path(__file__).resolve().parents[2],
        help="Repository root directory.",
    )
    parser.add_argument(
        "--output",
        type=Path,
        default=None,
        help=f"Output JSON report path (default: <repo-root>/{DEFAULT_REPORT_REL}).",
    )
    parser.add_argument(
        "--no-write",
        action="store_true",
        help="Run all checks and print summary without writing the report file.",
    )
    parser.add_argument(
        "--sha-mode",
        choices=("auto", "strict-raw"),
        default="auto",
        help="SHA256SUMS verification mode ('auto' handles clean gitattributes eol=crlf checkouts via HEAD blob).",
    )
    parser.add_argument(
        "--baseline-ref",
        default=None,
        help=f"Git ref to diff immutable paths against (default: {DEFAULT_BASELINE_COMMIT} if reachable).",
    )
    parser.add_argument(
        "--skip-tests",
        action="store_true",
        help="Skip executing discovered unittest suites (marks unittest_status=SKIPPED_BY_FLAG).",
    )
    parser.add_argument(
        "--include-self-test",
        action="store_true",
        help="Include self test module (disabled by default to avoid recursion).",
    )
    parser.add_argument(
        "--skip-self-manifest",
        action="store_true",
        help="Skip missing SHA256SUMS for research/stage22_integration_audit during initial bootstrap.",
    )
    parser.add_argument(
        "--suite-timeout",
        type=int,
        default=180,
        help="Per-suite timeout in seconds (default: 180).",
    )
    parser.add_argument(
        "--test-filter",
        default=None,
        help="Optional regex filter restricting which discovered unittest modules execute.",
    )
    args = parser.parse_args(argv)

    repo_root = args.repo_root.resolve()
    report = run_integration_audit(
        repo_root,
        sha_mode=args.sha_mode,
        baseline_ref=args.baseline_ref,
        skip_tests=args.skip_tests,
        include_self_test=args.include_self_test,
        suite_timeout=args.suite_timeout,
        test_filter=args.test_filter,
        skip_self_manifest=args.skip_self_manifest,
    )

    payload = serialize_report_strict(report)
    if not args.no_write:
        out_path = args.output if args.output is not None else (repo_root / DEFAULT_REPORT_REL)
        out_path = out_path.resolve()
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_bytes(payload)

    s = report["summary"]
    print(
        f"[{report['overall_status']}] packages={report['discovered_package_count']} "
        f"sha_fail={len(s['sha256_failed_packages'])} "
        f"hygiene_fail={len(s['hygiene_failed_packages'])} "
        f"immutable={s['immutable_status']} "
        f"blind64={s['blind64_status']} "
        f"unittests={s['unittest_status']} "
        f"dot58_open={s['dot58_open_wave0_items']}"
    )
    return 0 if report["overall_status"] == "PASS" else 1


if __name__ == "__main__":
    raise SystemExit(main())
