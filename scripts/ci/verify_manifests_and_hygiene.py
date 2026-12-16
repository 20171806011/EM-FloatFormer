"""Verify Stage 9A immutability, Stage 8 / Stage 9B manifests, and repository hygiene."""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import re
import subprocess
import sys
import types
from pathlib import Path, PureWindowsPath

LEGACY_CRLF_ALLOWLIST = frozenset({"research/stage8_math_optimal/protocol/protocol_math_audit.json"})
# Exact LF-normalized SHA-256 locks for immutable historical Stage 11/12 artifacts
# that predate the full-repo hygiene gate. Any byte change invalidates the entry.
LEGACY_IMMUTABLE_HYGIENE_ALLOWLIST: dict[str, tuple[str, frozenset[str]]] = {
    "research/stage11_pilot/launch_colab_stage11.py": (
        "2f718a475e08048bc350690f848ab415dcb729aa8876ff30f7c4fee18dc068a9",
        frozenset({"drive path"}),
    ),
    "research/stage12_pilot/launch_colab_stage12.py": (
        "00827a89a4dd110ddd54c56d086c689b380d553ae12cf7906a59d4729bd41905",
        frozenset({"drive path"}),
    ),
    "research/stage12_pilot/results_seed1/launcher_meta.json": (
        "876f79c629eef80e47c3091802f8e6f421a6c74659abcf8f38cee85cb393bafe",
        frozenset({"drive path", "private directory", "local_user"}),
    ),
}
MAX_FILE_BYTES = 25 * 1024 * 1024
BINARY_SUFFIXES = frozenset({".png", ".npz", ".npy", ".pt", ".pth", ".pdf", ".gz"})
SCAN_PREFIXES = ("research/", ".github/", "docs/", "scripts/")

HYGIENE_PATTERNS: dict[str, re.Pattern[str]] = {
    "drive path": re.compile(r"(?i)(?<![A-Za-z0-9])[A-Z]:/"),
    "private directory": re.compile(r"(?i)/(?:users|home|private/var|mnt/data|windows/temp)/"),
    "network share": re.compile(r"(?m)(?:^|[\s'\"])//[a-zA-Z0-9._-]+/"),
    "email": re.compile(r"[\w.%+-]+(?<!\.T)@[\w.-]+\.[A-Za-z]{2,}"),
    "credential": re.compile(r"(?:gh[pousr]_|github_pat_|sk-proj-)[A-Za-z0-9_]{16,}"),
    "chat archive": re.compile(r"<(?:USER_REQUEST|conversation_history)>"),
}


def check_finite_json(obj: object, context: str) -> None:
    if isinstance(obj, dict):
        for value in obj.values():
            check_finite_json(value, context)
    elif isinstance(obj, list):
        for value in obj:
            check_finite_json(value, context)
    elif isinstance(obj, float) and not math.isfinite(obj):
        raise ValueError(f"Non-finite JSON number in {context}")


def unique_object_hook(pairs: list[tuple[str, object]]) -> dict[str, object]:
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("Duplicate JSON key detected")
    return obj


def scan_file_hygiene(repo_root: Path, rel_path: str) -> None:
    path = repo_root / rel_path
    if not path.exists():
        return
    if path.is_symlink():
        raise ValueError(f"Symlink not allowed: {rel_path}")
    if path.stat().st_size > MAX_FILE_BYTES:
        raise ValueError(f"Artifact exceeds 25 MiB limit: {rel_path}")
    if path.suffix.lower() in BINARY_SUFFIXES:
        return

    raw = path.read_bytes()
    text = raw.decode("utf-8")
    normalized = text.replace("\\", "/")

    allowed_labels: frozenset[str] = frozenset()
    legacy_lock = LEGACY_IMMUTABLE_HYGIENE_ALLOWLIST.get(rel_path)
    if legacy_lock is not None:
        exp_lf_sha, legacy_labels = legacy_lock
        actual_lf_sha = hashlib.sha256(raw.replace(b"\r\n", b"\n")).hexdigest()
        if actual_lf_sha == exp_lf_sha:
            allowed_labels = legacy_labels

    for label, pattern in HYGIENE_PATTERNS.items():
        if label in allowed_labels:
            continue
        if pattern.search(normalized):
            raise ValueError(f"{label} found in {rel_path}")

    local_user = os.environ.get("USERNAME", "")
    if "local_user" not in allowed_labels and (len(local_user) >= 4 or (local_user and not local_user.isascii())):
        if re.search(r"(?<!\w)" + re.escape(local_user) + r"(?!\w)", text, re.I):
            raise ValueError(f"Machine user identifier found in {rel_path}")

    if rel_path.endswith(".json"):
        check_finite_json(json.loads(text, object_pairs_hook=unique_object_hook), rel_path)
    elif rel_path.endswith(".jsonl"):
        for idx, line in enumerate(text.splitlines(), start=1):
            if not line.strip():
                continue
            check_finite_json(
                json.loads(line, object_pairs_hook=unique_object_hook),
                f"{rel_path}:{idx}",
            )
    elif rel_path.endswith(".md"):
        for target in re.findall(r"\[[^\]\n]+\]\(([^()\s]+)\)", text):
            if target.startswith(("https://", "http://", "#")):
                continue
            target_path = target.partition("#")[0]
            if not target_path:
                continue
            linked = (path.parent / target_path).resolve()
            if not linked.exists():
                raise ValueError(f"Missing relative link `{target}` in {rel_path}")


def verify_stage9a_with_windows_collation(repo_root: Path, *, expected_count: int = 50) -> str:
    """Run Stage 9A audit checks and compare SHA256SUMS using WindowsPath collation.

    research/stage9a/ is strictly immutable, and its SHA256SUMS was generated
    on Windows where ``sorted(ROOT.rglob("*"))`` uses case-insensitive
    ``WindowsPath`` ordering. On POSIX, ``PosixPath`` sorts case-sensitively,
    causing ``audit.py``'s byte-for-byte manifest comparison to reject the valid
    immutable manifest. Here we load the immutable ``audit.py`` directly, run
    its exact ``scan_text`` and artifact checks on every file, and verify
    byte-for-byte equality with ``SHA256SUMS`` under ``PureWindowsPath`` order.
    """
    stage9a_root = (repo_root / "research/stage9a").resolve()
    audit_script = stage9a_root / "audit.py"
    audit_mod = types.ModuleType("stage9a_audit_immutable")
    audit_mod.__file__ = str(audit_script)
    exec(
        compile(audit_script.read_text(encoding="utf-8"), str(audit_script), "exec"),
        audit_mod.__dict__,
    )
    audit_mod.ROOT = stage9a_root

    allowed_suffixes = {".md", ".py", ".lean", ".json", ".txt", ".jsonl"}
    allowed_names = {"lean-toolchain", ".gitattributes"}

    files = [
        p
        for p in stage9a_root.rglob("*")
        if p.is_file() and p.name != audit_mod.MANIFEST
    ]
    files.sort(key=lambda p: PureWindowsPath(p.relative_to(stage9a_root).as_posix()))

    lines: list[str] = []
    for path in files:
        name = path.relative_to(stage9a_root).as_posix()
        if path.suffix not in allowed_suffixes and path.name not in allowed_names:
            raise ValueError("unexpected artifact: " + name)
        if path.is_symlink() or path.stat().st_size > MAX_FILE_BYTES:
            raise ValueError("external or large artifact: " + name)
        data = path.read_bytes()
        audit_mod.scan_text(name, data)
        lines.append(f"{hashlib.sha256(data).hexdigest()}  {name}\n")

    manifest = "".join(lines).encode("utf-8")
    manifest_path = stage9a_root / audit_mod.MANIFEST
    if manifest_path.read_bytes() != manifest:
        raise RuntimeError("research/stage9a/SHA256SUMS checksum or file inventory mismatch")
    if len(lines) != expected_count:
        raise RuntimeError(f"Expected {expected_count} files in research/stage9a, found {len(lines)}")
    return f"Verified {len(lines)} files; privacy and non-finite hits: 0."


def run_stage9a_audit(repo_root: Path) -> str:
    collated_msg = verify_stage9a_with_windows_collation(repo_root)
    if os.name == "nt":
        audit_script = repo_root / "research/stage9a/audit.py"
        proc = subprocess.run(
            [sys.executable, str(audit_script)],
            cwd=repo_root,
            capture_output=True,
            encoding="utf-8",
            errors="replace",
            timeout=120,
            check=False,
        )
        out = (proc.stdout or "") + (proc.stderr or "")
        if proc.returncode != 0 or "Verified 50 files" not in out:
            raise RuntimeError(f"research/stage9a/audit.py failed ({proc.returncode}):\n{out}")
        return out.strip()
    return collated_msg


def verify_stage8_manifest(repo_root: Path, manifest_rel: str) -> int:
    manifest_path = repo_root / manifest_rel
    base_dir = manifest_path.parent
    expected: dict[str, str] = {}
    for line_no, raw_line in enumerate(manifest_path.read_text(encoding="utf-8").splitlines(), start=1):
        if not raw_line.strip():
            continue
        parts = raw_line.split("  ", 1)
        if len(parts) != 2:
            raise ValueError(f"Malformed manifest line {manifest_rel}:{line_no}")
        expected[parts[1]] = parts[0]

    tracked_under_dir = subprocess.check_output(
        ["git", "-C", str(repo_root), "ls-files", base_dir.relative_to(repo_root).as_posix()],
        text=True,
        encoding="utf-8",
    ).splitlines()
    untracked_under_dir = subprocess.check_output(
        [
            "git",
            "-C",
            str(repo_root),
            "ls-files",
            "--others",
            "--exclude-standard",
            base_dir.relative_to(repo_root).as_posix(),
        ],
        text=True,
        encoding="utf-8",
    ).splitlines()
    actual_rels = {
        Path(p).relative_to(base_dir.relative_to(repo_root)).as_posix()
        for p in tracked_under_dir + untracked_under_dir
        if Path(p).name != manifest_path.name
    }
    if actual_rels != set(expected):
        raise ValueError(
            f"Manifest inventory mismatch in {manifest_rel}: "
            f"missing={sorted(set(expected) - actual_rels)}, "
            f"extra={sorted(actual_rels - set(expected))}"
        )

    for rel, exp_sha in expected.items():
        repo_rel = (base_dir.relative_to(repo_root) / rel).as_posix()
        raw = (base_dir / rel).read_bytes()
        lf_bytes = raw.replace(b"\r\n", b"\n")
        raw_sha = hashlib.sha256(raw).hexdigest()
        lf_sha = hashlib.sha256(lf_bytes).hexdigest()
        if exp_sha in (raw_sha, lf_sha):
            continue
        if repo_rel in LEGACY_CRLF_ALLOWLIST:
            crlf_sha = hashlib.sha256(lf_bytes.replace(b"\n", b"\r\n")).hexdigest()
            if exp_sha == crlf_sha:
                continue
        raise ValueError(f"SHA-256 mismatch for {repo_rel}: expected {exp_sha}, got raw={raw_sha} lf={lf_sha}")

    return len(expected)


def verify_sha256sums_manifest(repo_root: Path, manifest_path: Path) -> int:
    base_dir = manifest_path.parent
    expected: dict[str, str] = {}
    for line_no, raw_line in enumerate(manifest_path.read_text(encoding="utf-8").splitlines(), start=1):
        if not raw_line.strip():
            continue
        parts = raw_line.split("  ", 1)
        if len(parts) != 2:
            raise ValueError(f"Malformed SHA256SUMS line {manifest_path}:{line_no}")
        expected[parts[1]] = parts[0]

    actual_rels = {
        p.relative_to(base_dir).as_posix()
        for p in base_dir.rglob("*")
        if p.is_file() and p.name != "SHA256SUMS"
    }
    if actual_rels != set(expected):
        raise ValueError(
            f"Inventory mismatch for {manifest_path.relative_to(repo_root)}: "
            f"missing={sorted(set(expected) - actual_rels)}, "
            f"extra={sorted(actual_rels - set(expected))}"
        )

    for rel, exp_sha in expected.items():
        raw = (base_dir / rel).read_bytes()
        got = hashlib.sha256(raw).hexdigest()
        if got != exp_sha:
            raise ValueError(
                f"SHA256SUMS mismatch for {(base_dir / rel).relative_to(repo_root).as_posix()}: "
                f"expected {exp_sha}, got {got}"
            )
    return len(expected)


def collect_hygiene_paths(repo_root: Path) -> list[str]:
    tracked = subprocess.check_output(
        ["git", "-C", str(repo_root), "ls-files"],
        text=True,
        encoding="utf-8",
    ).splitlines()
    untracked = subprocess.check_output(
        ["git", "-C", str(repo_root), "ls-files", "--others", "--exclude-standard"],
        text=True,
        encoding="utf-8",
    ).splitlines()
    candidates = {
        p
        for p in tracked + untracked
        if p.startswith(SCAN_PREFIXES) and not p.startswith("research/stage9a/")
    }

    # Also include any files outside SCAN_PREFIXES modified/added since baseline 7c3cf9f if reachable
    has_base = (
        subprocess.run(
            ["git", "-C", str(repo_root), "cat-file", "-e", "7c3cf9f^{commit}"],
            capture_output=True,
            check=False,
        ).returncode
        == 0
    )
    if has_base:
        changed = subprocess.check_output(
            ["git", "-C", str(repo_root), "diff", "--name-only", "7c3cf9f..HEAD"],
            text=True,
            encoding="utf-8",
        ).splitlines()
        for p in changed:
            if not p.startswith("research/stage9a/") and (repo_root / p).is_file():
                candidates.add(p)

    return sorted(candidates)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo-root", type=Path, default=Path(__file__).resolve().parents[2])
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()

    repo_root = args.repo_root.resolve()
    stage9a_msg = run_stage9a_audit(repo_root)
    print(f"[PASS] stage9a/audit.py: {stage9a_msg}")

    s8_math_count = verify_stage8_manifest(repo_root, "research/stage8_math_optimal/MANIFEST.sha256")
    print(f"[PASS] research/stage8_math_optimal/MANIFEST.sha256 ({s8_math_count} entries)")

    s8_exp_count = verify_stage8_manifest(repo_root, "research/stage8_experiments/MANIFEST.sha256")
    print(f"[PASS] research/stage8_experiments/MANIFEST.sha256 ({s8_exp_count} entries)")

    extra_manifests: dict[str, int] = {}
    for mf in sorted((repo_root / "research").glob("stage9b*/SHA256SUMS")):
        rel_mf = mf.relative_to(repo_root).as_posix()
        cnt = verify_sha256sums_manifest(repo_root, mf)
        extra_manifests[rel_mf] = cnt
        print(f"[PASS] {rel_mf} ({cnt} entries)")

    hygiene_paths = collect_hygiene_paths(repo_root)
    for rel_path in hygiene_paths:
        scan_file_hygiene(repo_root, rel_path)
    print(f"[PASS] Hygiene scan across {len(hygiene_paths)} files (0 violations)")

    summary = {
        "stage9a_audit": stage9a_msg,
        "stage8_math_optimal_entries": s8_math_count,
        "stage8_experiments_entries": s8_exp_count,
        "stage9b_manifests": extra_manifests,
        "hygiene_files_scanned": len(hygiene_paths),
        "violations": 0,
    }
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_bytes((json.dumps(summary, indent=2, sort_keys=True) + "\n").encode("utf-8"))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
