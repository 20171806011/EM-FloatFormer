"""Hygiene-gated research artifact sync to GitHub for EM-FloatFormer.

Synchronizes local master plans, theoretical derivations (Dot reports),
consultation reports, forensics receipts, and CI certificates into `docs/`,
enforces strict secret/PII/size/immutability guards, writes a deterministic
`docs/SYNC_MANIFEST.json`, and optionally commits and fast-forward pushes.

Zero GPU, zero cloud calls, zero force-push.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]

MAX_FILE_BYTES = 25 * 1024 * 1024  # 25 MB safety cap well below GitHub's 100 MB limit

IMMUTABLE_PREFIXES = (
    "research/stage9a/",
    "research/stage10/",
    "research/stage12_math/",
    "research/stage12_pilot/",
    "research/stage13_pilot/",
    "research/stage14_open_signal/",
    ".github/workflows/",
)

FORBIDDEN_NAME_SUBSTRINGS = (
    "private_truth",
    "seeds_private",
    "phase2_fresh",
    ".partial.json",
    ".partial.tmp",
    "dot_push_work",
    "dispatch_dot_",
    "collect_dot_",
)

SECRET_AND_PII_PATTERNS = (
    re.compile(r"sk-[A-Za-z0-9]{20,}"),
    re.compile(r"gh[po]_[A-Za-z0-9]{20,}"),
    re.compile(r"AIza[0-9A-Za-z\-_]{30,}"),
    re.compile(r"AKIA[0-9A-Z]{16}"),
    re.compile(r"Bearer\s+[A-Za-z0-9\._\-]{20,}", re.I),
    re.compile(r"BEGIN\s+(?:RSA|OPENSSH|EC|PRIVATE)\s+KEY", re.I),
    re.compile(r"https?://[^\s\"']+\.sslip\.io\b", re.I),
    re.compile(r"C:[\\/]+Users[\\/]+(?!<)[^\\/\s\"'`\[\]]+", re.I),
    re.compile(r"file:///" r"C" r":/" r"Users/[^/\s)\"']+", re.I),
)

LOCAL_PATH_SANITIZERS = (
    (
        re.compile(
            r"file:///" r"C" r":/" r"Users/[^/\s)\"']+/\.gemini/antigravity/brain/[^/\s)\"']+/scratch/",
            re.I,
        ),
        "../reports/astra_consultations/",
    ),
    (
        re.compile(
            r"file:///" r"C" r":/" r"Users/[^/\s)\"']+/\.gemini/antigravity/scratch/EM-FloatFormer/",
            re.I,
        ),
        "../../",
    ),
    (
        re.compile(
            r"C:[\\/]+Users[\\/]+[^\\/\s\"'`]+[\\/]+\.gemini[\\/]+antigravity[\\/]+scratch[\\/]+EM-FloatFormer[\\/]+",
            re.I,
        ),
        "",
    ),
    (
        re.compile(
            r"C:[\\/]+Users[\\/]+[^\\/\s\"'`]+[\\/]+\.gemini[\\/]+antigravity[\\/]+brain[\\/]+[^\\/\s\"'`]+[\\/]+scratch[\\/]+",
            re.I,
        ),
        "<LOCAL_SCRATCH>/",
    ),
    (
        re.compile(
            r"C:[\\/]+Users[\\/]+[^\\/\s\"'`]+[\\/]+\.gemini[\\/]+antigravity[\\/]+brain[\\/]+[^\\/\s\"'`]+[\\/]*",
            re.I,
        ),
        "<LOCAL_BRAIN>/",
    ),
    (
        re.compile(r"C:[\\/]+Users[\\/]+[^\\/\s\"'`]+", re.I),
        "<USER_HOME>",
    ),
)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sanitize_markdown(text: str) -> str:
    out = text
    for pattern, repl in LOCAL_PATH_SANITIZERS:
        out = pattern.sub(repl, out)
    return out


def scan_bytes(rel_path: str, data: bytes) -> list[str]:
    low = rel_path.lower()
    issues: list[str] = []
    if len(data) > MAX_FILE_BYTES:
        issues.append(f"size {len(data)} > {MAX_FILE_BYTES}")
    for bad in FORBIDDEN_NAME_SUBSTRINGS:
        if bad in low:
            issues.append(f"forbidden_name:{bad}")
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError:
        issues.append("non_utf8_binary")
        return issues
    for pat in SECRET_AND_PII_PATTERNS:
        m = pat.search(text)
        if m:
            issues.append(f"pattern:{pat.pattern} match={m.group(0)[:40]!r}")
    return issues


def collect_sync_items(brain_dir: Path) -> list[tuple[Path, Path, bool]]:
    """Return list of (src_path, dst_rel_path, allow_sanitize)."""
    items: list[tuple[Path, Path, bool]] = []
    scratch = brain_dir / "scratch"

    # 1. Master plans in brain root
    for p in sorted(brain_dir.glob("*plan*.md")):
        if p.is_file() and p.stat().st_size > 0:
            items.append((p, Path("docs/plans") / p.name, True))

    if scratch.is_dir():
        # 2. Dot Phase 2 V2 theoretical derivation reports
        dot_v2 = scratch / "dot_phase2_v2_results"
        if dot_v2.is_dir():
            for p in sorted(dot_v2.glob("*.md")):
                if p.is_file() and p.stat().st_size > 0:
                    items.append((p, Path("docs/reports/dot_phase2_v2") / p.name, True))

        # 3. Dot Task A / Task B full reports
        dot_ab = scratch / "dot_tasks_ab_results"
        if dot_ab.is_dir():
            for p in sorted(dot_ab.glob("*.md")):
                if p.is_file() and p.stat().st_size > 0:
                    items.append((p, Path("docs/reports/dot_tasks_ab") / p.name, True))

        # 4. Astra & FreeHand consultation/design/proof replies (non-empty)
        for pattern in ("astra_*reply.md", "freehand_*reply.md"):
            for p in sorted(scratch.glob(pattern)):
                if p.is_file() and p.stat().st_size > 0:
                    items.append((p, Path("docs/reports/astra_consultations") / p.name, True))

        # 5. V2-I forensics scripts & exact byte-for-byte JSON receipt
        for name, allow_san in (
            ("v2i_fast_forensics.json", False),
            ("v2i_fast_forensics.py", True),
            ("v2i_saddle_forensics.py", True),
        ):
            p = scratch / name
            if p.is_file() and p.stat().st_size > 0:
                items.append((p, Path("docs/forensics/v2i") / name, allow_san))

        # 6. Stage 12 Math CI certificates (byte-for-byte) & Colab card telemetry
        certs_dir = scratch / "run_47431585826_certs"
        if certs_dir.is_dir():
            for p in sorted(certs_dir.rglob("stage12_math_C*.json")):
                if p.is_file():
                    items.append((p, Path("docs/ci_certs/stage12_math") / p.name, False))

        colab_scan = scratch / "colab_card_scan.json"
        if colab_scan.is_file():
            items.append((colab_scan, Path("docs/ci_certs/colab_card_scan.json"), False))

    return items


def sanitize_stage11_launcher_meta(dry_run: bool) -> list[str]:
    touched: list[str] = []
    s11 = REPO_ROOT / "research/stage11_pilot"
    if not s11.is_dir():
        return touched
    for meta in sorted(s11.rglob("launcher_meta.json")):
        raw = meta.read_text(encoding="utf-8")
        obj = json.loads(raw)
        out_dir = obj.get("out_dir")
        if isinstance(out_dir, str) and ("Users" in out_dir or ":\\" in out_dir):
            obj["out_dir"] = meta.parent.relative_to(REPO_ROOT).as_posix()
            updated = json.dumps(obj, indent=2, ensure_ascii=False) + "\n"
            if not dry_run:
                meta.write_text(updated, encoding="utf-8", newline="\n")
            touched.append(meta.relative_to(REPO_ROOT).as_posix())
    return touched


def git(*args: str) -> str:
    return subprocess.check_output(["git", *args], cwd=REPO_ROOT, text=True).strip()


def run_sync(brain_dir: Path, *, dry_run: bool, commit_push: bool, message: str) -> int:
    if not brain_dir.is_dir():
        raise FileNotFoundError(f"brain_dir not found: {brain_dir}")

    items = collect_sync_items(brain_dir)
    manifest_entries: list[dict[str, object]] = []
    written = 0
    unchanged = 0
    all_issues: list[tuple[str, list[str]]] = []

    for src, dst_rel, allow_sanitize in items:
        dst = REPO_ROOT / dst_rel
        rel_posix = dst_rel.as_posix()
        raw = src.read_bytes()
        if allow_sanitize:
            text = sanitize_markdown(raw.decode("utf-8"))
            out_bytes = text.encode("utf-8")
        else:
            out_bytes = raw

        issues = scan_bytes(rel_posix, out_bytes)
        if issues:
            all_issues.append((rel_posix, issues))
            continue

        digest = sha256_bytes(out_bytes)
        manifest_entries.append(
            {
                "path": rel_posix,
                "bytes": len(out_bytes),
                "sha256": digest,
                "sanitized": allow_sanitize and (out_bytes != raw),
            }
        )

        if dst.is_file() and dst.read_bytes() == out_bytes:
            unchanged += 1
        else:
            written += 1
            if not dry_run:
                dst.parent.mkdir(parents=True, exist_ok=True)
                dst.write_bytes(out_bytes)

    meta_touched = sanitize_stage11_launcher_meta(dry_run=dry_run)

    # Scan stage11_pilot non-ignored files too so everything staged is guaranteed clean
    s11 = REPO_ROOT / "research/stage11_pilot"
    if s11.is_dir():
        for p in sorted(s11.rglob("*")):
            if not p.is_file() or "__pycache__" in p.parts or p.suffix in (".pyc", ".log"):
                continue
            rel_posix = p.relative_to(REPO_ROOT).as_posix()
            data = p.read_bytes()
            if dry_run and rel_posix in meta_touched:
                obj = json.loads(data.decode("utf-8"))
                obj["out_dir"] = p.parent.relative_to(REPO_ROOT).as_posix()
                data = (json.dumps(obj, indent=2, ensure_ascii=False) + "\n").encode("utf-8")
            issues = scan_bytes(rel_posix, data)
            if issues:
                all_issues.append((rel_posix, issues))

    if all_issues:
        print("HYGIENE_GATE_FAILED:", file=sys.stderr)
        for path, errs in all_issues:
            print(f"  {path}: {errs}", file=sys.stderr)
        return 2

    manifest_entries.sort(key=lambda e: str(e["path"]))
    manifest = {
        "schema": "emff_research_sync_manifest_v1",
        "branch": git("branch", "--show-current"),
        "synced_docs_count": len(manifest_entries),
        "total_synced_bytes": sum(int(e["bytes"]) for e in manifest_entries),
        "entries": manifest_entries,
    }
    manifest_path = REPO_ROOT / "docs/SYNC_MANIFEST.json"
    manifest_bytes = (json.dumps(manifest, indent=2, ensure_ascii=False) + "\n").encode("utf-8")
    if not dry_run and (not manifest_path.is_file() or manifest_path.read_bytes() != manifest_bytes):
        manifest_path.parent.mkdir(parents=True, exist_ok=True)
        manifest_path.write_bytes(manifest_bytes)

    # Verify immutable paths untouched
    changed_tracked = [line for line in git("diff", "--name-only", "HEAD").splitlines() if line]
    violations = [f for f in changed_tracked if f.startswith(IMMUTABLE_PREFIXES)]
    if violations:
        print(f"IMMUTABILITY_VIOLATION: {violations}", file=sys.stderr)
        return 3

    print(
        f"SYNC_OK dry_run={dry_run} items={len(manifest_entries)} written={written} "
        f"unchanged={unchanged} stage11_meta_sanitized={len(meta_touched)} hygiene_hits=0"
    )

    if commit_push and not dry_run:
        # Stage only docs/, scripts/sync_research_to_github.py, and research/stage11_pilot/
        stage_targets = ["docs", "scripts/sync_research_to_github.py"]
        if (REPO_ROOT / "research/stage11_pilot").is_dir():
            stage_targets.append("research/stage11_pilot")
        subprocess.check_call(["git", "add", "--", *stage_targets], cwd=REPO_ROOT)

        staged = [line for line in git("diff", "--cached", "--name-only").splitlines() if line]
        if not staged:
            print("NO_CHANGES_TO_COMMIT")
            return 0

        # Final scan on every staged file
        staged_issues: list[tuple[str, list[str]]] = []
        for rel in staged:
            if rel.startswith(IMMUTABLE_PREFIXES):
                staged_issues.append((rel, ["immutable_prefix_staged"]))
                continue
            data = (REPO_ROOT / rel).read_bytes()
            errs = scan_bytes(rel, data)
            if errs:
                staged_issues.append((rel, errs))
        if staged_issues:
            subprocess.check_call(["git", "reset", "HEAD", "--"], cwd=REPO_ROOT)
            print("STAGED_HYGIENE_FAILED:", staged_issues, file=sys.stderr)
            return 4

        branch = git("branch", "--show-current")
        subprocess.check_call(["git", "commit", "-m", message], cwd=REPO_ROOT)
        subprocess.check_call(["git", "push", "origin", branch], cwd=REPO_ROOT)
        head = git("rev-parse", "HEAD")
        remote = git("rev-parse", f"origin/{branch}")
        assert head == remote, f"HEAD {head} != origin/{branch} {remote}"
        print(f"PUSHED_OK branch={branch} head={head} files={len(staged)}")

    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="Hygiene-gated EM-FloatFormer research sync to GitHub")
    ap.add_argument(
        "--brain-dir",
        type=Path,
        default=Path(os.environ.get("EMFF_BRAIN_DIR", "")),
        help="Path to local Antigravity conversation artifact directory",
    )
    ap.add_argument("--dry-run", action="store_true", help="Scan and report without writing")
    ap.add_argument("--commit-push", action="store_true", help="Commit staged sync files and fast-forward push")
    ap.add_argument(
        "--message",
        default="Sync research progress, master plans, Dot/Astra reports, forensics, and Stage 11 pilot",
        help="Git commit message when --commit-push is set",
    )
    args = ap.parse_args()
    return run_sync(args.brain_dir, dry_run=args.dry_run, commit_push=args.commit_push, message=args.message)


if __name__ == "__main__":
    raise SystemExit(main())
