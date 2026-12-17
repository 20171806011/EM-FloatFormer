"""Validate the released directory, UTF-8 documents, JSON and SHA256SUMS."""
import argparse
import hashlib
import json
import math
import os
import re
from pathlib import Path


ROOT = Path(__file__).resolve().parent
MANIFEST = "SHA256SUMS"


def check_numbers(x):
    if isinstance(x, dict):
        for value in x.values():
            check_numbers(value)
    elif isinstance(x, list):
        for value in x:
            check_numbers(value)
    elif isinstance(x, float) and not math.isfinite(x):
        raise ValueError("non-finite JSON number")


def unique_object(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("duplicate JSON key")
    return obj


def scan_text(name, data):
    s = data.decode("utf-8")
    normalized = s.replace(chr(92), "/")
    segments = ["users", "home", "private/var", "mnt/data", "windows/temp"]
    checks = {
        "drive path": r"(?i)(?<![A-Za-z0-9])[A-Z]:/",
        "private directory": r"(?i)/(?:" + "|".join(segments) + ")/",
        "network share": r"(?m)(?:^|[\s'\"])" + re.escape("//") + r"[a-zA-Z0-9._-]+/",
        "email": r"[\w.%+-]+@" + r"[\w.-]+\.[A-Za-z]{2,}",
        "credential": r"(?:gh[pousr]_|github_pat_|sk-proj-)" + r"[A-Za-z0-9_]{16,}",
        "chat archive": r"<(?:USER_" + r"REQUEST|conversation_" + r"history)>",
    }
    for label, pattern in checks.items():
        if re.search(pattern, normalized):
            raise ValueError(f"{label} found in {name}")
    local_user = os.environ.get("USERNAME", "")
    if len(local_user) >= 4 or local_user and not local_user.isascii():
        if re.search(r"(?<!\w)" + re.escape(local_user) + r"(?!\w)", s, re.I):
            raise ValueError(f"machine user identifier found in {name}")
    if name.endswith(".json"):
        check_numbers(json.loads(s, object_pairs_hook=unique_object))
    if name.endswith(".jsonl"):
        for line in s.splitlines():
            check_numbers(json.loads(line, object_pairs_hook=unique_object))
    if name.endswith(".md"):
        for target in re.findall(r"\[[^\]\n]+\]\(([^()\s]+)\)", s):
            if target.startswith(("https://", "http://", "#")):
                continue
            linked = (ROOT / name).parent / target.partition("#")[0]
            if not linked.is_file():
                raise ValueError(f"missing link in {name}: {target}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-manifest", action="store_true")
    args = parser.parse_args()
    lines = []
    for path in sorted(ROOT.rglob("*")):
        if not path.is_file() or path.name == MANIFEST:
            continue
        name = path.relative_to(ROOT).as_posix()
        if path.suffix not in {".md", ".py", ".lean", ".json", ".txt", ".jsonl"} and path.name not in {"lean-toolchain", ".gitattributes"}:
            raise ValueError("unexpected artifact: " + name)
        if path.is_symlink() or path.stat().st_size > 25 * 1024 ** 2:
            raise ValueError("external or large artifact: " + name)
        data = path.read_bytes()
        scan_text(name, data)
        lines.append(f"{hashlib.sha256(data).hexdigest()}  {name}\n")
    manifest = "".join(lines).encode()
    path = ROOT / MANIFEST
    if args.write_manifest:
        path.write_bytes(manifest)
    elif path.read_bytes() != manifest:
        raise SystemExit("checksum or file inventory mismatch")
    print(f"Verified {len(lines)} files; privacy and non-finite hits: 0.")


if __name__ == "__main__":
    main()
