"""Generate SHA-256 lock manifest `CHALLENGE_LOCK.json` for OC01-OC05 and PROTOCOL.md."""
from __future__ import annotations

import hashlib
import json
from datetime import datetime, timezone
from pathlib import Path

OC_DIR = Path(__file__).resolve().parent


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> None:
    files = {}
    for rel in sorted(
        [
            "README.md",
            "PROTOCOL.md",
            *[f"OC0{i}/README.md" for i in range(1, 6)],
            *[f"OC0{i}/spec.json" for i in range(1, 6)],
        ]
    ):
        p = OC_DIR / rel
        assert p.is_file(), f"Missing challenge file: {p}"
        files[rel] = {"sha256": sha256_file(p), "bytes": p.stat().st_size}

    lock = {
        "schema": "emff_challenge_lock_v1",
        "frozen_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "lean_toolchain": "leanprover/lean4:v4.36.0",
        "challenge_count": 5,
        "files": files,
    }
    out = OC_DIR / "CHALLENGE_LOCK.json"
    out.write_text(json.dumps(lock, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"CHALLENGE_LOCK_OK: {len(files)} files hashed -> {out}")


if __name__ == "__main__":
    main()
