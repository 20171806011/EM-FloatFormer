"""Verify the decoded corpora against the published Stage 9A byte inventory."""
import argparse
import hashlib
import json
from pathlib import Path


def sha256(path):
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for block in iter(lambda: handle.read(2**20), b""):
            digest.update(block)
    return digest.hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data_root", type=Path)
    args = parser.parse_args()
    inventory = json.loads(Path(__file__).with_name("inputs.json").read_text(encoding="utf-8"))
    for row in inventory["files"]:
        path = args.data_root / row["name"]
        if path.stat().st_size != row["bytes"] or sha256(path) != row["sha256"]:
            raise SystemExit("Input changed: " + row["name"])
    print(f"Verified {len(inventory['files'])} input files.")


if __name__ == "__main__":
    main()
