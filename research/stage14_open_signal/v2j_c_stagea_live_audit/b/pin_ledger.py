"""Calculate the *expected* pinned E1 cuda:0 parameter ledger without loading weights."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys

PINS = {
    "header1.json": "f46b4aa8c303583fedfb3780fd2a3b981300ee9cad9bc624999bac343e799fd7",
    "header2.json": "270d6faae3bc0e1642498e5ef12d222429a666c781022fb891302e42361b9d66",
    "mtp_candidate.json": "9d00d7c67eeeee0025a2d638ef40b13f7918d1af4008a237500fb2a20a911882",
    "qwen.complete.lock.json": "878db28c8d38b9e2fa1489d408ea3e86ba1f9ed8494e65eb4136958d122041b1",
    "stream.receipt.json": "8ff5cc96de5a17688e2753c858c70ac97791b6bb3d29e00d63dca53f946952b0",
}


def ensure(ok):
    if not ok:
        raise ValueError("unmatched pinned E1 record")


def read(root, name):
    path = Path(root)/name
    ensure(not path.is_symlink() and path.is_file() and path.stat().st_size < 100_000)
    body = path.read_bytes()
    ensure(sha256(body).hexdigest() == PINS[name])
    return json.loads(body)


def expected(e1, stream_dir=None):
    lock = read(e1, "qwen.complete.lock.json")
    data = read(stream_dir or e1, "stream.receipt.json")
    mtp = read(e1, "mtp_candidate.json")
    omit = set(mtp["proposed_exclusions"])
    ensure(len(omit) == 15 and data["revision"] == lock["revision"] == mtp["revision"])
    ledger = {}
    for i, (name, part) in enumerate(sorted(data["shards"].items()), 1):
        header = read(e1, f"header{i}.json")
        header.pop("__metadata__", None)
        ensure(sha256(("\n".join(sorted(header))+"\n").encode()).hexdigest() == part["sorted_names_sha256"])
        ensure(part["whole_file_sha256"] == lock["files"][name]["sha256"] and part["name"] == name)
        for key, src in zip(sorted(header), part["per_key_sha256"], strict=True):
            ensure(key not in ledger)
            row = dict(header[key], shard=name, source_sha256=src)
            if key in omit:
                row.update(route="excluded", runtime_key=None)
            else:
                dst = src if row["dtype"] == "BF16" else part["f32_expected_bf16"][key]
                row.update(route=row["dtype"]+"->BF16", runtime_key=key, runtime_sha256=dst,
                           frozen=True, device="cuda:0")
            ledger[key] = row
    routes = Counter(row["route"] for row in ledger.values())
    ensure(routes == {"excluded":15, "BF16->BF16":675, "F32->BF16":48})
    sig = sha256(json.dumps(ledger, sort_keys=True, separators=(",",":")).encode()).hexdigest()
    return dict(scope="EXPECTED_ONLY_NOT_LOADED", device="cuda:0", ledger_sha256=sig, routes=routes,
                revision=data["revision"], source_files=PINS, parameters=len(ledger)-15)


if __name__ == "__main__":
    if len(sys.argv) not in (2,3):
        raise SystemExit("pin_ledger.py E1_DIR [SEPARATE_STREAM_DIR]")
    print(json.dumps(expected(*sys.argv[1:]), indent=2, sort_keys=True))
