"""Read-only A2 archival witness. No new run, historical admission or tolerant regrading."""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import re
import stat
import sys
from types import ModuleType

SEAL = "15106e58417a7a701a85b72344d3747b01c1ddb9c23e2369d14920286e10f1de"
RECEIPT = "180bb525bebfea3f65907ee1bc41a0cd4ea8f2cdd6b41462e8dc0a19861a435f"
REPORT = "synthetic_parity.json"
FILES = {"README.md", "coordinate_only.py", "linux_run.py", "materialize_a2.py",
         "offline_tests.txt", REPORT, "synthetic_path.py", "test_offline.py", "verify_a2.py"}
LOAD_HASHES = {"materialize_a2.py": "3ed9a5b4b4b37a0f6b7e55d4bc24075a960cd89b85c99ff858303c203d33ceab",
               "verify_a2.py": "52cb6299601f3fdd6b8fb8044bfcb8bbf88a6b8fddb19cbe26fa182f5ebb9c92"}
CODE = FILES - {"README.md", "offline_tests.txt", REPORT, "test_offline.py"}
MAX_BYTES = 65_536
# Batch-first width 64, four queries, 17 coordinates, one scalar output; no coord bias.
# Pool queries / token linear / coordinate linear / 3 LayerNorms / 2 MHA / MLP+norm.
SIZES = ([4*64, 64*2560, 64, 64*17] + [64]*6 + [3*64*64, 3*64, 64*64, 64]*2
         + [128*4*64, 128, 128, 128, 128, 1])
GRID = {"full116/fp32", "full116/bf16", "first92/fp32", "first92/bf16"}
ZERO = {"historical_fits", "optimizer_updates", "completed_optimizers", "checkpoint_reads",
        "synthetic_steps"}
ADAM = "adam_first_adaptive_term_discrepancy"
REPORT_PATH = ("worker", "report")
RESTRICTED = {"selected_arm", "phase3a_admitted", "historical_updates", "permit",
              "independent_parent_confirmation", "checkpoint_sha256", "endpoints",
              "fit", "fits", "scores", "training", "admission", "pre_admission"}


class Reject(ValueError):
    pass


def require(ok, reason):
    if not ok:
        raise Reject(reason)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def canonical(obj):
    return json.dumps(obj, sort_keys=True, allow_nan=False, separators=(",", ":")).encode()


def parse(blob):
    require(type(blob) is bytes and 0 < len(blob) <= MAX_BYTES, "JSON size")
    def object_pairs(items):
        result = dict(items)
        require(len(items) == len(result), "duplicate JSON key")
        return result
    def number(token):
        n = float(token)
        require(math.isfinite(n), "nonfinite JSON number")
        return n
    try:
        return json.loads(blob.decode("utf-8"), object_pairs_hook=object_pairs,
                          parse_constant=number, parse_float=number)
    except Reject:
        raise
    except (ValueError, RecursionError) as exc:
        raise Reject("malformed JSON") from exc


def read_regular(path):
    path = Path(path).absolute()
    require(path.resolve(strict=True) == path and not path.is_symlink(), "ambiguous file path")
    st = path.lstat()
    require(stat.S_ISREG(st.st_mode) and st.st_nlink == 1 and 0 < st.st_size <= MAX_BYTES,
            "nonregular or oversized file")
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_CLOEXEC | os.O_NONBLOCK)
    with os.fdopen(fd, "rb") as f:
        require(os.path.samestat(st, os.fstat(fd)), "file identity changed")
        data = f.read(MAX_BYTES + 1)
        for now in (os.fstat(fd), path.lstat()):
            require(os.path.samestat(st, now) and now.st_ctime_ns == st.st_ctime_ns and
                    now.st_nlink == 1 and len(data) == st.st_size == now.st_size, "file changed")
    return data


def read_release(root):
    root = Path(root).absolute()
    require(root.is_dir() and root.resolve(strict=True) == root and
            {p.name for p in root.iterdir()} == FILES | {"SHA256SUMS"}, "release inventory")
    manifest = read_regular(root / "SHA256SUMS")
    require(sha(manifest) == SEAL, "untrusted release manifest")
    expected = {name: digest for digest, name in
                (row.split("  ") for row in manifest.decode("ascii").splitlines())}
    require(set(expected) == FILES and expected[REPORT] == RECEIPT, "release pin mismatch")
    data = {name: read_regular(root / name) for name in FILES}
    require({name: sha(raw) for name, raw in data.items()} == expected, "changed release member")
    return data


def frozen_verifier(sources):
    """Compile only the two independently SHA-pinned standard-library sources, never a .pyc.

    Use the same immutable byte snapshots for the base verification and the strict checks.
    Do not import the numerical controller or call the generator.
    """
    require(all(sha(sources[k]) == digest for k, digest in LOAD_HASHES.items()),
            "untrusted verifier code")
    saved = sys.path[:]
    name = "materialize_a2"
    old = sys.modules.get(name)
    try:
        def module(key):
            obj = ModuleType(key)
            obj.__file__ = key + ".py"
            exec(compile(sources[obj.__file__], obj.__file__, "exec"), obj.__dict__)
            return obj
        sys.modules[name] = module(name)
        return module("verify_a2")
    finally:
        sys.path[:] = saved
        if old is None:
            sys.modules.pop(name, None)
        else:
            sys.modules[name] = old


def schema(actual, frozen, path=()):
    """Closed, recursively typed schema derived only from the pinned receipt, never the candidate."""
    where = ".".join(map(str, path)) or "root"
    require(type(actual) is type(frozen), "wrong JSON type: " + where)
    if type(frozen) is dict:
        for k in actual:
            require(type(k) is str, "non-string key")
            if k in RESTRICTED or k.startswith("historical_"):
                require(path == REPORT_PATH and k in {"historical_admission", "historical_fits"},
                        "forbidden claim: " + where)
            if k in ZERO:
                require(path == REPORT_PATH and type(actual[k]) is int and actual[k] == 0,
                        "invalid no-update counter: " + where)
            if k == "historical_admission":
                require(actual[k] is False, "invalid historical promotion")
            if k == "permit_sha256":
                require(path == ("execution_audit",) and actual[k] is None, "unexpected permit")
        require(actual.keys() == frozen.keys(), "extra or missing fields: " + where)
        for key in frozen:
            schema(actual[key], frozen[key], path + (key,))
    elif type(frozen) is list:
        require(len(actual) == len(frozen), "wrong number of rows: " + where)
        for i, (given, ref) in enumerate(zip(actual, frozen, strict=True)):
            schema(given, ref, path + (i,))
    elif type(frozen) is float:
        require(math.isfinite(actual) and actual >= 0, "invalid measurement: " + where)
    elif type(frozen) is int:
        require(0 <= actual < 2**63, "invalid integer: " + where)
    elif type(frozen) is str and re.fullmatch("[0-9a-f]{64}", frozen):
        require(re.fullmatch("[0-9a-f]{64}", actual), "bad SHA-256: " + where)


def numerical_structure(doc):
    report = doc["worker"]["report"]
    require((len(SIZES), sum(SIZES)) == (24, 232193), "probe decomposition")
    require(set(report["precision"]) == GRID and
            {len(report[k]) for k in ("legacy", "repaired")} == {2} and
            len(report["repaired_absorptions"]) == 3 and len(report["negatives"]) == 14 and
            len(report["resources"]) == 8, "incomplete coverage")
    outputs = []
    for key, row in report["precision"].items():
        require(row["tensors"] == len(SIZES) and row["trainable_parameters"] == sum(SIZES),
                "wrong parameter inventory: " + key)
        require(row["length"] == (116 if key.startswith("full116/") else 92)
                and row["batch"] == 128, "shape mismatch: " + key)
        require(type(row[ADAM]) is float and math.isfinite(row[ADAM]) and row[ADAM] > 0.1,
                "invalid Adam diagnostic: " + key)
        outputs.extend(row["logits_sha256"])
    require(len(outputs) == len(set(outputs)) == 8, "reused output digest")
    audit = doc["execution_audit"]
    cpus = audit["affinity"]
    require(cpus == sorted(set(cpus)) and len(cpus) == 4 and
            audit["filter_count_after"] == audit["filter_count_before"] + 1 and
            audit["seccomp_api"] >= 3, "native guard inventory")
    require(audit["max_rss_bytes"] >= doc["worker"]["native_resources"]["max_rss_bytes"],
            "unaccounted peak RSS")


class Witness:
    """Acceptance is for the originally sealed artifact only. No authority to approve a new run."""
    def __init__(self, release):
        data = read_release(release)
        self.base = frozen_verifier(data)
        self.code = {k: sha(data[k]) for k in CODE}
        self.original = data[REPORT]

    def inspect(self, doc):
        # Semantic checks intentionally precede the final immutable-byte check.
        ref = parse(self.original)
        schema(doc, ref)
        numerical_structure(doc)
        try:
            counts = self.base.verify(doc, self.code)
        except (AssertionError, KeyError, TypeError, ValueError, IndexError, OverflowError) as exc:
            raise Reject("original A2 acceptance failed") from exc
        require(canonical(doc["worker"]["report"]) == canonical(ref["worker"]["report"]),
                "changed sealed numerical or resource evidence")
        require(canonical(doc) == canonical(ref), "changed sealed provenance or execution metadata")
        return counts

    def accept(self, blob):
        outcome = self.inspect(parse(blob))
        require(sha(blob) == RECEIPT and blob == self.original, "different sealed wire bytes")
        return dict(**outcome, tensors_per_case=len(SIZES), parameters_per_case=sum(SIZES),
                    scope="A2_SYNTHETIC_ARCHIVE_ONLY", original_check=True,
                    release_sha256=SEAL, receipt_sha256=RECEIPT)


def main():
    require(sys.flags.isolated and sys.flags.no_site and sys.dont_write_bytecode and __debug__,
            "use python -I -S -B")
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--release", type=Path, required=True)
    parser.add_argument("--receipt", type=Path)
    args = parser.parse_args()
    checker = Witness(args.release)
    blob = checker.original if args.receipt is None else read_regular(args.receipt)
    print(json.dumps(checker.accept(blob), sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, RuntimeError) as exc:
        print("REJECT: " + (str(exc) if isinstance(exc, Reject) else type(exc).__name__), file=sys.stderr)
        raise SystemExit(2)

