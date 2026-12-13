"""Materialize a sealed, archive-free A3 worker next to (not inside) its dependencies."""
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
A2 = "36f4b5a93e40e9df96e95db9e083abde9941d343"
BIND = {
    "admission/materialize_a2.py": "3ed9a5b4b4b37a0f6b7e55d4bc24075a960cd89b85c99ff858303c203d33ceab",
    "admission/coordinate_only.py": "873847ec718a5e712c254ca77244ebdeb4a6f0e00c39aaf556accf7a247eced5",
    "admission/synthetic_path.py": "812da20aeacab2a336426ac3a59daecc8fda1559d1f7e17854f3bba2f823f1df",
    "basis/basis.py": "209ac7b33100786378e50a44243e43724be63b031a70a900dc08ae70f5d44974",
    "basis/trace_linux.json": "5afed26f8a544a0b7a6da9cedfb145ba81c6478103f7cb3bfe934832deb90f89",
}
PROGRAMS = ("assemble.py", "linux_run.py", "native.py", "logical.json", "PROTOCOL.md")
FIXED = ("pairs", "seed", "split", "signature_disjoint", "interval_columns_10_14_exact_zero",
         "timing_meta_equal", "phase_power_equal")
DERIVED = ("sha256_x", "coord_sha256", "H_sha256", "bf16_Ut_inverse")
LINUX_U = "3f454bffa0909bb69ce85051eddca124db06007087d7ba40ed700564821cdaac"


def need(condition, message):
    if not condition:
        raise ValueError(message)


def read(p):
    need(p.is_file() and not p.is_symlink() and p.resolve() == p.absolute()
         and p.stat().st_nlink == 1, "nonregular file")
    return p.read_bytes()


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def hashes(folder=ROOT):
    return {name: sha(read(folder/name)) for name in PROGRAMS}


def imports(folder=ROOT):
    for key, pin in BIND.items():
        need(sha(read(folder/Path(key).name)) == pin, "unexpected A2 helper: " + key)
    top = set(PROGRAMS) | {Path(k).name for k in BIND} | {"_base"}
    need(set(p.name for p in folder.iterdir()) == top, "unrecognized worker dependency")
    sys.path.insert(0, str(folder))
    import materialize_a2 as a
    need(a.ROOT == folder and a.BASIS == "2889b0ad72c8450eae1007ef569ff5010d4dcd6a5c5e9df5a3b9e320a14afece",
         "wrong base digest")
    a.require_base()
    sys.path.insert(1, str(a.BASE))
    return a


def expected_keys(c, ep, key):
    keys = list(FIXED)
    if key != c.TRAIN:
        keys.extend(("targets", "strata", "templates"))
    if ep in (c.A, c.P):
        keys.append("roles" if key == c.TRAIN else "earlier_first")
    return keys


def design(c, history):
    # Historical endpoint scores/arm arrays never become part of this projection.
    m = c.parse(read(c.HERE/"source_sha256.json"))
    result = dict(pin=c.PIN, numerical_manifest_sha256=c.MANIFEST,
                  archive_sha256={}, slices={})
    for fname, allowed in ((c.SCREEN, (c.T, c.F, c.A, c.P)), (c.CONFIRM, (c.A, c.P))):
        raw = read(history/fname)
        result["archive_sha256"][fname] = c.verify_bytes(fname, m["history"][fname], raw, True)
        endpoints = c.parse(raw)["endpoints"]
        need(set(endpoints) == set(allowed), "archive endpoint drift")
        for ep in allowed:
            rows = endpoints[ep]["slices"]
            need(set(rows) == {c.TRAIN, *c.SPLITS[ep]}, "archive slice drift")
            for key, info in rows.items():
                columns = expected_keys(c, ep, key)
                need(set(info) == set(columns) | set(DERIVED[:3 if key == c.TRAIN else 4]),
                     "unclassified historical field")
                # Do not import any legacy x, coordinate, sketch, inverse or score byte.
                pins = {k: c.fingerprint(info[k]) for k in columns}
                prior = result["slices"].setdefault(ep + "/" + key, pins)
                need(prior == pins, "screen vs confirm logical mismatch")
    need(len(result["slices"]) == 13, "slice coverage")
    return result


def assemble(r5, a2, out):
    need(sys.flags.isolated and sys.flags.no_site and sys.dont_write_bytecode
         and sys.pycache_prefix == "/dev/null", "use -I -S -B -X pycache_prefix=/dev/null")
    for p in (r5, a2, out, ROOT):
        need(p.is_absolute() and p.resolve() == p, "linked or relative path")
    for src in (r5, a2, ROOT):
        need(not out.is_relative_to(src), "external destination required")
    for p in (out, *out.parents):
        mark = p/".git"
        need(not mark.is_symlink() and (not mark.exists() or
             (mark == Path("/tmp/.git") and mark.is_dir() and not list(mark.iterdir()))),
             "destination inside Git")
    out.mkdir(mode=0o700)
    for name, pin in BIND.items():
        contents = read(a2/name)
        need(sha(contents) == pin, "A2 pin " + name)
        (out/Path(name).name).write_bytes(contents)
    sys.path.insert(0, str(out))
    import materialize_a2 as a
    base = out/"_base"
    base.mkdir()
    names = (*a.R5, *a.R2, *("src/" + k for k in a.manifest(read(r5/"source_sha256.json"))))
    for name in names:
        target = base/name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(read(r5/name))
    need(len(a.require_base()) == 53, "base inventory")
    sys.path.insert(1, str(base))
    import v2j_contract as c
    logical = design(c, r5/"history")
    need(c.canonical(logical) == c.canonical(c.parse(read(ROOT/"logical.json"))), "logical pin drift")
    for name in PROGRAMS:
        (out/name).write_bytes(read(ROOT/name))
    imports(out)
    need(hashes(out) == hashes(), "worker drift")
    print(c.fingerprint(hashes(out)))


if __name__ == "__main__":
    if len(sys.argv) != 4:
        raise SystemExit("assemble.py R5 A2 NEW_CONTROLLER (canonical absolute paths)")
    assemble(*(Path(x) for x in sys.argv[1:]))
