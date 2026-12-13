"""A2 synthetic-only lock: recover exactly 53 verified source files, never archives."""
from __future__ import annotations
import hashlib
import json
import os
from pathlib import Path

ROOT = Path(__file__).resolve().parent
BASE = ROOT / "_base"
HEAD = "51d194876ac71d5f1c89833770cd68c8719ac413"
ORIGIN = "1619bded35762e98aa66f8712908e0dc6be211cf"
MANIFEST = "6b0fd9fbd9c9f811da12504a7cf83099583cad7f4462a54918adcbb8afb689fc"
BASIS = "2889b0ad72c8450eae1007ef569ff5010d4dcd6a5c5e9df5a3b9e320a14afece"
ARCHIVE = "research/stage14_open_signal/v2j_a_guarded_archive"
R5 = ("linux_control.py", "linux_distribution.py", "linux_guard.py", "linux_compute.py",
      "linux_run.py", "linux_validate.py", "linux_smoke.py", "v2j_associations.py")
R2 = ("v2j_a.py", "v2j_contract.py", "v2j_compute.py", "v2j_validate.py", "source_sha256.json")
EXECUTABLE = ("materialize_a2.py", "linux_run.py", "coordinate_only.py",
              "synthetic_path.py", "verify_a2.py")


def need(value, message):
    if not value:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def regular(p):
    need(p.is_file() and not p.is_symlink() and p.resolve() == p.absolute()
         and p.stat().st_nlink == 1, "not a regular source")
    return p


def code_root(root=ROOT):
    return {name: sha(regular(root / name).read_bytes()) for name in EXECUTABLE}


def manifest(data):
    need(sha(data) == MANIFEST, "incorrect pinned source manifest")
    m = json.loads(data)
    need(m["head"] == ORIGIN and len(m["sources"]) == 40, "source count or pin")
    return m["sources"]


def content_digest(records):
    return sha(json.dumps(records, sort_keys=True, separators=(",", ":")).encode())


def require_base(folder=BASE):
    need(folder.resolve() == folder.absolute() and folder.is_dir(), "expected isolated runtime")
    files = set()
    for p in folder.rglob("*"):
        need(not p.is_symlink(), "linked runtime member")
        if not p.is_dir():
            files.add(regular(p).relative_to(folder).as_posix())
    src = manifest(regular(folder / R2[-1]).read_bytes())
    expected = {*R5, *R2} | {"src/" + k for k in src}
    need(files == expected, "unexpected runtime inventory")
    hashes = {k: sha(regular(folder / k).read_bytes()) for k in files}
    need(content_digest(hashes) == BASIS, "runtime content drift")
    return hashes


def assemble(repo, archive, dest):
    import subprocess
    need(repo.resolve() == repo.absolute() and archive.resolve() == archive.absolute()
         and dest.resolve() == dest.absolute(), "linked or ambiguous root")
    need(not dest.exists() and not dest.is_symlink() and not dest.is_relative_to(repo)
         and not dest.is_relative_to(archive), "a new external runtime is required")
    for folder in (dest, *dest.parents):
        marker = folder / ".git"
        if marker.exists() or marker.is_symlink():
            need(marker == Path("/tmp/.git") and marker.is_dir() and
                 not marker.is_symlink() and not list(marker.iterdir()), "runtime inside Git")
        need(not ((folder / "HEAD").exists() and (folder / "objects").is_dir()
                  and (folder / "refs").is_dir()), "bare repository")
    # No lazy fetch, user Git settings, shell or remotes. Query only the explicit tree entries.
    def git(*args):
        cmd = ["git", "--no-lazy-fetch", "--no-replace-objects", "--no-optional-locks",
               "--literal-pathspecs", "-C", str(repo), "-c", "protocol.allow=never",
               "-c", "core.fsmonitor=false", "-c", "core.hooksPath=/dev/null", *args]
        env = {"PATH": os.environ["PATH"], "GIT_CONFIG_NOSYSTEM": "1",
               "GIT_CONFIG_GLOBAL": "/dev/null", "GIT_NO_LAZY_FETCH": "1",
               "GIT_TERMINAL_PROMPT": "0", "GIT_NO_REPLACE_OBJECTS": "1"}
        return subprocess.run(cmd, check=True, capture_output=True, env=env, timeout=30).stdout

    source = manifest(regular(archive / "runner_2r" / R2[-1]).read_bytes())
    local = {name: group + "/" + name for group, names in
             (("linux_r5", R5), ("runner_2r", R2)) for name in names}
    paths = {k: ARCHIVE + "/" + v for k, v in local.items()}
    paths.update({"src/" + k: k for k in source})
    tree = {}
    for row in git("ls-tree", "-r", "-z", HEAD, "--", *paths.values()).split(b"\0"):
        if row:
            desc, path = row.decode().split("\t")
            mode, kind, oid = desc.split()
            need(kind == "blob" and mode in ("100644", "100755") and path not in tree,
                 "unexpected pinned entry")
            tree[path] = oid
    need(len(tree) == 53 and set(tree) == set(paths.values()), "incomplete pin")
    material = {}
    for name, path in paths.items():
        if name in local:
            raw = regular(archive / local[name]).read_bytes()
        else:
            info = source[path]
            need(info["git_blob"] == tree[path], "protocol source changed")
            raw = git("cat-file", "blob", tree[path])
            need(sha(raw) == info["sha256_lf"], "unaligned source bytes")
        need(hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest() == tree[path],
             "not the pinned blob")
        if name not in local and sha(raw) != info["sha256"]:
            # Restore the archived source file's original line endings only.
            raw = raw.replace(b"\n", b"\r\n")
            need(sha(raw) == info["sha256"], "missing original file representation")
        material[name] = raw
    need(content_digest({k: sha(v) for k, v in material.items()}) == BASIS, "source lock drift")
    os.umask(0o077)
    dest.mkdir(mode=0o700, exist_ok=False)
    for name in EXECUTABLE:
        (dest / name).write_bytes(regular(ROOT / name).read_bytes())
    for name, value in material.items():
        out = dest / "_base" / name
        out.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
        out.write_bytes(value)
    require_base(dest / "_base")
    need(code_root(dest) == code_root(), "copy mismatch")
    return dict(head=HEAD, base_files=53, numerical_sources=40, history_files=0,
                basis_sha256=BASIS, entry_sha256=code_root())


if __name__ == "__main__":
    import argparse
    p = argparse.ArgumentParser(description=__doc__)
    for k in ("repo", "archive", "dest"):
        p.add_argument("--" + k, type=Path, required=True)
    print(json.dumps(assemble(**vars(p.parse_args())), sort_keys=True))
