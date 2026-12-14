"""Offline package check. No imports from candidate wheels, installation or launch.

Without arguments, check CPU versions/metadata and candidate dependency closure.
--torch-metadata accepts the public pinned CUDA torch METADATA file by itself.
--wheelhouse is for a separately provisioned, isolated set of exactly 60 wheels.
None of these options establishes the kernel dispatch or driver in a real run.
"""
from collections import Counter
from email.parser import BytesParser
from email.policy import default
import argparse
import hashlib
from importlib.metadata import distribution
import json
import os
from pathlib import Path
import sys
import tempfile
from zipfile import ZipFile

from packaging.requirements import Requirement
from packaging.specifiers import SpecifierSet
from packaging.utils import canonicalize_name
from packaging.version import Version

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import anchors
from anchors import require, PAIRED

PY = "3.12.16"
ENV = dict(python_version="3.12", python_full_version=PY, implementation_version=PY,
           implementation_name="cpython", os_name="posix", platform_system="Linux",
           platform_machine="x86_64", sys_platform="linux", platform_python_implementation="CPython")
MAX_METADATA = 4 << 20


def metadata(raw, name, version):
    require(0 < len(raw) <= MAX_METADATA, "missing or oversized metadata")
    info = BytesParser(policy=default).parsebytes(raw)
    require(not info.defects and len(info.get_all("Name", [])) == 1 and
            len(info.get_all("Version", [])) == 1 and len(info.get_all("Requires-Python", [])) <= 1,
            "ambiguous wheel header")
    require(canonicalize_name(str(info["Name"])) == name and
            Version(str(info["Version"])) == Version(version) and
            PY in SpecifierSet(str(info.get("Requires-Python", ""))), "wrong wheel identity/interpreter")
    return [Requirement(str(d)) for d in info.get_all("Requires-Dist", [])]


def archive(path, name, pin):
    # Same descriptor for the full digest and zip lookup. Never extract.
    require(path.name == pin["wheel"] and path.is_file() and not path.is_symlink(), "wheel path")
    with path.open("rb") as fh:
        before = os.fstat(fh.fileno())
        require(before.st_nlink == 1 and before.st_size == pin.get("bytes", before.st_size)
                and hashlib.file_digest(fh, "sha256").hexdigest() == pin["sha256"], "wheel pin")
        fh.seek(0)
        with ZipFile(fh) as z:
            items = [a for a in z.infolist() if a.filename.endswith(".dist-info/METADATA")]
            require(len(items) == 1 and items[0].filename.count("/") == 1 and
                    items[0].file_size <= MAX_METADATA, "ambiguous metadata")
            raw = z.read(items[0])
        after = os.fstat(fh.fileno())
        require(before.st_mtime_ns == after.st_mtime_ns and before.st_ctime_ns == after.st_ctime_ns
                and before.st_size == after.st_size, "wheel changed during measurement")
        if "metadata_sha256" in pin:
            require(hashlib.sha256(raw).hexdigest() == pin["metadata_sha256"], "METADATA pin")
        return metadata(raw, name, pin["version"])


def checked_graph(graph, pins, roots):
    # Propagate extras from the dependency roots, not from the recorded target list.
    active, extras = {}, {name: {""} for name in roots}
    changed = True
    while changed:
        changed = False
        for name, selected in list(extras.items()):
            deps = [r for r in graph[name] if r.marker is None or
                    any(r.marker.evaluate({**ENV, "extra": x}) for x in selected)]
            active[name] = Counter(deps)
            for r in deps:
                child = canonicalize_name(r.name)
                require(not r.url and child in pins and Version(pins[child]["version"]) in r.specifier,
                        "dependency escape or version conflict: " + name)
                updated = extras.get(child, set()) | {""} | set(r.extras)
                if updated != extras.get(child):
                    extras[child] = updated
                    changed = True
    require(set(active) == set(pins), "orphan wheel")
    for name, counts in active.items():
        expected = Counter(map(Requirement, pins[name]["active_requirements"]))
        require(counts == expected, "active dependency drift: " + name)
    return sum(sum(row.values()) for row in active.values())


def selftest():
    sample = b"Metadata-Version: 2.4\nName: xyz\nVersion: 1\nRequires-Python: >=3.12\n\n"
    with tempfile.TemporaryDirectory() as tmp:
        p = Path(tmp) / "xyz-1-py3-none-any.whl"
        def make(extra):
            with ZipFile(p, "w") as z:
                z.writestr("xyz-1.dist-info/METADATA", sample)
                if extra:
                    z.writestr("other-1.dist-info/METADATA", sample)
            return dict(wheel=p.name, version="1", sha256=hashlib.sha256(p.read_bytes()).hexdigest())
        pin = make(False)
        require(archive(p, "xyz", pin) == [], "fixture metadata")
        for changed in (pin | {"sha256": "0"*64}, pin | {"version": "2"}, None):
            try:
                archive(p, "xyz", changed or make(True))
            except ValueError:
                continue
            raise ValueError("fixture negative accepted")
    return 3


def audit(wheelhouse=None, torch_metadata=None):
    config = PAIRED / "qwen.complete.lock.json"
    candidate = PAIRED / "wheels.candidate.json"
    cpu = anchors.BASE / "v2j_c_cpu_cache_fork/host/requirements-cpu.lock"
    for p in (config, candidate, cpu):
        anchors.verified(p)
    require(sys.version.split()[0] == PY, "CPU interpreter")
    roots = set(json.loads(config.read_bytes())["native_versions"])
    pins = json.loads(candidate.read_bytes())["wheels"]
    actual = {}
    for line in cpu.read_text().splitlines():
        alias, version = line.split("==")
        name = canonicalize_name(alias)
        d = distribution(name)
        require(name not in actual and d.version == version, "CPU version pin: " + name)
        actual[name] = d
    require(len(pins) == 60 and len(actual) == 38, "pin set size")
    graph = {k: list(map(Requirement, row["active_requirements"])) for k, row in pins.items()}
    overlaps = set(actual) - {"torch"}
    for name in overlaps:
        f = actual[name].read_text("METADATA")
        require(f is not None and name in pins, "missing CPU metadata")
        graph[name] = metadata(f.encode(), name, pins[name]["version"])
    if torch_metadata is not None:
        b = torch_metadata.read_bytes()
        require(hashlib.sha256(b).hexdigest() == pins["torch"]["metadata_sha256"], "torch metadata pin")
        graph["torch"] = metadata(b, "torch", pins["torch"]["version"])
    require(checked_graph(graph, pins, roots) == 86, "edge count")
    count = 0
    if wheelhouse is not None:
        require(wheelhouse.is_dir() and not wheelhouse.is_symlink() and
                {p.name for p in wheelhouse.iterdir()} == {v["wheel"] for v in pins.values()},
                "require isolated exact wheelhouse")
        binaries = {k: archive(wheelhouse / p["wheel"], k, p) for k, p in pins.items()}
        require(checked_graph(binaries, pins, roots) == 86, "native edge count")
        count = len(binaries)
    return dict(cpu_distributions=len(actual), installed_metadata_overlap=len(overlaps),
                native_torch_metadata_checked=torch_metadata is not None or count == 60,
                candidate_wheels=len(graph), candidate_active_edges=86, native_wheel_bytesets_verified=count,
                archive_negatives=selftest(), driver_verified=False, actual_kernel_verified=False,
                launch="NO_LAUNCH")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--wheelhouse", type=Path)
    p.add_argument("--torch-metadata", type=Path)
    print(json.dumps(audit(**vars(p.parse_args())), indent=2, sort_keys=True))
