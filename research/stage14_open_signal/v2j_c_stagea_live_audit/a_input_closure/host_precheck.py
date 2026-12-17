"""Offline 4B staging inventory only. Does not import Torch or read tensor payloads."""
import argparse
from pathlib import Path
import json
import stat
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from g2_preflight import PARENT_LOCK, PARENT_REF, blob, need, under

MIN_MEMORY=16*2**30
DISK_RESERVE=1536*2**20


def check(prior, snapshot=None):
    need(blob(prior/"SHA256SUMS")==PARENT_LOCK, "prior manifest")
    entries = dict((name,digest) for digest,name in (
        line.split("  ",1) for line in (prior/"SHA256SUMS").read_text().splitlines()))
    wanted = ("e1/qwen.complete.lock.json","e1/stream.receipt.json")
    for name in wanted:
        need(blob(under(prior,name))==entries[name], "prior bytes")
    pins = json.loads((prior/wanted[0]).read_bytes())
    stream = json.loads((prior/wanted[1]).read_bytes())
    info = dict(parent_ref=PARENT_REF,status="BLOCKED_NO_LAUNCH",stage_C="NOT_EVALUATED",
                network=False,gpu_used=False,real_4b_loaded=False,host_parameters_consumed=0,
                optimizer_steps=0,prior_stream_sha256=entries[wanted[1]],
                prior_whole_shards_verified=len(stream["shards"]),
                prior_f32_conversion_tensors=stream["cpu_cast_probe"]["keys"],
                current_payload_bytes_read=0, hosted_material_directory_provided=snapshot is not None,
                expected_file_count=len(pins["files"]), staging_size_bytes=sum(p["bytes"] for p in pins["files"].values()))
    info["linux_memory_estimate_bytes"] = int(next(
        line.split()[1] for line in Path("/proc/meminfo").read_text().splitlines()
        if line.startswith("MemAvailable:")))*1024
    info["required_CPU_staging_bytes"] = MIN_MEMORY
    if info["linux_memory_estimate_bytes"] < MIN_MEMORY:
        info["normal_CPU_staging"] = "MEMORY_BELOW_PINNED_MINIMUM"
    else:
        info["normal_CPU_staging"] = "MEMORY_ESTIMATE_ONLY"
    import os
    s = os.statvfs(Path.cwd())
    info["available_disk_bytes"] = s.f_bavail*s.f_frsize
    info["download_space_with_reserve"] = info["available_disk_bytes"] >= info["staging_size_bytes"]+DISK_RESERVE
    info["local_snapshot_files_sized"] = 0
    if snapshot is not None:
        need(not snapshot.is_symlink() and snapshot.is_dir() and snapshot.name == pins["revision"],
             "pinned isolated snapshot directory")
        need({p.name for p in snapshot.iterdir()} == set(pins["files"]), "local exact file set")
        for name,pin in pins["files"].items():
            s = under(snapshot,name).lstat()
            need(stat.S_ISREG(s.st_mode) and s.st_size == pin["bytes"] and s.st_nlink==1,
                 "local file identity/length")
        info["local_snapshot_files_sized"] = len(pins["files"])
    return info


if __name__ == "__main__":
    p=argparse.ArgumentParser(allow_abbrev=False,description=__doc__)
    p.add_argument("--prior",type=Path,required=True)
    p.add_argument("--snapshot",type=Path)
    a=p.parse_args()
    try: print(json.dumps(check(a.prior,a.snapshot),sort_keys=True,indent=2))
    except (OSError,ValueError):
        print(json.dumps(dict(status="BLOCKED_NO_LAUNCH",stage_C="NOT_EVALUATED",staged_inventory_valid=False)))
    sys.exit(78)
