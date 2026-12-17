"""No network. Replay recorded consistency or recompute directly from a local snapshot."""
from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
if __package__:
    from . import e1_validate as v
    from . import e1_runtime as rt
else:
    sys.path.insert(0, str(HERE))
    import e1_validate as v
    import e1_runtime as rt

need = v.need
BLOCK = 256 * 2**20
RECEIPT = "stream.receipt.json"
PIN = "8ff5cc96de5a17688e2753c858c70ac97791b6bb3d29e00d63dca53f946952b0"


def hex64(s):
    return type(s) is str and re.fullmatch(r"[0-9a-f]{64}", s) is not None


def pack(name, chunks, source, ledger):
    keys = sorted(ledger)
    casts = {k: r["expected_bf16_sha256"] for k, r in ledger.items()
             if r["expected_bf16_sha256"] not in (None, r["source_sha256"])}
    return dict(name=name, ranges_half_open_sha256=chunks, whole_file_sha256=source,
                sorted_names_sha256=v.keys_sha(keys), per_key_sha256=[ledger[k]["source_sha256"] for k in keys],
                f32_expected_bf16=casts, tensor_ledger_digest=v.digest(ledger))


def unpack(entry, rows, name):
    need(entry["name"] == name, "shard identity")
    pin = v.lock()["files"][name]
    need(entry["whole_file_sha256"] == pin["sha256"], "not the pinned whole digest")
    ranges = entry["ranges_half_open_sha256"]
    cursor = 0
    for a, b, h in ranges:
        need(type(a) is type(b) is int and a == cursor and a < b == min(a+BLOCK, pin["bytes"])
             and hex64(h), "range order/coverage")
        cursor = b
    need(cursor == pin["bytes"], "incomplete range coverage")
    keys = sorted(rows)
    need(v.keys_sha(keys) == entry["sorted_names_sha256"], "key order")
    casts = entry["f32_expected_bf16"]
    need(set(casts) == {k for k, r in rows.items() if r["dtype"] == "F32"}, "F32 cast keys")
    ledger = {}
    excluded = set(v.candidate())
    for k, h in zip(keys, entry["per_key_sha256"], strict=True):
        expected = None if k in excluded else casts.get(k, h)
        need(hex64(h) and (expected is None or hex64(expected)), "tensor hash")
        ledger[k] = dict(source_sha256=h, expected_bf16_sha256=expected)
    need(v.digest(ledger) == entry["tensor_ledger_digest"], "ledger integrity")
    return ledger


def cast_probe(f32, rows, ledger):
    """Materialize only the 15,360 source bytes, after whole-shard and tensor checks."""
    rt.setup()
    import torch
    need(len(f32) == 15360, "F32 byte count")
    seen, changed, total = {}, 0, 0
    split = {}
    for k, row in sorted(rows.items()):
        if row["dtype"] != "F32":
            continue
        lo, hi = row["data_offsets"]
        raw = f32[lo:hi]
        need(v.sha(raw) == ledger[k]["source_sha256"], "F32 source digest")
        src = torch.frombuffer(bytearray(raw), dtype=torch.float32).view(row["shape"])
        dst = src.bfloat16()
        actual = dst.view(torch.uint8).numpy().tobytes()
        need(actual == rt.expected_bytes(raw, "F32")
             and v.sha(actual) == ledger[k]["expected_bf16_sha256"], "F32 conversion")
        key = k.split(".linear_attn.")[1]
        same = src.view(torch.int32) == dst.float().view(torch.int32)
        count = int(torch.count_nonzero(~same))
        absolute = (src.double()-dst.double()).abs()
        relative = torch.where(src != 0, absolute/src.double().abs(), 0.)
        stats = split.setdefault(key, dict(elements=0, changed=0, tensors_changed=0,
                                            max_abs=0., max_rel_nonzero=0.))
        stats["elements"] += src.numel()
        stats["changed"] += count
        stats["tensors_changed"] += int(count > 0)
        stats["max_abs"] = max(stats["max_abs"], absolute.max().item())
        stats["max_rel_nonzero"] = max(stats["max_rel_nonzero"], relative.max().item())
        changed += count
        total += src.numel()
        seen[k] = v.sha(actual)
    need(total == 3840 and len(seen) == 48, "F32 coverage")
    return dict(cpu_torch=str(torch.__version__), keys=len(seen), elements=total, by_suffix=split,
                changed_after_roundtrip=changed, source_bytes_sha256=v.sha(f32),
                target_map_sha256=v.digest(seen), all_match_integer_rne=True)


def local_shard(path, stamps, name, header):
    """Independently recompute all chunk hashes and tensor routes from local material."""
    size = stamps[name][2]
    chunks, ledger = [], {}
    excluded = set(v.candidate())
    h = sha256()
    with v.opened(path/name, stamps[name]) as f:
        for a in range(0, size, BLOCK):
            b = min(size, a+BLOCK)
            block = sha256()
            while f.tell() < b:
                data = f.read(min(2**20, b-f.tell()))
                need(data, "short shard")
                h.update(data)
                block.update(data)
            chunks.append([a, b, block.hexdigest()])
        need(h.hexdigest() == v.lock()["files"][name]["sha256"], "local SHA mismatch")
        f.seek(header["payload_start"])
        for k, row in sorted(header["rows"].items(), key=lambda p: p[1]["data_offsets"]):
            lo, hi = row["data_offsets"]
            need(f.tell() == header["payload_start"]+lo, "misaligned tensor")
            source, expected = sha256(), sha256()
            remaining = hi-lo
            while remaining:
                data = f.read(min(2**20, remaining))
                need(data, "short tensor")
                remaining -= len(data)
                source.update(data)
                if k not in excluded:
                    expected.update(rt.expected_bytes(data, row["dtype"]))
            ledger[k] = dict(source_sha256=source.hexdigest(),
                             expected_bf16_sha256=None if k in excluded else expected.hexdigest())
        need(f.tell() == size, "short final interval")
    return pack(name, chunks, h.hexdigest(), ledger)


def verify(record, snapshot=None):
    heads = v.range_headers()
    need(record["model"] == v.MODEL and record["revision"] == v.REVISION, "wrong model")
    need(set(record["shards"]) == set(v.SHARDS), "two shards mandatory")
    ledgers = {name: unpack(record["shards"][name], heads[name]["rows"], name)
               for name in v.SHARDS}
    second = v.SHARDS[1]
    cast = record["cpu_cast_probe"]
    need(cast["keys"] == 48 and cast["elements"] == 3840 and cast["all_match_integer_rne"] is True
         and cast["target_map_sha256"] == v.digest(record["shards"][second]["f32_expected_bf16"]),
         "conversion summary")
    parts = cast["by_suffix"]
    need(set(parts) == {"A_log", "norm.weight"} and
         sum(row["changed"] for row in parts.values()) == cast["changed_after_roundtrip"]
         and sum(row["elements"] for row in parts.values()) == cast["elements"], "cast split")
    if snapshot is not None:
        report, stamps, _ = v._audit(snapshot, True)
        need(heads == report["headers"], "snapshot headers")
        for name in v.SHARDS:
            need(local_shard(snapshot, stamps, name, heads[name]) == record["shards"][name],
                 "physical rehash mismatch")
        with v.opened(snapshot/second, stamps[second]) as f:
            f.seek(heads[second]["payload_start"])
            need(cast_probe(f.read(15360), heads[second]["rows"], ledgers[second]) == cast,
                 "cast result mismatch")
    return dict(v.SCOPE, status="RECEIPT_CONSISTENCY_ONLY" if snapshot is None else "LOCAL_REHASH_AND_CAST",
                archived_shard_bytes=sum(v.lock()["files"][k]["bytes"] for k in v.SHARDS),
                archived_tensor_hashes=sum(map(len, ledgers.values())),
                archived_ranges=sum(len(item["ranges_half_open_sha256"]) for item in record["shards"].values()),
                recomputed_physical_shards=0 if snapshot is None else 2,
                consumed_4b_host_parameters=0, archived_cpu_cast_probe=cast)


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--snapshot", type=Path)
    args = parser.parse_args()
    blob = (HERE/RECEIPT).read_bytes()
    need(v.sha(blob) == PIN, "receipt pin")
    print(json.dumps(verify(v.decode(blob), args.snapshot), indent=2, sort_keys=True))
