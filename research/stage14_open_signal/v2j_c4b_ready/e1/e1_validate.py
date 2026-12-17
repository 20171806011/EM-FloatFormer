"""Closed-world checkpoint audit. Stdlib for --public / --snapshot / --plan.
Exactly 15 MTP exclusions are conditional on the pinned non-speculative contract.
"""
import argparse
from collections import Counter
from contextlib import contextmanager
import hashlib
import json
from math import prod
import os
from pathlib import Path
import stat
import struct
import sys

HERE = Path(__file__).resolve().parent
if not __package__:
    sys.path.insert(0, str(HERE))
MODEL = "Qwen/Qwen3.5-4B"
REVISION = "851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a"
LOCK_SHA = "878db28c8d38b9e2fa1489d408ea3e86ba1f9ed8494e65eb4136958d122041b1"
CANDIDATE_SHA = "9d00d7c67eeeee0025a2d638ef40b13f7918d1af4008a237500fb2a20a911882"
RANGES_SHA = "9d30737869eda8480fa2dd6e67bd0b56d61564e214ed82a50dfc16573ffbfe92"
KEY_SHA = "ab39b40a3c83c1c80dfd606d7585f35956e036d1994a01460fcb02e58026868b"
MTP_SHA = "fa921b4ef5962df86c078b5d60ae862c58afddb819fe919876350a2297a47ef0"
MAP_SHA = "7d93ca1fe43fced97a954c42eab98ddefba9ca002048e64bf96e287a22011805"
SHAPES_SHA = "0ec9735cbc133e4a67a71230e0a1f8eb6099544359c0e67f150e0b758940b74e"
INDEX = "model.safetensors.index.json"
SHARDS = tuple("model.safetensors-%05d-of-00002.safetensors" % i for i in (1, 2))
EMBED = "model.language_model.embed_tokens.weight"
HEAD = "lm_head.weight"
TIE = {HEAD: EMBED}
TOTALS = {"BF16": 4659861248, "F32": 3840}
SIZES = {"BF16": 2, "F32": 4}
PAYLOAD = 9319737856
CHUNK = 1 << 20
SCOPE = dict(stage_C="NOT_EVALUATED", real_4b_loaded=False, launch=False,
             gpu_used=False, optimizer_steps=0, mtp_decision="CONDITIONAL_EXACT_ONLY", real_exclusions_applied=False)


def need(ok, message):
    if not ok:
        raise ValueError(message)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def digest(obj):
    return sha(json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False).encode())


def keys_sha(names):
    return sha(("\n".join(sorted(names)) + "\n").encode())


def _pairs(items):
    out = {}
    for key, value in items:
        need(key not in out, "duplicate JSON key")
        out[key] = value
    return out


def _invalid(_):
    raise ValueError("nonfinite JSON")


def decode(raw):
    obj = json.loads(raw.decode("utf-8"), object_pairs_hook=_pairs, parse_constant=_invalid)
    need(type(obj) is dict, "JSON object required")
    return obj


def _local(file, pinned):
    data = (HERE / file).read_bytes()
    need(sha(data) == pinned, "local manifest mismatch: " + file)
    return decode(data)


def lock():
    obj = _local("qwen.complete.lock.json", LOCK_SHA)
    need((obj["model"], obj["revision"]) == (MODEL, REVISION), "identity")
    return obj


def candidate():
    m = _local("mtp_candidate.json", CANDIDATE_SHA)
    names = m["proposed_exclusions"]
    need(m["status"] == "CONDITIONAL_EXACT_ONLY"
         and len(names) == len(set(names)) == 15 and keys_sha(names) == MTP_SHA
         and m["revision"] == REVISION and m["model"] == MODEL
         and m["index_sha256"] == lock()["files"][INDEX]["sha256"], "candidate manifest")
    return names


def dimensions(text, vision):
    """Generate the exact name/shape contract without using the index or headers."""
    h, mid = text["hidden_size"], text["intermediate_size"]
    d = text["head_dim"]
    q, kv = d * text["num_attention_heads"], d * text["num_key_value_heads"]
    nv, dv = text["linear_num_value_heads"], text["linear_value_head_dim"]
    v = nv * dv
    channels = 2 * text["linear_key_head_dim"] * text["linear_num_key_heads"] + v
    base = {"input_layernorm.weight": [h], "post_attention_layernorm.weight": [h],
            "mlp.down_proj.weight": [h, mid], "mlp.gate_proj.weight": [mid, h],
            "mlp.up_proj.weight": [mid, h]}
    attention = {"self_attn." + k + ".weight": s for k, s in {
        "q_norm": [d], "k_norm": [d], "q_proj": [2*q, h], "o_proj": [h, q],
        "k_proj": [kv, h], "v_proj": [kv, h]}.items()}
    delta = {"linear_attn." + k: s for k, s in {
        "A_log": [nv], "dt_bias": [nv], "norm.weight": [dv],
        "conv1d.weight": [channels, 1, text["linear_conv_kernel_dim"]],
        "in_proj_qkv.weight": [channels, h], "in_proj_z.weight": [v, h],
        "out_proj.weight": [h, v], "in_proj_b.weight": [nv, h],
        "in_proj_a.weight": [nv, h]}.items()}
    dims = {EMBED: [text["vocab_size"], h], "model.language_model.norm.weight": [h]}
    for i, typ in enumerate(text["layer_types"]):
        need(typ in ("linear_attention", "full_attention"), "layer type")
        block = base | (attention if typ == "full_attention" else delta)
        dims.update({f"model.language_model.layers.{i}." + k: s for k, s in block.items()})
    # MTP is absent from the runtime. Check these shapes against actual headers;
    # shape agreement by itself establishes neither dtype locations nor consumption.
    dims.update({"mtp.layers.0." + k: s for k, s in (base | attention).items()})
    dims["mtp.fc.weight"] = [h, 2*h]
    for k in ("norm", "pre_fc_norm_embedding", "pre_fc_norm_hidden"):
        dims["mtp." + k + ".weight"] = [h]
    w, im = vision["hidden_size"], vision["intermediate_size"]
    merge = w * vision["spatial_merge_size"]**2
    dims["model.visual.pos_embed.weight"] = [vision["num_position_embeddings"], w]
    def pair(key, shape):
        dims["model.visual." + key + ".weight"] = shape
        dims["model.visual." + key + ".bias"] = shape[:1]
    pair("merger.norm", [w])
    pair("merger.linear_fc1", [merge, merge])
    pair("merger.linear_fc2", [vision["out_hidden_size"], merge])
    pair("patch_embed.proj", [w, vision["in_channels"], vision["temporal_patch_size"],
                              vision["patch_size"], vision["patch_size"]])
    for i in range(vision["depth"]):
        for k, s in {"attn.proj": [w, w], "attn.qkv": [3*w, w],
                     "mlp.linear_fc1": [im, w], "mlp.linear_fc2": [w, im],
                     "norm1": [w], "norm2": [w]}.items():
            pair(f"blocks.{i}." + k, s)
    return dims


def shape_contract(cfg):
    text = cfg["text_config"]
    need(cfg["architectures"] == ["Qwen3_5ForConditionalGeneration"]
         and cfg["tie_word_embeddings"] is True and text["tie_word_embeddings"] is True
         and text["layer_types"] == (["linear_attention"]*3 + ["full_attention"])*8,
         "architecture/tie contract")
    dims = dimensions(text, cfg["vision_config"])
    need(digest(dims) == SHAPES_SHA and keys_sha(dims) == KEY_SHA and HEAD not in dims
         and sum(prod(s) for s in dims.values()) == sum(TOTALS.values())
         and {k for k in dims if k.startswith("mtp.")} == set(candidate()), "shape/name pin")
    return dims


def parse_index(raw, dims, payload, map_digest):
    obj = decode(raw)
    need(set(obj) == {"metadata", "weight_map"} and type(obj["metadata"]) is dict
         and set(obj["metadata"]) == {"total_size"}
         and type(obj["metadata"]["total_size"]) is int
         and obj["metadata"]["total_size"] == payload, "index payload")
    mapping = obj["weight_map"]
    need(type(mapping) is dict and set(mapping) == set(dims), "exact raw key set")
    need(all(type(v) is str and v in SHARDS for v in mapping.values())
         and set(mapping.values()) == set(SHARDS), "unknown/missing shard")
    need(digest(mapping) == map_digest, "per-key shard pin")
    return mapping


def _stamp(s):
    need(stat.S_ISREG(s.st_mode) and s.st_nlink == 1, "regular single-link file required")
    return s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns


@contextmanager
def opened(path, stamp):
    need(_stamp(path.lstat()) == stamp, "file changed before read: " + path.name)
    fd = os.open(path, os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0))
    with os.fdopen(fd, "rb") as fh:
        need(_stamp(os.fstat(fd)) == stamp, "replaced on open")
        yield fh
        need(_stamp(os.fstat(fd)) == stamp == _stamp(path.lstat()), "file changed during read")


def hash_files(folder, pins):
    need(folder.is_dir() and not folder.is_symlink(), "isolated directory required")
    need({p.name for p in folder.iterdir()} == set(pins), "isolated file set (no missing/extras)")
    stamps, seen = {}, set()
    for name, pin in sorted(pins.items()):
        path = folder / name
        stamp = _stamp(path.lstat())
        need(stamp[2] == pin["bytes"] and stamp[:2] not in seen, "size or inode: " + name)
        seen.add(stamp[:2])
        with opened(path, stamp) as f:
            val = hashlib.file_digest(f, "sha256").hexdigest()
        need(val == pin["sha256"], "file SHA256: " + name)
        stamps[name] = stamp
    return stamps


def read_public(path, stamp):
    with opened(path, stamp) as f:
        return f.read()


def inspect_header(f, size, expected, dims):
    prefix = f.read(8)
    need(len(prefix) == 8, "short header length")
    length = struct.unpack("<Q", prefix)[0]
    need(0 < length <= min(size-8, 8*1024*1024) and length % 8 == 0, "invalid header length")
    data = f.read(length)
    need(len(data) == length and data[:1] == b"{" and data.rstrip(b" ").endswith(b"}"),
         "invalid header encoding or padding")
    header = decode(data)
    meta = header.pop("__metadata__", {})
    need(type(meta) is dict and all(type(v) is str for v in meta.values()), "header metadata")
    need(set(header) == set(expected), "shard exact keys")
    payload = size - (8 + length)
    rows = {}
    totals = Counter()
    for k, val in header.items():
        need(type(val) is dict and set(val) == {"dtype", "shape", "data_offsets"}, "tensor schema: " + k)
        dt, shape, bounds = val["dtype"], val["shape"], val["data_offsets"]
        need(type(dt) is str and dt in SIZES, "source dtype: " + k)
        need(type(shape) is list and all(type(x) is int and x > 0 for x in shape)
             and shape == dims[k], "source shape: " + k)
        need(type(bounds) is list and len(bounds) == 2 and all(type(x) is int for x in bounds),
             "integer offset pair: " + k)
        left, right = bounds
        count = prod(shape)
        need(0 <= left < right <= payload and right-left == count*SIZES[dt],
             "byte extent: " + k)
        totals[dt] += count
        rows[k] = dict(dtype=dt, shape=shape, data_offsets=bounds)
    cursor = 0
    for left, right in sorted(row["data_offsets"] for row in rows.values()):
        need(left == cursor, "gap, overlap, or duplicate interval")
        cursor = right
    need(cursor == payload, "unclaimed trailing bytes")
    return dict(header_sha256=sha(data), payload_start=8+length, payload_bytes=payload,
                dtype_elements=dict(totals), rows=rows)


def audit_headers(folder, stamps, mapping, dims, expected_totals):
    reports, totals, seen = {}, Counter(), set()
    for name in SHARDS:
        wanted = {k for k, v in mapping.items() if v == name}
        with opened(folder/name, stamps[name]) as f:
            h = inspect_header(f, stamps[name][2], wanted, dims)
        need(not seen.intersection(h["rows"]), "duplicate across shards")
        seen.update(h["rows"])
        totals.update(h["dtype_elements"])
        reports[name] = h
    need(seen == set(dims) == set(mapping), "cross-shard coverage")
    need(dict(totals) == expected_totals, "source dtype element totals")
    need(sum(h["payload_bytes"] for h in reports.values()) ==
         sum(SIZES[k] * v for k, v in expected_totals.items()), "payload bytes")
    return reports


def range_headers():
    """Reconstruct exactly the observed eight-byte length prefixes plus padded JSON."""
    from io import BytesIO
    metadata = _local("header_ranges.json", RANGES_SHA)["ranges"]
    files = lock()["files"]
    observed, shapes, mapping, totals = {}, {}, {}, Counter()
    for i, shard in enumerate(SHARDS, 1):
        key = f"header{i}.json"
        record = metadata[key]
        body = (HERE/key).read_bytes()
        need(sha(body) == record["json_sha256"], "archived header pin")
        raw = struct.pack("<Q", len(body)) + body
        length = files[shard]["bytes"]
        need(sha(raw) == record["sha256"] and len(raw) == record["bytes"]
             and record["http"] == 206 and record["ssl_verify_result"] == 0
             and record["content_range"] == f"bytes 0-{len(raw)-1}/{length}"
             and record["url"] == f"https://huggingface.co/{MODEL}/resolve/{REVISION}/{shard}",
             "official range provenance")
        dims = {k: row["shape"] for k, row in decode(body).items()}
        need(not set(dims).intersection(shapes), "cross-shard duplicate")
        shapes.update(dims)
        mapping.update({k: shard for k in dims})
        h = inspect_header(BytesIO(raw), length, set(dims), dims)
        observed[shard] = h
        totals.update(h["dtype_elements"])
    need(digest(mapping) == MAP_SHA and keys_sha(mapping) == KEY_SHA
         and digest(shapes) == SHAPES_SHA, "raw names, ownership or shapes")
    need(dict(totals) == TOTALS, "range dtype totals")
    check_precision(observed)
    return observed


def check_precision(headers):
    # Exact per-key dtype contract derived from both observed fixed-revision headers.
    f32 = {f"model.language_model.layers.{i}.linear_attn.{suffix}" for i in range(32)
           if i % 4 != 3 for suffix in ("A_log", "norm.weight")}
    rows = {k: row for h in headers.values() for k, row in h["rows"].items()}
    need(keys_sha(rows) == KEY_SHA and all(row["dtype"] == ("F32" if k in f32 else "BF16")
         for k, row in rows.items()), "per-key dtype mismatch")
    return sorted(f32)


def range_receipt():
    headers = range_headers()
    return dict(plan(), status="OFFICIAL_RANGES_ONLY", actual_headers_checked=2,
                verified_whole_shards=0, observed_keys=sum(len(h["rows"]) for h in headers.values()),
                header_ranges_sha256=RANGES_SHA, f32_keys=check_precision(headers),
                mtp_dtypes={"BF16": 15}, header_bytes_including_prefixes=
                sum(h["payload_start"] for h in headers.values()),
                header_summary={k: {n: x for n, x in h.items() if n != "rows"} for k, h in headers.items()},
                verified_host_parameters=0, physical_dtype_locations_verified=True)


def plan():
    p = lock()
    return dict(SCOPE, status="PLAN_ONLY", model=MODEL, revision=REVISION,
                files_expected=len(p["files"]), shard_bytes_expected=[p["files"][k]["bytes"] for k in SHARDS],
                proposed_exclusions=candidate(), approved_exclusions=[], tied=TIE,
                source_dtype_elements_expected=TOTALS, raw_key_digest_expected=KEY_SHA,
                lock_sha256=LOCK_SHA, files_checked=0, actual_headers_checked=0)


def _audit(folder, full):
    folder = Path(folder)
    p = lock()
    pins = {k: v for k, v in p["files"].items() if full or k not in SHARDS}
    if full:
        need(folder.name == REVISION, "exact snapshot revision directory required")
    stamps = hash_files(folder, pins)
    cfg = decode(read_public(folder/"config.json", stamps["config.json"]))
    dims = shape_contract(cfg)
    mapping = parse_index(read_public(folder/INDEX, stamps[INDEX]), dims, PAYLOAD, MAP_SHA)
    counts = [sum(v == s for v in mapping.values()) for s in SHARDS]
    need(counts == [87, 651], "shard cardinality")
    mtp = set(candidate())
    receipt = dict(plan(), status="PUBLIC_INDEX_ONLY", files_checked=len(stamps),
                   checked_bytes=sum(s[2] for s in stamps.values()), raw_index_sha256=pins[INDEX]["sha256"],
                   raw_keys=len(mapping), names_sha256=keys_sha(mapping), shapes_expected_sha256=digest(dims),
                   raw_map_sha256=digest(mapping), shard_keys=counts, language_keys=426, vision_keys=297,
                   expected_host_elements=sum(prod(s) for k, s in dims.items() if k not in mtp),
                   expected_mtp_elements=sum(prod(dims[k]) for k in candidate()),
                   physical_dtype_locations_verified=False)
    if full:
        headers = audit_headers(folder, stamps, mapping, dims, TOTALS)
        check_precision(headers)
        need(headers == range_headers(), "full headers differ from archived official ranges")
        receipt.update(status="FULL_SNAPSHOT_VERIFIED_NOT_LOADED", actual_headers_checked=2,
                       headers=headers, physical_dtype_locations_verified=True,
                       verified_file_sha256={k: v["sha256"] for k, v in pins.items()})
    return receipt, stamps, cfg


def check_public(path):
    return _audit(path, False)[0]


def inspect_snapshot(path):
    """Inventory only. Neither this result nor the candidate list grants permission."""
    return _audit(path, True)[0]


def gate(approved_exclusions, *, mode="ordinary_forward"):
    need(mode == "ordinary_forward", "MTP/speculative path outside approved scope")
    need(type(approved_exclusions) is list and all(type(k) is str for k in approved_exclusions)
         and sorted(approved_exclusions) == candidate(), "explicit exact MTP decision required")


def preload(snapshot, *, approved_exclusions=None):
    gate(approved_exclusions)
    report = inspect_snapshot(snapshot)
    report.update(status="PRELOAD_ONLY_RUNTIME_EVIDENCE_REQUIRED", approved_exclusions=candidate())
    return report


def load_cpu(snapshot):
    """Dedicated ordinary-forward CPU diagnostic only, after full on-disk authentication."""
    gate(candidate())
    report, stamps, cfg = _audit(snapshot, True)
    return runtime().load_cpu(Path(snapshot), report, stamps, cfg)


def runtime():
    if __package__:
        from . import e1_runtime
    else:
        import e1_runtime
    return e1_runtime


def verify_host(snapshot, host, *, approved_exclusions=None, device="cpu", loading_info=None):
    report, stamps, cfg = _audit(snapshot, True)
    gate(approved_exclusions)
    return runtime().compare(Path(snapshot), stamps, report["headers"], host, loading_info,
                             approved_exclusions, device, shape_contract(cfg))


def frozen_fingerprint(host, *, device="cpu"):
    return runtime().frozen_fingerprint(host, device=device)


def tiny_host(profile="paired"):
    return runtime().tiny_host(profile=profile)


def main(argv=None):
    p = argparse.ArgumentParser()
    g = p.add_mutually_exclusive_group(required=True)
    g.add_argument("--plan", action="store_true")
    g.add_argument("--headers", action="store_true")
    g.add_argument("--public", type=Path)
    g.add_argument("--load-cpu", type=Path)
    g.add_argument("--snapshot", type=Path)
    g.add_argument("--meta", type=Path)
    g.add_argument("--tiny", action="store_true")
    g.add_argument("--tiny-e2", action="store_true")
    g.add_argument("--tiny-ledger", action="store_true")
    a = p.parse_args(argv)
    try:
        if a.plan:
            report = plan()
        elif a.headers:
            report = range_receipt()
        elif a.load_cpu:
            _, report = load_cpu(a.load_cpu)
        elif a.public:
            report = check_public(a.public)
        elif a.snapshot:
            report = inspect_snapshot(a.snapshot)
        elif a.meta:
            report, _, cfg = _audit(a.meta, False)
            report.update(runtime().meta_probe(cfg))
        else:
            _, report = runtime().tiny_host(profile="e2" if a.tiny_e2 else "paired", ledger=a.tiny_ledger)
        print(json.dumps(report, indent=2, sort_keys=True, allow_nan=False))
        return 0
    except (OSError, ValueError, ImportError, RuntimeError) as exc:
        message = str(exc) if isinstance(exc, ValueError) else type(exc).__name__
        print(json.dumps(dict(SCOPE, status="STOP", reason=message), sort_keys=True))
        return 78


if __name__ == "__main__":
    sys.exit(main())
