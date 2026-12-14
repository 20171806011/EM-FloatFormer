"""Torch CPU lane. No device allocation, networking or real-weight loading entry."""
from collections import Counter
from hashlib import sha256
from importlib import metadata
import json
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

if __package__:
    from . import e1_validate as v
else:
    import e1_validate as v

need = v.need
SEED = 613
F32_TEST = {"model.language_model.layers.0.linear_attn.A_log",
            "model.language_model.layers.0.linear_attn.norm.weight",
            "model.language_model.layers.1.linear_attn.dt_bias"}
INFO = ("missing_keys", "unexpected_keys", "mismatched_keys", "error_msgs",
        "conversion_errors", "skipped_pp_keys")


def setup():
    os.environ.update(HF_HUB_OFFLINE="1", HF_HUB_DISABLE_IMPLICIT_TOKEN="1",
                      HF_HUB_DISABLE_TELEMETRY="1", HF_HUB_DISABLE_PROGRESS_BARS="1",
                      TOKENIZERS_PARALLELISM="false", CUDA_VISIBLE_DEVICES="",
                      OMP_NUM_THREADS="1", MKL_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1")
    expected = {"torch": "2.14.1+cpu", "numpy": "2.3.5", "transformers": "5.24.0",
                "safetensors": "0.8.0"}
    need({k: metadata.version(k) for k in expected} == expected, "CPU environment pin")
    import torch
    need(torch.version.cuda is None and str(torch.__version__) == expected["torch"], "CPU build required")
    torch.set_num_threads(1)
    import transformers
    base = Path(transformers.__file__).parent
    h = sha256()
    for item in sorted(base.rglob("*.py"), key=lambda p: p.relative_to(base).as_posix()):
        h.update(item.relative_to(base).as_posix().encode()+b"\0"+sha256(item.read_bytes()).digest())
    need(h.hexdigest() == v.lock()["transformers_py_sha256"], "Transformers code pin")
    return {"versions": expected, "transformers_py_sha256": h.hexdigest()}


def meta_probe(raw):
    software = setup()
    import torch
    from transformers import Qwen3_5Config, Qwen3_5ForConditionalGeneration
    dims = v.shape_contract(raw)
    for k in v.candidate():
        del dims[k]
    cfg = Qwen3_5Config.from_dict(raw)
    cfg._attn_implementation = "sdpa"
    with torch.device("meta"):
        host = Qwen3_5ForConditionalGeneration(cfg)
    actual = dict(host.named_parameters(remove_duplicate=False))
    need(set(actual) == set(dims) | {v.HEAD} and actual[v.HEAD] is actual[v.EMBED]
         and host.all_tied_weights_keys == v.TIE, "meta alias")
    need(all(p.is_meta for p in actual.values()), "not meta")
    seen = {k: list(t.shape) for k, t in host.named_parameters()}
    need(seen == dims and len(seen) == 723, "generated shapes vs. pinned code")
    return dict(status="PUBLIC_INDEX_PLUS_META_ONLY", software=software,
                meta_runtime_parameter_names=len(actual), meta_runtime_independent_parameters=len(seen),
                meta_runtime_shape_digest=v.digest(seen), meta_tie_object_identity=True)


def _chunks(t):
    import torch
    flat = t.detach().reshape(-1)
    for block in flat.split(v.CHUNK // t.element_size()):
        yield block.cpu().view(torch.uint8).numpy().tobytes()


def _frozen(host, device):
    import torch
    need(not any(m.training for m in host.modules()), "host is training")
    need(not getattr(host, "hf_device_map", None) and not getattr(host, "is_quantized", False),
         "offload/quantization")
    params = dict(host.named_parameters(remove_duplicate=False))
    need(v.HEAD in params and v.EMBED in params and params[v.HEAD] is params[v.EMBED]
         and host.get_input_embeddings().weight is params[v.EMBED]
         and host.get_output_embeddings().weight is params[v.HEAD]
         and host.all_tied_weights_keys == v.TIE, "head must be exactly tied")
    need(host.config.tie_word_embeddings is True and host.config.text_config.tie_word_embeddings is True,
         "tie config")
    del params[v.HEAD]
    stores = set()
    for k, p in params.items():
        need(not p.requires_grad and p.grad is None, "not frozen/gradient present: " + k)
        need(str(p.device) == device and p.dtype == torch.bfloat16 and p.is_contiguous()
             and p.layout == torch.strided and not p.is_meta, "deployment dtype/device/layout: " + k)
        ptr = p.untyped_storage().data_ptr()
        need(ptr not in stores and ptr != 0, "unapproved parameter storage alias: " + k)
        stores.add(ptr)
    buffers = dict(host.named_buffers(remove_duplicate=False))
    for k, b in buffers.items():
        need(str(b.device) == device and not b.requires_grad and not b.is_meta, "buffer: " + k)
    return params, buffers


def frozen_fingerprint(host, *, device="cpu"):
    """Canonical parameter AND buffer identity at an observation boundary."""
    params, buffers = _frozen(host, device)
    rows = {}
    for k, t in (params | buffers).items():
        h = sha256()
        for block in _chunks(t):
            h.update(block)
        rows[k] = [str(t.dtype), list(t.shape), str(t.device), h.hexdigest()]
    return v.digest({"tied": v.TIE, "tensors": rows})


def expected_bytes(raw, dtype):
    """Independent little-endian IEEE RNE conversion, not torch.to()."""
    import numpy as np
    need(sys.byteorder == "little", "little-endian runtime required")
    if dtype == "F32":
        a = np.frombuffer(raw, dtype="<u4")
        need(not np.any((a & 0x7f800000) == 0x7f800000), "nonfinite F32")
        rounded = ((a + 0x7fff + ((a >> 16) & 1)) >> 16).astype("<u2")
    else:
        need(dtype == "BF16", "unexpected dtype")
        rounded = np.frombuffer(raw, dtype="<u2")
    need(not np.any((rounded & 0x7f80) == 0x7f80), "nonfinite BF16")
    return rounded.tobytes()


def _info(obj):
    return {k: sorted(getattr(obj, k)) for k in INFO}


def _tracked_cpu_load(path):
    """Observe pinned Python frame boundaries, never edit HF's model or key filters."""
    import torch
    from transformers import Qwen3_5ForConditionalGeneration as Qwen
    need(sys.getprofile() is None, "dedicated process required")
    finalize = Qwen._finalize_model_loading.__code__
    points = {finalize: "before_finalize",
              Qwen._adjust_missing_and_unexpected_keys.__code__: "before_filter"}
    seen = {}
    def record(frame, event, ignored):
        if event == "call" and frame.f_code in points:
            key = points[frame.f_code]
            need(key not in seen, "duplicate loader phase")
            seen[key] = _info(frame.f_locals["loading_info"])
        elif event == "return" and frame.f_code is finalize:
            seen["after_finalize"] = _info(frame.f_locals["loading_info"])
    sys.setprofile(record)
    try:
        host, info = Qwen.from_pretrained(
            str(path), dtype=torch.bfloat16, local_files_only=True, token=False,
            trust_remote_code=False, use_safetensors=True, weights_only=True,
            attn_implementation="sdpa", output_loading_info=True)
    finally:
        sys.setprofile(None)
    seen["reported"] = {k: sorted(values) for k, values in info.items()}
    return host.requires_grad_(False).eval(), seen


def verify_loading(info, excluded):
    need(type(info) is dict and set(info) == {
        "before_finalize", "before_filter", "after_finalize", "reported"}, "raw loader trace required")
    clean = {k: [] for k in INFO}
    raw = dict(clean, missing_keys=[v.HEAD], unexpected_keys=sorted(excluded))
    need(info["before_finalize"] == raw, "unfiltered raw load difference")
    need(info["before_filter"] == dict(raw, missing_keys=[]), "post-tie pre-filter difference")
    need(info["after_finalize"] == clean, "final load difference")
    need(info["reported"] == {k: [] for k in INFO[:4]}, "reported load difference")


def compare(path, stamps, headers, host, info, excluded, device, dims):
    need(type(excluded) is list and sorted(excluded) == v.candidate(), "exact synthetic/approved policy")
    verify_loading(info, excluded)
    ordinary_forward(host)
    params, _ = _frozen(host, device)
    need(set(params) == set(dims) - set(excluded), "runtime coverage")
    ledger = {}
    routes = Counter()
    for name, h in sorted(headers.items()):
        with v.opened(path/name, stamps[name]) as f:
            for k, row in sorted(h["rows"].items(), key=lambda r: r[1]["data_offsets"]):
                need(k not in ledger and dims[k] == row["shape"], "duplicate/shape")
                a, b = row["data_offsets"]
                f.seek(h["payload_start"]+a)
                src, dst = sha256(), sha256()
                dtype = row["dtype"]
                item = dict(row, shard=name)
                if k in excluded:
                    remaining = b-a
                    while remaining:
                        raw = f.read(min(v.CHUNK, remaining))
                        need(raw, "short excluded tensor")
                        src.update(raw)
                        remaining -= len(raw)
                    item.update(route="excluded", runtime_key=None)
                else:
                    p = params[k]
                    need(list(p.shape) == row["shape"], "runtime shape: " + k)
                    for actual in _chunks(p):
                        n = len(actual) * v.SIZES[dtype] // 2
                        raw = f.read(n)
                        need(len(raw) == n and expected_bytes(raw, dtype) == actual,
                             "source/runtime byte mismatch: " + k)
                        src.update(raw)
                        dst.update(actual)
                    item.update(route=dtype + "->BF16", runtime_key=k,
                                runtime_sha256=dst.hexdigest(), frozen=True, device=device)
                need(f.tell() == h["payload_start"]+b, "tensor end")
                item.update(source_sha256=src.hexdigest())
                routes[item["route"]] += 1
                ledger[k] = item
    need(set(ledger) == set(dims), "incomplete runtime ledger")
    return dict(runtime_keys=len(params), raw_keys=len(ledger), routes=dict(routes), tied=v.TIE,
                ledger_sha256=v.digest(ledger), rows=ledger)


def _fixture_config(profile):
    from transformers import Qwen3_5Config
    need(profile in ("paired", "e2"), "fixture profile")
    paired = profile == "paired"
    cfg = Qwen3_5Config(
        text_config=dict(hidden_size=2560, intermediate_size=16 if paired else 32, num_hidden_layers=32 if paired else 4,
           num_attention_heads=2 if paired else 4, num_key_value_heads=1 if paired else 2, head_dim=16, linear_conv_kernel_dim=4,
           linear_num_key_heads=1 if paired else 2, linear_num_value_heads=1 if paired else 4, linear_key_head_dim=8, linear_value_head_dim=8,
           layer_types=(["linear_attention"]*3+["full_attention"])*(8 if paired else 1), max_position_embeddings=4096,
           vocab_size=97 if paired else 2048, tie_word_embeddings=True, rope_parameters=dict(
               rope_type="default", rope_theta=10000., partial_rotary_factor=0.5,
               mrope_interleaved=True, mrope_section=[1, 1, 2])),
        vision_config=dict(depth=1, hidden_size=32, intermediate_size=64, num_heads=4,
                           out_hidden_size=2560, num_position_embeddings=16, deepstack_visual_indexes=[]),
        image_token_id=94 if paired else 2044, video_token_id=93 if paired else 2045,
        vision_start_token_id=95 if paired else 2046, vision_end_token_id=96 if paired else 2047, tie_word_embeddings=True)
    cfg._attn_implementation = "sdpa"
    return cfg


def fixture_files(path, profile):
    """Generate wholly synthetic tensors in an ephemeral directory; never accept a real path to load."""
    import torch
    from transformers import Qwen3_5ForConditionalGeneration as Qwen
    from safetensors.torch import save_file
    cfg = _fixture_config(profile)
    (path/"config.json").write_text(cfg.to_json_string(use_diff=False))
    dims = v.dimensions(cfg.text_config.to_dict(), cfg.vision_config.to_dict())
    src = Qwen(cfg).eval().requires_grad_(False)
    named = dict(src.named_parameters())
    excluded = v.candidate()
    need(set(named) == set(dims)-set(excluded) and src.lm_head.weight is named[v.EMBED], "fixture shape inventory")
    mapping = {k: v.SHARDS[i % 2] for i, k in enumerate(sorted(dims))}
    counts = Counter()
    for name in v.SHARDS:
        shard = {}
        for k, shard_name in mapping.items():
            if name != shard_name:
                continue
            t = named[k] if k in named else torch.zeros(dims[k])
            if k in F32_TEST:
                # Explicit non-exact values: at least one nonzero discarded bit per F32 test tensor.
                t = t + 0.001234
                need(not torch.equal(t, t.bfloat16().float()), "conversion test too weak")
                counts["F32"] += t.numel()
            else:
                t = t.bfloat16()
                counts["BF16"] += t.numel()
            shard[k] = t
        save_file(shard, str(path/name))
        del shard
    size = sum(v.SIZES[k]*n for k, n in counts.items())
    (path/v.INDEX).write_text(json.dumps(dict(metadata=dict(total_size=size), weight_map=mapping), sort_keys=True))
    pins = {}
    for p in path.iterdir():
        with p.open("rb") as f:
            pins[p.name] = dict(bytes=p.stat().st_size, sha256=sha256(f.read()).hexdigest())
    return pins, dims, v.digest(mapping), dict(counts), size


def tiny_host(*, profile="paired", ledger=False):
    software = setup()
    import torch
    with torch.random.fork_rng(devices=[]), TemporaryDirectory(prefix="e1-tiny-") as tmp:
        torch.manual_seed(SEED)
        path = Path(tmp)
        pins, dims, map_digest, counts, size = fixture_files(path, profile)
        stamps = v.hash_files(path, pins)
        mapping = v.parse_index(v.read_public(path/v.INDEX, stamps[v.INDEX]), dims, size, map_digest)
        headers = v.audit_headers(path, stamps, mapping, dims, counts)
        # Fixture-only exclusion grant bound to generated non-4B shapes & ephemeral source.
        vocab, count = (97, 462) if profile == "paired" else (2048, 91)
        need(path.name.startswith("e1-tiny-") and v.digest(dims) != v.SHAPES_SHA
             and len(dims) == count and dims[v.EMBED] == [vocab, 2560], "fixture identity")
        excluded = v.candidate()
        host, info = _tracked_cpu_load(path)
        audited = compare(path, stamps, headers, host, info, excluded, "cpu", dims)
        before = frozen_fingerprint(host)
        with torch.no_grad():
            logits = host(input_ids=torch.tensor([[1, 2, 3, 4]]), use_cache=False).logits
        need(list(logits.shape) == [1, 4, vocab] and torch.isfinite(logits).all().item(), "fixture forward")
        after = frozen_fingerprint(host)
        need(before == after, "forward mutated host")
        receipt = dict(v.SCOPE, status="CPU_SYNTHETIC_ONLY", fixture_profile=profile, software=software, seed=SEED,
            fixture_exclusions_only=excluded, fixture_source_elements=counts, fixture_payload_bytes=size,
            fixture_shards={k: pins[k] for k in v.SHARDS}, loading_trace=info,
            parameters=sum(p.numel() for p in host.parameters()), logits_shape=list(logits.shape),
            finite_logits=True, before_sha256=before, after_sha256=after,
            converted_keys=sorted(k for k, row in audited["rows"].items() if row["route"] == "F32->BF16"))
        if not ledger:
            del audited["rows"]
        receipt.update(audited)
        return host, receipt


def ordinary_forward(host):
    """This evidence applies only to direct forward(). Never call generate()/assistant here."""
    from transformers import Qwen3_5ForConditionalGeneration as Qwen
    need(type(host) is Qwen and host.forward.__func__ is Qwen.forward,
         "non-standard host forward")
    need(host.config.text_config._attn_implementation == "sdpa", "SDPA configuration")
    need(all(not ({"mtp", "assistant_model", "speculator", "draft_model"} & set(k.split(".")))
             for k, _ in host.named_modules()), "MTP or assistant module present")
    cfg = host.generation_config
    need(not getattr(cfg, "is_assistant", False)
         and getattr(cfg, "prompt_lookup_num_tokens", None) is None
         and getattr(cfg, "assistant_early_exit", None) is None, "assisted config")
    need(not any(m._forward_pre_hooks or m._forward_hooks for m in host.modules()),
         "unreviewed model hooks")
    return "direct_forward_only"


def available_memory():
    # Require a positive lower estimate of free physical/cgroup memory on Linux.
    import resource
    mem = Path("/proc/meminfo").read_text().splitlines()
    free = int(next(row for row in mem if row.startswith("MemAvailable:")).split()[1]) * 1024
    upper = [free]
    cgroup = Path("/sys/fs/cgroup")
    if (cgroup/"memory.max").is_file():
        limit = (cgroup/"memory.max").read_text().strip()
        if limit != "max":
            upper.append(int(limit) - int((cgroup/"memory.current").read_text()))
    limit = resource.getrlimit(resource.RLIMIT_AS)[0]
    if limit != resource.RLIM_INFINITY:
        vm = Path("/proc/self/status").read_text().splitlines()
        current = int(next(row for row in vm if row.startswith("VmSize:")).split()[1]) * 1024
        upper.append(limit - current)
    return min(upper)


def load_cpu(path, report, stamps, cfg):
    """No implicit retry, offload, borrowed approval, network, or accelerator fallback."""
    software = setup()
    import torch
    need(available_memory() >= 16 * 2**30, "INSUFFICIENT_MEMORY_FOR_FULL_CPU_LOAD")
    need(report["headers"] == v.range_headers(), "preload header mismatch")
    expected = v.shape_contract(cfg)
    allowed = v.candidate()
    v.gate(allowed)
    for filename, stamp in stamps.items():
        need(v._stamp((path/filename).lstat()) == stamp, "snapshot moved before load")
    host, trace = _tracked_cpu_load(path)
    mode = ordinary_forward(host)
    audited = compare(path, stamps, report["headers"], host, trace, allowed, "cpu", expected)
    need(audited["runtime_keys"] == 723 and audited["routes"] == {
        "BF16->BF16": 675, "F32->BF16": 48, "excluded": 15}, "wrong load routes")
    before = frozen_fingerprint(host)
    with torch.no_grad():
        out = host(input_ids=torch.tensor([[4274, 279, 8028, 13]]), use_cache=False).logits
    need(tuple(out.shape) == (1, 4, 248320) and torch.isfinite(out).all().item(),
         "nonfinite or wrong 4B CPU logits")
    need(frozen_fingerprint(host) == before and ordinary_forward(host) == mode, "host drift")
    need(v.hash_files(path, v.lock()["files"]) == stamps, "snapshot drift")
    del audited["rows"]
    summary = dict(v.SCOPE, software=software, status="FULL_CPU_FORWARD_ONLY",
                   verified_file_sha256=report["verified_file_sha256"], revision=v.REVISION,
                   approved_exclusions=allowed, loading_trace=trace, frozen_sha256=before,
                   mode=mode, finite_logits=True, **audited)
    summary.update(real_4b_loaded=True, real_exclusions_applied=True)
    return host, summary
