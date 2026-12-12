"""Shared A1/A2 workload. Only the isolated CPU sentinel runs in this round."""
from __future__ import annotations

import copy
import gc
import hashlib
import importlib.metadata as md
import inspect
import math
from pathlib import Path
import time
from unittest.mock import patch

import torch

from .phase2_eval import generate_phase2_endpoint_suite
from .phase2_v2e_encoder import masked_pages
from .phase2_v2f_encoder import V2FEncoder, V2FMaskedDecoder, V2FSSLResidualEncoder, bank_inputs
from .phase2_v2g_host_amp32 import Qwen35HostPrefixAdapter, CausalToyHost, amp32_step

MODEL = "Qwen/Qwen3.5-4B"
REVISION = "851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a"
VERSIONS = {"torch": "2.14.1+cu130", "cuda": "13.0", "transformers": "5.24.0",
            "fla-core": "0.6.1", "flash-linear-attention": "0.6.1"}
# Before any smoke result. Tiny near-cancelling residuals get an absolute gate.
LIMITS = dict(h_rel=0.01, h_cos=0.999, residual_max=0.005, grad_rel=0.20, grad_cos=0.98,
              update_max=0.001, min_visible=1, min_targets=1)
STEPS = 64


def require(ok, why):
    if not ok:
        raise RuntimeError(why)


def hardware():
    require(torch.cuda.device_count() == 1, "exactly one GPU")
    p = torch.cuda.get_device_properties(0)
    require(p.name in ("L4", "NVIDIA L4") and (p.major, p.minor) == (8, 9)
            and 21 * 2**30 <= p.total_memory <= 24 * 2**30, "24GB-class L4 sm_89 only")
    require(torch.cuda.is_bf16_supported(including_emulation=False), "native BF16 only")
    mat = torch.backends.cuda.matmul
    mat.allow_tf32 = torch.backends.cudnn.allow_tf32 = False
    mat.allow_bf16_reduced_precision_reduction = False
    flags = [mat.allow_tf32, torch.backends.cudnn.allow_tf32, mat.allow_bf16_reduced_precision_reduction]
    require(not any(flags), "precision flag readback")
    versions = {k: md.version(k) for k in VERSIONS if k not in ("torch", "cuda")}
    versions.update(torch=str(torch.__version__), cuda=torch.version.cuda)
    require(versions == VERSIONS, "unreviewed software stack")
    return dict(gpu=p.name, sm=89, bytes=p.total_memory, native_bf16=True, flags=flags, versions=versions)


def _batch(i, device):
    # Four synthetic bursts, one independent, simulated unlabeled receiver page.
    # Use the same mask/target API; no real asset is implied by the 80/20 split.
    rng = torch.Generator().manual_seed(6041300 + i)
    n = torch.arange(8192)
    f = (torch.rand(5, 1, generator=rng) - 0.5) * 0.8
    x = torch.exp(2j * math.pi * f * n) * ((n >= 512) & (n < 7300))
    x[-1] += 0.6 * torch.exp(-2j * math.pi * (0.07 * n + n.square() * 1.0e-5))
    x += 0.05 * torch.randn(5, 8192, dtype=torch.cfloat, generator=rng)
    a = torch.ones_like(x, dtype=torch.bool)
    a[:, 7130:7150] = False
    t = torch.rand(a.shape, generator=rng) < 0.03
    for j, width in enumerate((16, 128, 512, 1024)):
        start = j * 2048 + int(torch.randint(64, 1984 - width, (), generator=rng))
        t[:, start:start + width] = True
    return tuple(v.to(device) for v in masked_pages(x, a, t & a))


def _delta(ref, actual):
    x, y = (t.detach().double().flatten() for t in (ref, actual))
    require(x.shape == y.shape and x.isfinite().all() and y.isfinite().all(), "nonfinite comparison")
    a, b = float(x.norm()), float(y.norm())
    count = int(x.count_nonzero())
    lost = int(((x != 0) & (y == 0)).sum())
    return dict(relative_l2=float((x-y).norm()) / a if a else None,
                cosine=float(x @ y) / (a * b) if a and b else None, max_abs=float((x-y).abs().max()),
                fp_zero=not a, mixed_zero=not b, fp_nonzero=count, lost=lost,
                zero_rate=lost / count if count else None)


def _sync(device):
    if device == "cuda":
        torch.cuda.synchronize()
    return time.perf_counter()


def _params(enc, dec):
    return [w for m in (enc, dec) for w in m.parameters() if w.requires_grad]


def _flat(params, grad=False):
    return torch.cat([(w.grad if grad else w.detach()).flatten() for w in params])


def _watch(bank, out):
    def hook(name):
        def capture(module, args, value):
            out[name] = value.detach()
        return capture
    return [m.register_forward_hook(hook(f"mix_{j}")) for j, m in enumerate(bank.mix)]


def _stable(comparisons, step):
    for key, rel, cos in (("h", "h_rel", "h_cos"), ("gradient", "grad_rel", "grad_cos")):
        item = comparisons[key]
        require(not item["fp_zero"] and not item["mixed_zero"] and item["relative_l2"] <= LIMITS[rel]
                and item["cosine"] >= LIMITS[cos], "dead or drifting " + key)
    r = comparisons["residual"]
    require(r["max_abs"] <= LIMITS["residual_max"] and (step == 1 or not r["mixed_zero"]), "residual gate")
    if "master" in comparisons:
        require(comparisons["master"]["max_abs"] <= LIMITS["update_max"], "master drift")


def smoke_a1(device, rate=None):
    torch.manual_seed(60413)
    enc = V2FSSLResidualEncoder(prior=V2FEncoder()).to(device).train()
    dec = V2FMaskedDecoder().to(device)
    params = _params(enc, dec)
    opt = torch.optim.AdamW(params, lr=3e-4, weight_decay=0.01)
    rows = []
    for step in range(1, STEPS + 1):
        begin = _sync(device)
        x, acquired, target, truth, owner = _batch(step, device)
        io = _sync(device) - begin
        visible = acquired & ~target
        take = target & acquired & owner
        denominators = dict(min_visible=int(visible.sum(-1).min()), min_targets=int(take.sum(-1).min()))
        require(all(v >= LIMITS[k] for k, v in denominators.items()), "empty denominator")
        u = bank_inputs(x, visible)[2].reshape(5, 1, 1)
        base = enc.base_encoder(x, visible)

        def objective(h, decoder=dec):
            return ((decoder(h) * u)[take] - truth[take]).abs().square().mean()

        # Replay every step for zero rates. At step 32 and 64 also replay
        # AdamW (moments included), keeping the live state and RNG untouched.
        fp, mixed = {}, {}
        periodic = step % 32 == 0
        with torch.random.fork_rng(devices=[0] if device == "cuda" else []):
            ref_enc, ref_dec, ref_opt = copy.deepcopy((enc, dec, opt))
            ref_opt.zero_grad(set_to_none=True)
            ref_params = _params(ref_enc, ref_dec)
            hooks = _watch(ref_enc.bank, fp)
            h0 = ref_enc.train_view(x, acquired, target, amp=False)[0]
            for hook in hooks:
                hook.remove()
            loss0 = objective(h0, ref_dec)
            loss0.backward()
            torch.nn.utils.clip_grad_norm_(ref_params, 1.0, error_if_nonfinite=True)
            fp.update(h=h0.detach(), residual=h0.detach()-base, gradient=_flat(ref_params, True))
            if periodic:
                ref_opt.step()
                fp["master"] = _flat(ref_params)
            require(all(t.dtype == torch.float32 for t in fp.values()), "reference precision")
        hooks = _watch(enc.bank, mixed)
        before = _sync(device)
        h, loss, grad = amp32_step(x, acquired, target, enc.base_encoder, *enc.amp_pairs(), objective, opt)
        step_s = _sync(device) - before
        for hook in hooks:
            hook.remove()
        require(len(mixed) == 6 and all(t.dtype == torch.bfloat16 for t in mixed.values()), "BF16 hook")
        require(float(grad) > 0 and any(w.grad.abs().max() > 0 for w in enc.bank.parameters()), "dead bank")
        require(all(w.grad is None for w in enc.ref.parameters()), "reference not frozen")
        mixed.update(h=h, residual=h-base, gradient=_flat(params, True))
        if periodic:
            mixed["master"] = _flat(params)
        comparisons = {k: _delta(v, mixed[k]) for k, v in fp.items()}
        _stable(comparisons, step)
        rows.append(dict(step=step, loss=float(loss), fp_loss=float(loss0.detach()), grad=float(grad),
                         **denominators, targets=int(take.sum()), finite=True, hidden="bfloat16",
                         io_s=io, update_s=step_s, elapsed_s=_sync(device)-begin,
                         cu_per_update_estimate=step_s * rate / 3600 if rate else None,
                         full_reference=periodic, comparisons=comparisons))
    return dict(steps=rows, limits=LIMITS, seed=60413, reference_steps=[32, 64], batch_pages=[4, 1],
                calibration="before update, cloned weights, batch and RNG; post-clip gradients",
                mix="synthetic + simulated unlabeled receiver", real_assets=0, prior=enc.base_encoder.variant)


def _bytes(t):
    require(t.isfinite().all(), "nonfinite snapshot")
    return t.detach().contiguous().reshape(-1).view(torch.uint8).cpu().clone()


def _hash(t):
    return hashlib.sha256(memoryview(t.numpy())).hexdigest()


def weight_hash(model):
    digest = hashlib.sha256()
    for name, t in model.named_parameters():
        digest.update(str((name, t.dtype, tuple(t.shape))).encode())
        for block in t.detach().flatten().split(2**23):
            digest.update(memoryview(_bytes(block).numpy()))
    return digest.hexdigest()


def _field(obj, key):
    return obj.get(key) if isinstance(obj, dict) else getattr(obj, key, None)


def _slot(x, index):
    if isinstance(x, dict):
        return x.get(index)
    if isinstance(x, (list, tuple)) and index < len(x):
        return x[index]
    return None


def _flatten(prefix, x):
    if isinstance(x, (list, tuple, dict)):
        require(len(x) > 0, "missing state")
        for key, v in (x.items() if isinstance(x, dict) else enumerate(x)):
            yield from _flatten(f"{prefix}.{key}", v)
    else:
        require(torch.is_tensor(x) and x.numel(), "unknown cache/state layout")
        yield prefix, x


def cache_snapshot(cache, *, toy=False, device="cuda"):
    """Handle layers[i] and the legacy Qwen3_5DynamicCache column layout.

    Addresses exist only in the local storage de-duplication set. Never retain
    references into a mutable cache, even for CPU tensors or the prefill step.
    """
    require(not getattr(cache, "offloading", False), "cache offload")
    cursor = int(cache.n if toy else cache.get_seq_length())
    layers = getattr(cache, "layers", None)
    if not toy:
        require(layers is None or len(layers) == 32, "layer count")
    tensors, seen, rows = {}, set(), []
    for i in range(1 if toy else 32):
        full = i % 4 == 3
        layer = cache if layers is None else _slot(layers, i)
        kind = "toy" if toy else ("full" if full else "delta")
        fields = ("kv", "s", "conv") if toy else (("keys", "values") if full else ("conv_states", "recurrent_states"))
        info = {}
        for field in fields:
            if layers is None and not toy:
                key = {"keys": "key_cache", "values": "value_cache"}.get(field, field)
                value = _slot(_field(cache, key), i)
            else:
                value = _field(layer, field)
            for name, t in _flatten(field, value):
                require(t.device.type == device, "offloaded state")
                if full and not toy:
                    require(t.ndim == 4 and t.shape[-2] == cursor, "KV cursor mismatch")
                storage = t.untyped_storage()
                address = (t.device, storage.data_ptr())
                info[name] = dict(shape=list(t.shape), stride=list(t.stride()), dtype=str(t.dtype),
                                  logical_bytes=t.numel() * t.element_size(),
                                  unique_storage_bytes=0 if address in seen else storage.nbytes())
                seen.add(address)
                tensors[f"layer_{i}.{name}"] = _bytes(t)
        if not toy and layers is not None:
            unexpected = ("conv_states", "recurrent_states") if full else ("keys", "values")
            require(all(_field(layer, k) is None for k in unexpected), "ambiguous hybrid layer")
        rows.append(dict(index=i, kind=kind, cursor=cursor, tensors=info))
    meta = dict(cache_class=type(cache).__name__, cursor=cursor, layers=rows,
                deduped_storage_bytes=sum(x["unique_storage_bytes"] for row in rows for x in row["tensors"].values()))
    return meta, tensors


def _memory(device, reset=False):
    if device != "cuda":
        return None
    torch.cuda.synchronize()
    if reset:
        torch.cuda.reset_peak_memory_stats()
        return None
    free, total = torch.cuda.mem_get_info()
    return dict(peak_allocated=torch.cuda.max_memory_allocated(), peak_reserved=torch.cuda.max_memory_reserved(),
                free_at_sync=free, total=total)


def _cache_key(host):
    sig = inspect.signature(host.forward).parameters
    keys = [k for k in ("cache", "past_key_values") if k in sig]
    require(len(keys) == 1, "unknown cache keyword")
    return keys[0]


def _inputs(host, ids, prefix):
    if prefix is None:
        return {"input_ids": ids}
    embeds = torch.cat((prefix, host.get_input_embeddings()(ids)), 1)
    require(embeds.dtype == torch.bfloat16 and embeds.shape[-1] == 2560, "prefix ABI")
    return {"inputs_embeds": embeds}


def _kw(device, start, end, use_cache=True):
    return dict(attention_mask=torch.ones(1, end, dtype=torch.long, device=device),
                position_ids=torch.arange(start, end, device=device)[None], use_cache=use_cache, logits_to_keep=1)


@torch.no_grad()
def _trace(host, ids, prefix, steps, *, toy):
    device = ids.device.type
    past_key = _cache_key(host)
    start, cache, snapshots, summary = 0, None, [], []
    for i in range(steps):
        _memory(device, True)
        data = _inputs(host, ids, prefix if not i else None)
        end = start + next(iter(data.values())).size(1)
        kw = _kw(device, start, end)
        if i:
            kw[past_key] = cache
        y = host(**data, **kw)
        cache = getattr(y, past_key)
        meta, snapshot = cache_snapshot(cache, toy=toy, device=device)
        require(meta["cursor"] == end, "cache did not advance")
        logits = y.logits.reshape(-1, y.logits.size(-1))[-1]
        tok = logits.argmax().reshape(1, 1)
        for k, t in dict(**data, logits=logits, token=tok, mask=kw["attention_mask"], position=kw["position_ids"]).items():
            snapshot[k] = _bytes(t)
            meta[k] = dict(dtype=str(t.dtype), shape=list(t.shape))
        rope = getattr(y, "rope_deltas", None)
        if rope is not None:
            snapshot["rope_deltas"] = _bytes(rope)
            meta["rope_deltas"] = dict(dtype=str(rope.dtype), shape=list(rope.shape))
        snapshots.append((meta, snapshot))
        summary.append(dict(**meta, token_id=int(tok), hashes={k: _hash(t) for k, t in snapshot.items()},
                            memory=_memory(device)))
        start, ids = end, tok
    return snapshots, summary


def _compare(a, b):
    for (left, x), (right, y) in zip(a, b, strict=True):
        require(left == right and x.keys() == y.keys(), "cache/logit geometry mismatch")
        for key in x:
            require(torch.equal(x[key], y[key]), "byte mismatch: " + key)
    return 0.0


@torch.no_grad()
def _cuts(host, mode, ids, toy):
    adapter = Qwen35HostPrefixAdapter(mode=mode)
    phase = mode == "power_only"
    ep = "continuous_c5_phase" if phase else "onset_and_offset"
    kw = {"fe_power_check" if phase else "fe_meta_check": adapter.frontend.legacy}
    suite = generate_phase2_endpoint_suite(ep, split="phase2_promotion", num_pairs=16, **kw)
    adapter.to(ids.device)
    rows = []
    with patch.object(adapter.frontend.encoder, "forward", side_effect=AssertionError("cut invoked encoder")) as spy:
        for pair in suite.pairs:
            left, right = pair.member_0, pair.member_1
            require(left.metadata == right.metadata and (left.waveform != right.waveform).any(), "not twins")
            a, b = [adapter(z.waveform, metadata=z.metadata) for z in (left, right)]
            require(a.shape == (1, 116, 2560) and a.dtype == b.dtype == torch.bfloat16, "cut packet")
            require(torch.equal(a, b) and torch.equal(_bytes(a), _bytes(b)), "negative control packet")
            require(not _bytes(a[:, :64 if phase else 88]).any() and not _bytes(a[:, 92:]).any(), "nonzero cut")
            x, log = _trace(host, ids, a, 2, toy=toy)
            y, _ = _trace(host, ids, b, 2, toy=toy)
            rows.append(dict(packet_sha256=[_hash(_bytes(t)) for t in (a, b)],
                             byte_diff=_compare(x, y), trace=log))
            del x, y
        require(len(rows) == 16 and not spy.call_count, "cut cardinality")
    return dict(endpoint=ep, pairs=len(rows), encoder_calls=spy.call_count, torch_equal=True,
                uint8_equal=True, cache_and_logits_equal=True, per_pair=rows)


def _tree_hash(root, paths):
    h = hashlib.sha256()
    for p in sorted(paths):
        h.update(p.relative_to(root).as_posix().encode() + b"\0")
        with p.open("rb") as f:
            h.update(hashlib.file_digest(f, "sha256").digest())
    return h.hexdigest()


def _real_host(pins):
    import transformers
    from huggingface_hub import snapshot_download
    from transformers import AutoTokenizer, Qwen3_5ForConditionalGeneration

    software = Path(transformers.__file__).parent
    require(_tree_hash(software, software.rglob("*.py")) == pins["transformers"], "transformers source pin")
    path = Path(snapshot_download(repo_id=MODEL, revision=REVISION, token=False,
                                 allow_patterns=["*.safetensors", "*.json", "*.txt", "*.jinja", "*.model"]))
    weights = list(path.glob("*.safetensors"))
    configs = [p for p in path.iterdir() if p.suffix in (".json", ".txt", ".jinja", ".model")]
    require(path.name == REVISION and weights and configs and _tree_hash(path, weights) == pins["weights"]
            and _tree_hash(path, configs) == pins["tokenizer_config"], "immutable snapshot pins")
    tokenizer = AutoTokenizer.from_pretrained(path, local_files_only=True, trust_remote_code=False)
    model = Qwen3_5ForConditionalGeneration.from_pretrained(
        path, dtype=torch.bfloat16, local_files_only=True, use_safetensors=True,
        trust_remote_code=False, attn_implementation="sdpa",
    ).to("cuda").requires_grad_(False).eval()
    require(not getattr(model, "hf_device_map", None) and all(
        w.device.type == "cuda" and w.dtype == torch.bfloat16 for w in model.parameters()
    ) and all(b.device.type == "cuda" for b in model.buffers()), "offloaded or mixed host")
    cfg = model.config.text_config
    require(cfg.hidden_size == 2560 and cfg.num_hidden_layers == 32 and list(cfg.layer_types) ==
            ["linear_attention", "linear_attention", "linear_attention", "full_attention"] * 8, "host layout")
    ids = tokenizer("Read the signal.", return_tensors="pt").input_ids.to("cuda")
    return model, ids


def _pages(host, adapter, ids, pages, toy):
    device = ids.device.type
    x = torch.randn(pages, 8192, dtype=torch.cfloat, device=device)
    _memory(device, True)
    with torch.no_grad():
        prefix = adapter(x)
        packet = adapter.frontend(x, out_dtype=torch.float32).bfloat16()
        require(torch.equal(_bytes(prefix.view(pages, 116, -1)[:, :92]), _bytes(packet[:, :92])), "92 slot drift")
    setup = _memory(device)
    _, trace = _trace(host, ids, prefix, 2, toy=toy)
    del _, prefix, packet
    _memory(device, True)
    adapter.zero_grad(set_to_none=True)
    prefix = adapter(x)
    data = _inputs(host, ids, prefix)
    y = host(**data, **_kw(device, 0, data["inputs_embeds"].size(1), use_cache=False))
    logits = y.logits.reshape(-1, y.logits.size(-1))[-1].float()
    require(logits.isfinite().all(), "nonfinite differentiable output")
    logits.square().mean().backward()
    grad = adapter.W.weight.grad
    require(grad is not None and grad.numel() == 43520 and grad.isfinite().all() and grad.norm() > 0, "dead W")
    require(all(w.grad is None for model in (host, adapter.frontend) for w in model.parameters()), "frozen grad")
    return dict(pages=pages, W_grad_norm=float(grad.norm()), legacy92_equal=True, backward_cache=False,
                prefix_memory=setup, trace=trace, backward_memory=_memory(device))


def smoke_a2(device, pins=None):
    torch.manual_seed(613)
    toy = device == "cpu"
    _memory(device, True)
    if toy:
        host, ids = CausalToyHost(), torch.arange(4)[None]
    else:
        host, ids = _real_host(pins)
    loading = _memory(device)
    adapter = Qwen35HostPrefixAdapter().to(device)
    require([k for k, v in adapter.named_parameters() if v.requires_grad] == ["W.weight"], "only W")
    require(adapter.W.bias is None and adapter.W.weight.dtype == torch.float32, "W contract")
    before = [weight_hash(m) for m in (host, adapter.frontend)]
    plain, log = _trace(host, ids, None, 4, toy=toy)
    dark = torch.full((1, 8192), complex(math.nan, math.inf), dtype=torch.cfloat, device=device)
    diffs = []
    with patch.object(adapter.frontend.encoder, "forward", side_effect=AssertionError("bypass")) as spy:
        for prefix in (adapter(None), adapter(dark, torch.zeros_like(dark, dtype=torch.bool))):
            require(prefix is None, "slot insertion instead of bypass")
            other, _ = _trace(host, ids, prefix, 4, toy=toy)
            diffs.append(_compare(plain, other))
        require(not spy.call_count, "clean bypass")
    del plain, other
    cuts = {mode: _cuts(host, mode, ids, toy) for mode in ("power_only", "metadata_only")}
    profiles = []
    for count in (1, 4, 8, 16):
        gc.collect()
        profiles.append(_pages(host, adapter, ids, count, toy))
    after = [weight_hash(m) for m in (host, adapter.frontend)]
    require(before == after, "frozen weights changed")
    return dict(host="CausalToyHost" if toy else MODEL, real_4b=not toy, revision=None if toy else REVISION,
                pins=pins, load_memory=loading, cache_key=_cache_key(host), text_length=ids.numel(),
                clean_text_bypass=diffs, bypass_calls=spy.call_count, plain=log, cuts=cuts, profiles=profiles,
                params=adapter.W.weight.numel(), host_grads=0, encoder_grads=0, before=before, after=after,
                stage14b_sha256=adapter.stage14b_sha256, source_sha256=adapter.source_sha256,
                U_sha256=_hash(_bytes(adapter.frontend.u)), beta_r=adapter.frontend.beta_r, orth=adapter.orth)
