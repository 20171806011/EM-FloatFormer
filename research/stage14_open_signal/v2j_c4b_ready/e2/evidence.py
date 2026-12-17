"""Pinned 5.24 cache ABI and numerical evidence. No network, loader, or authority."""
from dataclasses import dataclass
import hashlib
import json
import math

import torch
from transformers.cache_utils import DynamicCache, DynamicLayer, LinearAttentionLayer


class ProbeError(RuntimeError):
    pass


def need(condition, reason):
    if not condition:
        raise ProbeError(reason)


def sha(x):
    # Do not compare the floating values with torch.equal: signed zeros differ.
    b = x.detach().contiguous().view(torch.uint8).cpu().numpy()
    return hashlib.sha256(memoryview(b)).hexdigest()


def digest(x):
    return hashlib.sha256(json.dumps(x, sort_keys=True, separators=(",", ":"),
                                     allow_nan=False).encode()).hexdigest()


def members(x, keys):
    need(set(vars(x)) == set(keys.split()), "schema: hidden or missing cache field")


def state0(mapping, expected=None):
    need(type(mapping) is dict and len(mapping) == 1 and type(next(iter(mapping))) is int
         and 0 in mapping, "schema: non-singleton state map")
    if expected is not None:
        need(type(mapping[0]) is type(expected) and mapping[0] == expected, "linear flag")
    return mapping[0]


def abi(t, shape, dtype, device, field):
    need(type(t) is torch.Tensor and tuple(t.shape) == shape and t.layout == torch.strided
         and t.dtype == dtype and t.device == device and not t.requires_grad, "invalid " + field)
    need(t.numel() and (not t.is_floating_point() or torch.isfinite(t).all()), "nonfinite " + field)


def slots(cache, cfg, n, d):
    """Exact DynamicCache layout; non-KV layers have no own token counter."""
    need(type(cache) is DynamicCache, "schema: wrong cache")
    members(cache, "layers offloading layer_class_to_replicate")
    need(cache.offloading is False and cache.layer_class_to_replicate is None
         and type(cache.layers) is list and len(cache.layers) == cfg.num_hidden_layers,
         "schema: root")
    out = {}
    for i, (layer, kind) in enumerate(zip(cache.layers, cfg.layer_types, strict=True)):
        if kind == "full_attention":
            need(type(layer) is DynamicLayer, "schema: KV class")
            members(layer, "keys values is_initialized device")
            need(layer.is_initialized is True and layer.device == d, "KV flag")
            need(layer.get_seq_length() == n and cache.get_seq_length(i) == n, "KV cursor")
            for role in ("keys", "values"):
                t = getattr(layer, role)
                abi(t, (1, cfg.num_key_value_heads, n, cfg.head_dim), torch.bfloat16, d, role)
                out[f"{i}.{role}"] = t
        else:
            need(kind == "linear_attention" and type(layer) is LinearAttentionLayer,
                 "schema: linear class")
            members(layer, "number_of_states conv_states recurrent_states is_conv_states_initialized "
                           "is_recurrent_states_initialized has_previous_state conv_kernel_size "
                           "device dtype record_past")
            need(layer.device == d and layer.dtype == torch.bfloat16 and layer.record_past is False
                 and type(layer.number_of_states) is int and layer.number_of_states == 1, "linear flag")
            for key in ("is_conv_states_initialized", "is_recurrent_states_initialized",
                        "has_previous_state"):
                state0(getattr(layer, key), True)
            state0(layer.conv_kernel_size, cfg.linear_conv_kernel_dim)
            nk, nv = cfg.linear_num_key_heads, cfg.linear_num_value_heads
            dk, dv = cfg.linear_key_head_dim, cfg.linear_value_head_dim
            conv, recurrent = state0(layer.conv_states), state0(layer.recurrent_states)
            abi(conv, (1, 2 * nk * dk + nv * dv, cfg.linear_conv_kernel_dim),
                torch.bfloat16, d, "conv")
            abi(recurrent, (1, nv, dk, dv), torch.float32, d, "recurrent")
            out[f"{i}.conv"] = conv
            out[f"{i}.recurrent"] = recurrent
    need(cache.get_seq_length() == n and len(out) == 2 * cfg.num_hidden_layers, "global cursor")
    if cfg.num_hidden_layers == 32:
        need(sum(x.numel() * x.element_size() for x in out.values()) == 51904512 + 32768*n,
             "logical native payload")
    return out


def clock(mask, position, start, end, device):
    # Independent specification: no call to the candidate mask / position builder.
    abi(mask, (1, end), torch.long, device, "mask")
    abi(position, (1, end - start), torch.long, device, "position")
    need(mask.tolist() == [[1] * end], "mask differs from dense oracle")
    need(position.tolist() == [list(range(start, end))], "position differs from clock oracle")


@dataclass
class Frame:
    cache: object
    logits: torch.Tensor
    mask: torch.Tensor
    position: torch.Tensor
    cursor: int
    input_sha256: str


def state_record(tensors):
    rows = {}
    for key, t in tensors.items():
        rows[key] = dict(dtype=str(t.dtype), shape=list(t.shape), stride=list(t.stride()),
                         sha256=sha(t), logical_bytes=t.numel() * t.element_size(),
                         storage_bytes=t.untyped_storage().nbytes(),
                         cursor_source="own_kv_length" if key.endswith((".keys", ".values"))
                         else "global_only")
    return rows


def observe(live, cfg, device):
    """live: [(frame, independently expected start, independently expected end)]."""
    objects, spans, records = set(), [], []

    def remember(x):
        need(id(x) not in objects, "shared mutable identity")
        objects.add(id(x))

    def tensor(x):
        remember(x)
        backing = x.untyped_storage()
        address, size = backing.data_ptr(), backing.nbytes()
        need(address > 0 and size >= x.numel() * x.element_size(), "invalid storage")
        spans.append((address, address + size))

    for f, start, end in live:
        need(type(f.cursor) is int and f.cursor == end and 0 <= start < end, "cursor oracle")
        clock(f.mask, f.position, start, end, device)
        abi(f.logits, (1, 1, cfg.vocab_size), torch.bfloat16, device, "logits")
        values = slots(f.cache, cfg, end, device)
        for item in (f, f.cache, f.cache.layers):
            remember(item)
        for layer in f.cache.layers:
            remember(layer)
            for member in vars(layer).values():
                if isinstance(member, (list, dict)):
                    remember(member)
        for t in [f.mask, f.position, f.logits, *values.values()]:
            tensor(t)
        rows = state_record(values)
        records.append(dict(cursor=end, start=start, input_sha256=f.input_sha256,
                            logits_sha256=sha(f.logits), token=int(f.logits.argmax()),
                            position_sha256=sha(f.position), mask_sha256=sha(f.mask),
                            cache_sha256=digest(rows), slots=rows))
    spans.sort()
    need(all(x[1] <= y[0] for x, y in zip(spans, spans[1:])), "storage alias")
    return records


def difference(x, y, *, logits=False):
    """Whole reference x versus split y. Historical alarm, never an O tolerance."""
    need(x.shape == y.shape and x.dtype == y.dtype and x.numel() > 0, "metric shape")
    a, b = x.detach().float().reshape(-1), y.detach().float().reshape(-1)
    need(torch.isfinite(a).all() and torch.isfinite(b).all(), "nonfinite metric")
    delta = b - a
    rx, ry, err = [torch.linalg.vector_norm(t) for t in (a, b, delta)]
    cos = (a @ b) / (rx * ry).clamp_min(1e-30)
    rx, ry, err, peak, cos = torch.stack([rx, ry, err, delta.abs().max(), cos]).tolist()
    need(all(math.isfinite(v) for v in (rx, ry, err, peak, cos)), "metric overflow")
    rms = rx / math.sqrt(a.numel())
    rel = err / rx if rx else None
    cosine = max(-1., min(1., cos)) if rx and ry else None
    peak_rms = peak / rms if rms else None
    limit = (1/32, .999, .5) if logits else (1/16, .998, 1.)
    ok = (peak <= 2**-16 if rms < 2**-16 else
          (rel <= limit[0] and cosine is not None and cosine >= limit[1] and peak_rms <= limit[2]))
    diff = (x.contiguous().view(torch.uint8) != y.contiguous().view(torch.uint8)).flatten()
    first = int(diff.to(torch.uint8).argmax()) if diff.any() else None
    row = dict(first_byte=first, exact=first is None, relative_l2=rel, cosine=cosine,
               max_abs=peak, peak_over_ref_rms=peak_rms, ref_rms=rms)
    if logits:
        top, second = a.topk(2).values.tolist()
        reference, split = int(a.argmax()), int(b.argmax())
        row.update(reference_token=reference, split_token=split, same_argmax=reference == split,
                   margin=top-second, strict_margin=top-second > 2*peak,
                   reference_tied=top == second, split_tied=float(b.topk(2).values.diff()[0]) == 0.,
                   reference_sha256=sha(x), split_sha256=sha(y))
        ok = ok and reference == split
    row["diagnostic_pass"] = ok
    return row
