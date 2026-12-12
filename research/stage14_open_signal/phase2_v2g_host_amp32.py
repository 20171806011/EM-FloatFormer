"""G2 numerical and causal prefix contracts. The host sentinel is NOT a 4B model."""

import copy
from dataclasses import replace
from types import SimpleNamespace

import torch
from torch import nn

from .iq_frontend import AcquisitionMetadata, ReversibleIQFrontend, PAGE_SAMPLES
from .phase2_relational_encoder import STAGE14B_FULL_SHA256
from .phase2_v2_116tok import REL, build_phase2_v2_116_coord_features
from .phase2_v2f_encoder import Bank, bank_inputs, V2F116Frontend, V2F_VARIANTS


def _finite(*xs):
    if any(not torch.isfinite(t).all() for t in xs):
        raise FloatingPointError("non-finite numerical island")


def _state(opt, params):
    _finite(*params)
    for w, s in opt.state.items():
        if w not in set(params):
            raise ValueError("stale state")
        for k, v in s.items():
            if torch.is_tensor(v):
                if v.dtype != torch.float32 or (k != "step" and v.shape != w.shape):
                    raise TypeError("optimizer must have matching FP32 moments")
                _finite(v)
        if (
            isinstance(opt, torch.optim.AdamW)
            and s
            and not {"step", "exp_avg", "exp_avg_sq"} <= s.keys()
        ):
            raise ValueError("incomplete AdamW state")


def amp32_step(iq, acquired, target, base_fn, net_pair, ref_pair, loss32, opt, sched=None):
    """FP32 master update. Pairs are (audited real body, FP32 head).

    A Bank consumes the visible normalized waveform, NOT the prior or a proxy.
    Its own whitelist is narrower than the generic real body. F-only is
    explicitly (base_fn,ref_pair)=(None,None). Decoder params may be in opt.
    """
    dev = iq.device.type
    if dev == "cuda":
        if not torch.cuda.is_bf16_supported(including_emulation=False):
            raise RuntimeError("native BF16 required")
        torch.backends.cuda.matmul.allow_tf32 = False
        torch.backends.cudnn.allow_tf32 = False
        torch.backends.cuda.matmul.allow_bf16_reduced_precision_reduction = False
    if iq.is_complex():
        iq = torch.view_as_real(iq.resolve_conj())
    if (
        not iq.is_floating_point()
        or iq.shape != (*acquired.shape, 2)
        or acquired.shape != target.shape
        or acquired.dtype != torch.bool
        or target.dtype != torch.bool
        or acquired.device != iq.device
        or target.device != iq.device
    ):
        raise ValueError("I/Q mask")
    params = [w for group in opt.param_groups for w in group["params"]]
    masters = set(params)
    if (
        len(masters) != len(params)
        or not params
        or any(not w.requires_grad or w.dtype != torch.float32 for w in params)
    ):
        raise TypeError("unique trainable FP32 masters required")
    if (ref_pair is None) != (base_fn is None):
        raise ValueError("reference and base must be paired")
    for pair in (net_pair, ref_pair):
        if pair is None:
            continue
        for mod in pair:
            if not isinstance(mod, nn.Module):
                raise TypeError("module pair")
            for w in mod.parameters():
                if w.dtype != torch.float32:
                    raise TypeError("FP32 master required")
                if pair is ref_pair and (w.requires_grad or w in masters):
                    raise ValueError("freeze reference")
                if pair is net_pair and w.requires_grad and w not in masters:
                    raise ValueError("unowned parameter")
                _finite(w)
    _state(opt, params)
    opt.zero_grad(set_to_none=True)
    with torch.autocast(dev, enabled=False):
        mask = acquired & ~target
        x = torch.where(mask[..., None], iq, 0.0).float()
        _finite(x)
        if not mask.any(-1).all() or not (acquired & target).any():
            raise ValueError("skip empty visible or target batches, including weight decay")
        with torch.no_grad():
            if base_fn is not None:
                b = base_fn(x, mask)
                if b.dtype != torch.float32:
                    raise TypeError("FP32 frozen base")
                _finite(b)
            else:
                b = None
        args = bank_inputs(x, mask) if isinstance(net_pair[0], Bank) else None

        def branch(pair):
            body, head = pair
            if isinstance(body, Bank):
                z = body(*args, amp=True).reshape(
                    *mask.reshape(len(mask), -1, mask.shape[-1]).shape[:2], 24, 192
                )
            else:
                if b is None:
                    raise ValueError("real body requires a base")
                with torch.autocast(dev, dtype=torch.bfloat16, cache_enabled=False):
                    z = body(b)
            _finite(z)
            out = head(z.float())
            if out.dtype != torch.float32 or (b is not None and out.shape != b.shape):
                raise TypeError("FP32 head matching the base")
            _finite(out)
            return out

        if ref_pair is not None:
            with torch.no_grad():
                r = branch(ref_pair)
            f = branch(net_pair)
            h = b - 0.25 * (r - f)
        else:
            h = branch(net_pair)
        _finite(h)
        loss = loss32(h)
        if loss.dtype != torch.float32 or loss.ndim:
            raise TypeError("FP32 scalar loss required")
        _finite(loss)
    try:
        loss.backward()
        if any(w.grad is None for w in params):
            raise RuntimeError("unused parameter")
        if any(not w.grad.isfinite().all() for w in params):
            raise RuntimeError("nonfinite gradient")
        norm = nn.utils.clip_grad_norm_(params, 1.0, error_if_nonfinite=True)
    except BaseException:
        opt.zero_grad(set_to_none=True)
        raise
    # No writes to parameters or moments until all preconditions hold. A failed
    # postcondition must restore even the first lazily-created AdamW state.
    old = [w.detach().clone() for w in params]
    moments = copy.deepcopy(opt.state_dict())
    schedule = copy.deepcopy(sched.state_dict()) if sched is not None else None
    try:
        opt.step()
        _state(opt, params)
        if sched is not None:
            sched.step()
    except BaseException:
        with torch.no_grad():
            for w, v in zip(params, old):
                w.copy_(v)
        opt.load_state_dict(moments)
        if sched is not None:
            sched.load_state_dict(schedule)
        opt.zero_grad(set_to_none=True)
        raise
    return h.detach(), loss.detach(), norm


def _public_rel(ms, visible):
    # Empty query, public acquisition metadata only. Do not reuse probe coordinates.
    examples = [SimpleNamespace(metadata=m, endpoint=None, query_intervals=()) for m in ms]
    c = build_phase2_v2_116_coord_features(examples)[:, REL].to(visible.device)
    c[..., 7] = visible.float().reshape(len(ms), 8, -1).mean(-1).repeat(1, 3)
    c[..., 14] = visible.float().mean(-1, True)
    if c[..., 10:14].count_nonzero():
        raise ValueError("query leak")
    return c


class Qwen35HostPrefixAdapter(nn.Module):
    """One request at a time, ordered [pages,8192] or [...,2]. No learned text path.

    load_source hashes both the stage14b file and the relational checkpoint.
    An injected source must match the independently loaded frozen state.
    """

    def __init__(self, source=None, *, mode="full", encoder_variant=V2F_VARIANTS[1]):
        super().__init__()
        from .phase2_v2_116tok_cpu_ablation import load_source, RECON

        pinned, legacy, self.source_sha256 = load_source(RECON)
        self.stage14b_sha256 = STAGE14B_FULL_SHA256
        if source is not None:
            state = source.state_dict()
            if state.keys() != pinned.state_dict().keys() or any(
                not torch.equal(state[k], v) for k, v in pinned.state_dict().items()
            ):
                raise ValueError("checkpoint mismatch")
        if not isinstance(legacy, ReversibleIQFrontend):
            raise TypeError("legacy frontend")
        self.frontend = V2F116Frontend(pinned, mode=mode, encoder_variant=encoder_variant)
        self.mode = mode
        u = self.frontend.u
        with torch.no_grad():
            q = torch.cat(
                [p.orthogonal_weight() for p in (legacy.raw_proj, legacy.spec_proj, legacy.meta_proj)], 1
            )
            self.orth = max(
                float(torch.linalg.matrix_norm(v, 2)) for v in (q.T @ u, u.T @ u - torch.eye(192))
            )
        if u.shape != (2560, 192) or not self.orth < 1e-4:
            raise ValueError("projector contract")
        self.W = nn.Linear(17, 2560, bias=False)
        nn.init.normal_(self.W.weight, std=0.001)

    def forward(self, iq, acquired=None, target=None, page_valid_mask=None, metadata=None):
        if iq is None:
            return None
        dev = self.frontend.u.device
        x = torch.as_tensor(iq, device=dev)
        if not x.is_complex():
            if not x.is_floating_point() or x.shape[-1] != 2:
                raise ValueError("I/Q pair")
            x = torch.view_as_complex(x.float().contiguous())
        single = x.ndim == 1
        if single:
            x = x[None]
        if x.ndim != 2 or x.shape[-1] != PAGE_SAMPLES:
            raise ValueError("one request [pages,8192]")
        n = len(x)
        ms = (
            [metadata or AcquisitionMetadata()] * n
            if metadata is None or isinstance(metadata, AcquisitionMetadata)
            else list(metadata)
        )
        if len(ms) != n:
            raise ValueError("metadata length")

        def mask(m, shape, default):
            if m is None:
                return torch.full(shape, default, dtype=torch.bool, device=dev)
            m = torch.as_tensor(m, device=dev)
            if single and m.shape == shape[1:]:
                m = m[None]
            if m.dtype != torch.bool or m.shape != shape:
                raise ValueError("exact boolean masks")
            return m

        v = (
            mask(acquired, x.shape, True)
            & ~mask(target, x.shape, False)
            & mask(page_valid_mask, (n,), True)[:, None]
        )
        v &= (
            torch.arange(PAGE_SAMPLES, device=dev)
            < torch.tensor([m.valid_samples for m in ms], device=dev)[:, None]
        )
        active = v.any(-1)
        if not active.any():
            return None
        ms = [replace(m, clip_fraction=None) for m, k in zip(ms, active.tolist()) if k]
        if len(ms) > 32:
            raise ValueError("page cap")
        with torch.autocast(dev.type, enabled=False):
            v = v[active]
            # G2 host metadata cut is stronger than legacy meta_only: also remove measured RMS.
            y = x[active] if self.mode != "metadata_only" else torch.zeros_like(x[active])
            packet = self.frontend(y, ms, sample_valid_mask=v, out_dtype=torch.float32)
            if self.mode == "full":
                if self.W.weight.dtype != torch.float32:
                    raise TypeError("FP32 W")
                rel = packet[:, REL] + self.W(_public_rel(ms, v))
                packet = torch.cat((packet[:, :92], rel), 1)
            _finite(packet)
            out = packet.bfloat16().reshape(1, -1, 2560)
            _finite(out)
            return out


def prefill_host(host, prefix, **kw):
    if prefix is None:
        return host(**kw)
    ids = kw["input_ids"]
    if (
        ids.shape[0] != 1
        or kw["attention_mask"].shape != ids.shape
        or not kw["attention_mask"].all()
        or kw.get("cache") is not None
        or prefix.shape[0] != 1
        or prefix.dtype != torch.bfloat16
    ):
        raise ValueError("unpadded single prefill, BF16, empty cache")
    e = torch.cat((prefix, host.get_input_embeddings()(ids)), 1)
    if e.size(1) > 4096:
        raise ValueError("context length")
    return host(
        inputs_embeds=e,
        attention_mask=torch.ones(e.shape[:2], dtype=torch.long, device=e.device),
        position_ids=torch.arange(e.size(1), device=e.device)[None],
        use_cache=True,
        logits_to_keep=1,
    )


def decode_next_token(host, cache, token):
    n = cache.n if hasattr(cache, "n") else cache.get_seq_length()
    if token.shape != (1, 1):
        raise ValueError("one token")
    return host(
        input_ids=token,
        cache=cache,
        use_cache=True,
        logits_to_keep=1,
        attention_mask=torch.ones(1, n + 1, dtype=torch.long, device=token.device),
        position_ids=torch.tensor([[n]], device=token.device),
    )


class CausalToyHost(nn.Module):
    """BF16 text embeddings and logits, reduced FP32 causal state sentinel only."""

    def __init__(self):
        super().__init__()
        self.emb = nn.Embedding(16, 2560, dtype=torch.bfloat16)
        self.out = nn.Linear(2560, 16, bias=False).bfloat16()
        self.eval().requires_grad_(False)

    def get_input_embeddings(self):
        return self.emb

    def forward(self, input_ids=None, inputs_embeds=None, cache=None, **kw):
        self.last = (input_ids, cache, kw)
        e = inputs_embeds if input_ids is None else self.emb(input_ids)
        assert (
            (input_ids is None) != (inputs_embeds is None)
            and e.dtype == torch.bfloat16
            and e.shape[-1] == 2560
        )

        def zeros(*shape):
            return torch.zeros(*shape, device=e.device)

        c = (
            cache
            if cache is not None
            else SimpleNamespace(n=0, kv=zeros(0, 2, 8), s=zeros(2560), conv=zeros(4, 8))
        )
        n = e.shape[1]
        p = kw["position_ids"]
        a = kw["attention_mask"]
        assert a.shape == (1, c.n + n) and p.shape == (1, n)
        for u, i, ok in zip(e[0].float(), p[0], a[0, -n:]):
            c.conv = torch.cat([c.conv[1:], u[:8][None]])
            c.s = c.s * 0.75 + u * ok + 0.001 * i
            c.kv = torch.cat([c.kv, u[:16].view(1, 2, 8)])
        c.n += n
        return SimpleNamespace(logits=self.out(c.s.bfloat16()), cache=c)
