"""V2-I full116 protocol. Only the *training* token projection is reassociated.

No custom heads or changes to the materialized reader. S_absorb is applied
once, after train-only calibration and before the first optimizer update.
"""
from __future__ import annotations

import copy
import math
import time

import torch
from torch.nn import functional as F

from . import phase1_legibility_probe as leg
from . import phase1_option_a_probe as opt_a
from . import phase2_v2f_4ep_role_audit as au

V2I_ABSORB_CFG = dict(absorb=True, zero_bias=False, no_decay_1d=False, pool_factor=1.0, warmup=0)
TOKEN_SLICES = (slice(0, 64), slice(64, 88), slice(88, 92), slice(92, 116))
COMPACT_BYTES = 4096 * sum(rows * cols for rows, cols in au.DIMS) * 4
assert COMPACT_BYTES == 508_166_144


def new_probe(ep):
    """Use the stock head per leg._endpoint_out_dim: one scalar for AMP/FREQ, two for C5/TIMING."""
    if ep not in au.ENDPOINTS:
        raise ValueError("unsupported endpoint")
    out_dim = leg._endpoint_out_dim(ep)
    model = opt_a.CalibratedPhase1ShallowProbe(2560, out_dim, coord_dim=17)
    assert leg.count_trainable_params(model) == (232193 if out_dim == 1 else 232322)
    return model


def _targets(ep, examples, width):
    y = leg._build_targets_tensor(ep, examples)
    assert y.shape == (len(examples), width) and width == leg._endpoint_out_dim(ep)
    return y


def configure_v2i_probe(model, *, absorb=True, zero_bias=False, no_decay_1d=False,
                        pool_factor=1.0, warmup=0):
    """Expose the forensic switches for tests; both fits use only S_absorb."""
    n = leg.count_trainable_params(model)
    alpha = float(model.coord_scale)
    if not 0 < n <= 250000 or not math.isfinite(alpha) or alpha <= 0:
        raise ValueError("invalid trainable count or scale")
    if warmup != 0 or not math.isfinite(pool_factor) or pool_factor <= 0:
        raise ValueError("positive pool factor and zero warmup required")
    with torch.no_grad():
        if absorb:
            model.coord_proj.weight.mul_(alpha)
            model.set_coord_scale(1.0)
        if zero_bias:
            model.tok_proj.bias.zero_()
        if pool_factor != 1.0:
            model.pool_queries.mul_(pool_factor)
    decay, keep = [], []
    for name, p in model.named_parameters():
        if p.requires_grad:
            exempt = no_decay_1d and (p.ndim <= 1 or name.endswith(".bias"))
            (keep if exempt else decay).append(p)
    groups = [dict(params=ps, weight_decay=wd) for ps, wd in ((decay, 0.01), (keep, 0.0)) if ps]
    assert sum(p.numel() for g in groups for p in g["params"]) == n
    return torch.optim.AdamW(groups, lr=0.001, eps=1e-8), alpha


@torch.no_grad()
def check_forward_absorb(a, b, tokens, coords, valid):
    if a is b:
        raise ValueError("independent probe copies required")
    b.load_state_dict(a.state_dict())
    configure_v2i_probe(b, **V2I_ABSORB_CFG)
    za, da = a.eval().forward_with_diagnostics(tokens, coords, valid)
    zb, db = b.eval().forward_with_diagnostics(tokens, coords, valid)
    ca, cb = da["coord_scaled"], db["coord_scaled"]
    torch.testing.assert_close(ca, cb, rtol=2e-5, atol=1e-6)
    torch.testing.assert_close(za, zb, rtol=2e-4, atol=2e-6)
    return dict(absorb_coord_max_abs=float((ca - cb).abs().max()),
                absorb_logits_max_abs=float((za - zb).abs().max()))


def factored_bases(weights):
    ps, us, _ = weights
    return (*ps, (us[au.RECON], ps[1][1]))


@torch.no_grad()
def clone_sources(raw, h, mask):
    """Return owned storage. A contiguous view would dangle after banks exits."""
    if mask.dtype != torch.bool or mask.shape != (len(h), 116):
        raise ValueError("expected a full116 visibility mask")
    rel = h.clone()
    rel.masked_fill_(~mask[:, 92, None, None], 0.0)
    result = raw[0].clone(), raw[1].clone(), raw[2].clone(), rel
    for x, shape in zip(result, au.DIMS, strict=True):
        assert x.dtype == torch.float32 and x.shape == (len(h), *shape) and x.device.type == "cpu"
    assert sum(x.untyped_storage().nbytes() for x in result) == COMPACT_BYTES // 4096 * len(h)
    return result


def _factored_tok_proj(tok_weight, tok_bias, src_batch, bases_list, vm):
    """(X Q^T beta) W^T = X (beta W Q)^T. Mask before adding the bias."""
    parts = []
    for x, (q, beta), sl in zip(src_batch, bases_list, TOKEN_SLICES, strict=True):
        w = torch.mm(tok_weight, q) * beta
        z = F.linear(x.float(), w)
        parts.append(z * vm[:, sl, None].float())
    z = torch.cat(parts, 1)
    return z if tok_bias is None else z + tok_bias


def factored_forward(model, src_batch, bases_list, coord_feats, token_valid_mask):
    """Mirror CalibratedPhase1ShallowProbe from the first affine layer on."""
    vm = token_valid_mask.bool()
    tok = _factored_tok_proj(model.tok_proj.weight, model.tok_proj.bias, src_batch, bases_list, vm)
    coord = model.coord_proj(coord_feats.float())
    if float(model.coord_scale) != 1.0:
        coord = model.coord_scale * coord
    x = model.in_norm(tok + coord)
    kpm = ~vm
    all_masked = kpm.all(1)
    if all_masked.any():
        kpm[all_masked, 0] = False
    attn, _ = model.self_attn(x, x, x, key_padding_mask=kpm, need_weights=False)
    h = model.sa_norm(x + attn)
    q = model.pool_queries.expand(len(h), -1, -1)
    pooled, _ = model.pool_attn(q, h, h, key_padding_mask=kpm, need_weights=False)
    return model.mlp(model.pool_norm(pooled).flatten(1))


@torch.no_grad()
def compute_train_only_coord_scale_factored(probe, sources_full, bases_list, coord_feats,
                                           token_valid_mask, *, eps=1e-8, alpha_min=1e-3,
                                           alpha_max=10.0, calib_split_id=au.TRAIN, batch_size=256):
    """Centered, bias-free RMS over valid training rows; FP64 sum of squares."""
    n = len(coord_feats)
    if (calib_split_id != au.TRAIN or not n or batch_size < 1 or len(sources_full) != 4
            or any(len(x) != n for x in sources_full) or coord_feats.shape != (n, 116, 17)
            or token_valid_mask.shape != (n, 116) or token_valid_mask.dtype != torch.bool):
        raise ValueError("invalid training split or tensor shapes")
    if not (0 < eps < math.inf and 0 < alpha_min <= alpha_max < math.inf):
        raise ValueError("invalid calibration limits")
    count = 0
    sums = [0.0, 0.0]
    for start in range(0, n, batch_size):
        sl = slice(start, start + batch_size)
        src = [x[sl] for x in sources_full]
        c, vm = coord_feats[sl].float(), token_valid_mask[sl]
        if not all(torch.isfinite(x).all() for x in (*src, c)):
            raise ValueError("nonfinite calibration input")
        t = _factored_tok_proj(probe.tok_proj.weight, None, src, bases_list, vm)
        for i, z in enumerate((t, probe.coord_proj(c))):
            centered = z - z.mean(-1, keepdim=True)
            sums[i] += float(centered[vm].double().square().sum())
        count += int(vm.sum())
    if count == 0 or not all(map(math.isfinite, sums)):
        raise ValueError("empty or nonfinite calibration")
    st, sc = (math.sqrt(s / (count * probe.width)) for s in sums)
    raw = 1.0 if st <= eps else st / max(sc, eps)
    alpha = 1.0 if st <= eps else min(max(raw, alpha_min), alpha_max)
    return dict(alpha=alpha, raw_alpha=raw, S_t=st, S_c=sc, alpha_min=alpha_min, alpha_max=alpha_max,
                alpha_clipped=alpha != raw, st_zero_fallback=st <= eps, eps=eps,
                calib_split_id=calib_split_id, valid_token_count=count)


def verify_factored_parity(ep, sources_full, bases_list, weights, d, *, batch_size=128, seed=2242900):
    """Independent materialization on train[:128], before any full116 fit."""
    if d.info["split"] != au.TRAIN or not 0 < batch_size <= min(128, len(d.coords)):
        raise ValueError("only a training prefix is permitted")
    sl = slice(batch_size)
    c, vm = d.coords[sl], d.mask[sl]
    raw = [x[sl] for x in sources_full]
    tokens = au.legacy.synthesize(au.PACKET, raw, weights, vm[:, 92])
    assert tokens.shape == (batch_size, 116, 2560)
    src = (*raw[:3], torch.where(vm[:, 92, None, None], raw[3], 0.0))
    torch.manual_seed(seed)
    ref = new_probe(ep)
    fact = copy.deepcopy(ref)
    a = opt_a.compute_train_only_coord_scale(ref, tokens, c, vm, calib_split_id=au.TRAIN)
    b = compute_train_only_coord_scale_factored(fact, src, bases_list, c, vm)
    assert a["valid_token_count"] == b["valid_token_count"] and a["S_c"] == b["S_c"]
    diff = {k + "_rel_diff": abs(b[k] - a[k]) / max(a[k], 1e-12) for k in ("S_t", "alpha")}
    assert max(diff.values()) < 1e-5, diff
    for model in (ref, fact):
        model.set_coord_scale(a["alpha"])
    y = _targets(ep, d.examples[sl], ref.out_dim)
    out = ref(tokens, c, vm)
    alt = factored_forward(fact, src, bases_list, c, vm)
    diff["forward_max_abs"] = float((out.detach() - alt.detach()).abs().max())
    assert diff["forward_max_abs"] < 1e-5, diff
    for pred in (out, alt):
        leg._compute_probe_loss(ep, pred, y).backward()

    def relative(x, z):
        return float((x - z).norm() / x.norm().clamp_min(1e-12))

    grads = [torch.cat([p.grad.flatten() for p in m.parameters()]) for m in (ref, fact)]
    diff["grad_rel_l2"] = relative(*grads)
    diff["tok_grad_rel_l2"] = relative(ref.tok_proj.weight.grad, fact.tok_proj.weight.grad)
    assert diff["grad_rel_l2"] < 1e-4 and diff["tok_grad_rel_l2"] < 1e-4, diff
    diff.update(check_forward_absorb(ref, fact, tokens, c, vm))
    return dict(endpoint=ep, split=au.TRAIN, seed=seed, batch_size=batch_size,
                materialized_shape=list(tokens.shape), **diff, passed=True)


def _fit(ep, sources_full, bases_list, d, seed, z, progress):
    assert d.info["split"] == au.TRAIN and len(d.examples) == len(d.coords) == 4096
    assert sum(x.untyped_storage().nbytes() for x in sources_full) == COMPACT_BYTES
    start = time.perf_counter()
    torch.manual_seed(seed)
    model = new_probe(ep)
    params = leg.count_trainable_params(model)
    calib = compute_train_only_coord_scale_factored(model, sources_full, bases_list, d.coords, d.mask)
    model.set_coord_scale(calib["alpha"])
    opt, absorbed = configure_v2i_probe(model, **V2I_ABSORB_CFG)
    assert float(model.coord_scale) == 1.0 and len(opt.param_groups) == 1
    sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=1280, eta_min=0.00005)
    y = _targets(ep, d.examples, model.out_dim)
    g = torch.Generator().manual_seed(seed)
    steps, trajectory = 0, []
    for epoch in range(40):
        c, target = d.coords, y
        if z is not None:
            c, target = au.apply_role_permutation(c, y, z[epoch].repeat(2), ep)
            assert torch.equal(c[~d.mask], d.coords[~d.mask])
        losses = []
        for idx in torch.randperm(len(c), generator=g).split(128):
            opt.zero_grad(set_to_none=True)
            batch = [x[idx] for x in sources_full]
            pred = factored_forward(model, batch, bases_list, c[idx], d.mask[idx])
            loss = leg._compute_probe_loss(ep, pred, target[idx])
            if not torch.isfinite(loss):
                raise FloatingPointError("nonfinite probe loss")
            loss.backward()
            norm = torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0, error_if_nonfinite=True)
            opt.step()
            sched.step()
            steps += 1
            losses.append(float(loss.detach()))
            del pred, loss, batch
        if epoch + 1 in (4, 12, 20, 28, 40):
            point = dict(epoch=epoch + 1, step=steps, mean_loss=sum(losses) / len(losses),
                         last_batch_loss=losses[-1], grad_norm=float(norm), elapsed_s=time.perf_counter() - start)
            trajectory.append(point)
            if progress is not None:
                progress(point)
    assert steps == 1280
    model.zero_grad(set_to_none=True)
    stats = dict(probe_kind="shallow_with_coords", endpoint=ep, seed=seed, total_steps=steps,
                 n_params=params, out_dim=model.out_dim, use_coords=True, config="S_absorb",
                 cfg_flags=dict(V2I_ABSORB_CFG), calib=calib, absorbed_alpha=absorbed,
                 coord_scale=float(model.coord_scale), effective_coord_scale=float(model.coord_scale),
                 train_final_loss=losses[-1], trajectory=trajectory, train_wall_s=time.perf_counter() - start,
                 compact_bytes=COMPACT_BYTES, train_projection="associative_fp32")
    if z is not None:
        stats["role_sha256"] = au.tensor_hash(z)
    return model.eval().requires_grad_(False), stats


def fit_a_v2i(ep, sources_full, bases_list, d, z, *, seed=2241900, progress=None):
    if ep not in au.ROLE or z.dtype != torch.bool or z.shape != (40, 2048):
        raise ValueError("Design A requires the fixed paired schedule")
    if au.tensor_hash(z) != d.info["roles"]["digest"]:
        raise ValueError("role schedule mismatch")
    return _fit(ep, sources_full, bases_list, d, seed, z, progress)


def fit_full_v2i(ep, sources_full, bases_list, d, *, seed=2241900, progress=None):
    if ep not in (au.TIME, au.FREQ) or d.coords[..., 10:14].count_nonzero():
        raise ValueError("Design B requires the null query")
    return _fit(ep, sources_full, bases_list, d, seed, None, progress)
