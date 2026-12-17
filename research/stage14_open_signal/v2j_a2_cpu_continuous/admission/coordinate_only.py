"""A2 admission adapter. No optimizer, fit, packet builder or new tolerance here."""
from __future__ import annotations
from contextlib import contextmanager, ExitStack
import math
import sys
from unittest.mock import patch

from materialize_a2 import need

FLAGS = dict(absorb=True, zero_bias=False, no_decay_1d=False, pool_factor=1.0, warmup=0)


def tensor_hash(t):
    import torch
    from hashlib import sha256
    return sha256(memoryview(t.detach().contiguous().view(-1).view(torch.uint8).numpy()).cast("B")).hexdigest()


def probe_hash(m):
    from materialize_a2 import content_digest
    return content_digest({k: tensor_hash(t) for k, t in m.state_dict().items()})


def exact_flags(flags):
    return isinstance(flags, dict) and set(flags) == set(FLAGS) and all(
        type(flags[k]) is type(v) and flags[k] == v for k, v in FLAGS.items())


def absorb_coordinate_only(pp, probe, **flags):
    """The only trainable tensor touched on the disposable comparison copy is Wc.

    Wc' = alpha Wc, alpha' = 1. No optimizer factory, assignment of gradients,
    step, clipping, scheduling, bias reset or query scaling. Validate before writing.
    """
    import torch
    need(exact_flags(flags) and exact_flags(pp.V2I_ABSORB_CFG), "not frozen S_absorb")
    need(type(probe) is pp.opt_a.CalibratedPhase1ShallowProbe, "wrong probe class")
    a, w = probe.coord_scale, probe.coord_proj.weight
    n = pp.leg.count_trainable_params(probe)
    need(probe.coord_proj.bias is None and w.shape == (64, 17) and
         probe.tok_proj.weight.shape == (64, 2560) and
         n == {1: 232193, 2: 232322}.get(probe.out_dim) and
         a.ndim == 0 and not a.requires_grad and
         all(t.dtype == torch.float32 and t.device.type == "cpu"
             for t in (*probe.parameters(), a)), "nonstandard probe state")
    alpha = float(a)
    need(math.isfinite(alpha) and alpha > 0, "invalid coord_scale")
    with torch.no_grad():
        need(torch.isfinite(w * alpha).all(), "nonfinite coordinate projection")
        w.mul_(alpha)
        probe.set_coord_scale(1.0)
    return alpha


@contextmanager
def no_optimizer_parity(pp):
    """Scoped to one isolated admission process. Keep the original checker and its gates.

    Only the exact call from the pinned check_forward_absorb to configure_v2i_probe
    is intercepted. The original fit API is unusable throughout and restored on exit.
    """
    import torch
    from linux_guard import current_guards
    current_guards()
    check = pp.check_forward_absorb
    configure = pp.configure_v2i_probe
    original = check.__wrapped__
    need(original.__globals__ is vars(pp) and original.__name__ == "check_forward_absorb"
         and configure.__name__ == "configure_v2i_probe" and exact_flags(pp.V2I_ABSORB_CFG),
         "unexpected or nested protocol")
    denied, calls = [], []

    def stop(*args, **kwargs):
        denied.append("optimizer_or_fit")
        raise RuntimeError("A2 prohibits optimizer construction, step or fit")

    def checked(a, b, tokens, coords, valid):
        current_guards()
        need(a is not b and a.coord_proj.weight.data_ptr() != b.coord_proj.weight.data_ptr()
             and a.coord_scale.data_ptr() != b.coord_scale.data_ptr(), "aliased probe copies")
        need(tokens.ndim == 3 and tokens.shape[0] == 128 and tokens.shape[1] in (92, 116)
             and tokens.shape[2] == 2560 and coords.shape == (*tokens.shape[:2], 17)
             and valid.shape == tokens.shape[:2] and valid.dtype == torch.bool
             and tokens.dtype == coords.dtype == torch.float32 and
             all(t.device.type == "cpu" for t in (tokens, coords, valid)) and valid.any(),
             "wrong admission tensor geometry")
        need(tokens.shape[1] != 92 or not coords[..., 16].count_nonzero(), "invalid prefix")
        hits = []

        def absorb_in_check(probe, **flags):
            need(not hits and sys._getframe(1).f_code is original.__code__ and
                 probe is b and not torch.is_grad_enabled(), "unexpected call to scale-only adapter")
            alpha = absorb_coordinate_only(pp, probe, **flags)
            hits.append(alpha)
            # check_forward_absorb deliberately discards this return value.
            return None, alpha

        need(pp.configure_v2i_probe is configure, "configuration drift")
        with patch.object(pp, "configure_v2i_probe", absorb_in_check):
            stats = check(a, b, tokens, coords, valid)
        need(hits == [float(a.coord_scale)] and float(b.coord_scale) == 1.0
             and torch.equal(b.coord_proj.weight, a.coord_proj.weight * hits[0]),
             "missing or incorrect absorption")
        calls.append(dict(length=tokens.shape[1], alpha=hits[0], absorbed_sha256=probe_hash(b), **stats))
        return stats

    with ExitStack() as stack:
        for obj, name in ((torch.optim.Optimizer, "__init__"),
                          (torch.optim.AdamW, "__init__"), (torch.optim.AdamW, "step"),
                          (torch.optim.SGD, "__init__"), (torch.optim.SGD, "step"),
                          (pp, "_fit"), (pp, "fit_full_v2i"), (pp, "fit_a_v2i")):
            stack.enter_context(patch.object(obj, name, stop))
        stack.enter_context(patch.object(pp, "check_forward_absorb", checked))
        yield calls
        need(not denied, "optimizer or fit attempted inside repaired parity")
    need(pp.check_forward_absorb is check and pp.configure_v2i_probe is configure,
         "failed to restore pinned protocol")
    current_guards()
