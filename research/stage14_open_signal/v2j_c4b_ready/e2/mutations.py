"""Negative tests on the reduced real class. Never run mutations on native state."""
import copy

import torch

from .cache_probe import Probe, audit_page, trace_text
from .evidence import ProbeError, difference, need, sha, slots, state_record


def expect_failure(faults, label, expected, action):
    try:
        action()
    except ProbeError as e:
        if expected not in str(e):
            raise AssertionError(f"{label}: unexpected guard {e}") from e
        faults[label] = expected
        return
    raise AssertionError("uncaught injected fault: " + label)


@torch.no_grad()
def mutations(model, frontend, iq, acquired):
    p = Probe(model, True)
    p.path = "fault"
    x = frontend(iq, acquired, mode="full")
    root, _ = p.step(x, None, 0, "setup")
    q = p.ids(p.q["A"])
    finished, _ = p.step(q, p.clone(root), 116, "setup.A")
    faults = {}

    def reject(label, why, action):
        expect_failure(faults, label, why, action)

    def mutate(label, why, effect, source=root):
        def go():
            bad = copy.deepcopy(source)
            effect(bad[0])
            p.guard(bad)
        reject(label, why, go)

    def changed(label, effect, source=root):
        def go():
            idle = copy.deepcopy(source)
            with p.holding(idle):
                effect(idle[0])
                p.guard()
        reject(label, "inactive state changed", go)

    # D5-style failures, including faults invisible to a last-token-only check.
    reject("carry", "incoming cursor", lambda: p.step(
        p.ids(p.q["B"]), finished, 116, "bad.carry"))
    changed("key", lambda f: f.cache.layers[3].keys.add_(1))
    changed("value", lambda f: f.cache.layers[3].values.add_(1))
    changed("conv", lambda f: f.cache.layers[0].conv_states[0].add_(1))
    changed("recurrent", lambda f: f.cache.layers[1].recurrent_states[0].add_(1))
    changed("completed_sibling", lambda f: f.cache.layers[2].conv_states[0].zero_(), finished)
    mutate("mask", "mask differs", lambda f: f.mask[:, 0].zero_())
    mutate("pos", "position differs", lambda f: f.position.add_(1))
    mutate("cursor", "cursor oracle", lambda f: setattr(f, "cursor", 115))
    mutate("end_cursor", "cursor oracle", lambda f: setattr(f, "cursor", 122), finished)
    mutate("truncated_key", "KV cursor", lambda f: setattr(
        f.cache.layers[3], "keys", f.cache.layers[3].keys[:, :, :-1]))
    mutate("bad_recurrent_type", "invalid recurrent", lambda f: f.cache.layers[0].recurrent_states.update(
        {0: f.cache.layers[0].recurrent_states[0].bfloat16()}))
    mutate("bad_history_flag", "linear flag", lambda f:
           f.cache.layers[2].has_previous_state.update({0: False}))
    mutate("unknown_slot", "schema", lambda f: setattr(f.cache.layers[2], "extra", 0))
    mutate("nonfinite_value", "nonfinite values", lambda f: f.cache.layers[3].values.fill_(float("nan")))
    mutate("nonfinite_logits", "nonfinite logits", lambda f: f.logits.fill_(float("inf")))

    def pair(effect):
        a, b = copy.deepcopy(root), copy.deepcopy(root)
        effect(a[0], b[0])
        p.guard(a, b)

    def live(a, b):
        b.cache.layers[3].keys = a.cache.layers[3].keys
        b.cache.layers[3].keys.add_(1)

    reject("alias_live", "shared mutable", lambda: pair(live))
    reject("alias_quiet", "storage alias", lambda: pair(
        lambda a, b: setattr(b.cache.layers[3], "values", a.cache.layers[3].values.view_as(
            b.cache.layers[3].values))))
    reject("mask_alias", "storage alias", lambda: pair(lambda a, b: setattr(b, "mask", a.mask.view_as(b.mask))))
    reject("state_map_alias", "shared mutable", lambda: pair(
        lambda a, b: setattr(b.cache.layers[0], "has_previous_state", a.cache.layers[2].has_previous_state)))
    reject("common_cursor", "cursor oracle", lambda: pair(
        lambda a, b: [setattr(f, "cursor", 117) for f in (a, b)]))

    def transient():
        saved = copy.deepcopy(finished)
        with p.holding(saved):
            output = saved[0].logits
            old = output.clone()
            try:
                output.zero_()
                p.guard()  # the explicit observation is before restoration
            finally:
                output.copy_(old)

    reject("transient", "inactive state changed", transient)

    def signed_zero():
        f = copy.deepcopy(root)
        field = f[0].cache.layers[0].recurrent_states[0].view(-1)
        field[0] = 0.
        with p.holding(f):
            field[0] = -0.
            p.guard()

    reject("signed_zero", "inactive state changed", signed_zero)

    def replace_equal():
        f = copy.deepcopy(root)
        with p.holding(f):
            f[0].mask = f[0].mask.clone()
            p.guard()

    reject("replaced_equal_storage", "inactive ownership changed", replace_equal)

    # Off the dense audit schedule: true masked position, post-read V corruption.
    # The returned logits do not retroactively change. State hashes still must.
    ids = p.ids(p.q["T"])
    mask = torch.tensor([[1, 0, 1, 1]], dtype=torch.long)
    pos = torch.arange(4)[None]

    def masked_run():
        return model(input_ids=ids, attention_mask=mask, position_ids=pos,
                     use_cache=True, logits_to_keep=1)

    def masked_value():
        y = masked_run()
        before = sha(y.logits)
        original = state_record(slots(y.cache, p.cfg, 4, p.device))
        y.cache.layers[3].values[:, :, 1].add_(1)
        if sha(y.logits) != before:
            raise AssertionError("post-read mask fixture invalid")
        need(state_record(slots(y.cache, p.cfg, 4, p.device)) == original, "masked value changed")

    reject("masked_v", "masked value changed", masked_value)

    # Two bad fresh calls can agree. A separate expected mask rules out the shared error.
    a, b = masked_run(), masked_run()
    if not (sha(a.logits) == sha(b.logits) and
            state_record(slots(a.cache, p.cfg, 4, p.device)) ==
            state_record(slots(b.cache, p.cfg, 4, p.device))):
        raise AssertionError("common mask did not repeat")

    class CommonMask(Probe):
        def candidate(self, x, cache, start):
            return masked_run(), mask, pos

    reject("common_mask", "mask differs", lambda: CommonMask(
        model, True).step(ids, None, 0, "common.mask"))

    # Same production fault on two nominal fresh calls, bypassed by R's direct path.
    class CommonRead(Probe):
        def candidate(self, x, cache, start):
            bad = x.clone()
            bad[:, -1] += 1
            return super().candidate(bad, cache, start)

    wrong = CommonRead(model, True)
    bad_trace = wrong.trace(ids, None, 1)
    if bad_trace != wrong.trace(ids, None, 1):
        raise AssertionError("common read did not repeat")
    expected = wrong.trace(ids, None, 1, direct=True)
    if expected[0]["logits_sha256"] == bad_trace[0]["logits_sha256"]:
        raise AssertionError("common read lacks sensitivity")
    reject("common_read", "same-partition drift", lambda:
           need(bad_trace == expected, "same-partition drift"))
    # Exercise the production branch comparator itself, not just a synthetic equality.
    wrong.prefix = p.prefix = x
    wrong.prefix_sha = p.prefix_sha = sha(x)
    ref = p.branch(copy.deepcopy(root), "A", direct=True)[0]
    reject("common_read_branch", "same-partition drift", lambda:
           wrong.branch(copy.deepcopy(root), "A", ref))

    bad_iq = iq.clone()
    bad_iq[0, 0] = complex(float("nan"), float("inf"))
    reject("nonfinite_active", "dense finite", lambda:
           audit_page(model, frontend, bad_iq, acquired, fixture=True))
    partial = acquired.clone()
    partial[:, 65] = False
    reject("partial_active", "dense finite", lambda:
           audit_page(model, frontend, iq, partial, fixture=True))
    reject("native_spoof", "geometry mismatch", lambda:
           audit_page(model, frontend, iq, acquired, fixture=False, checkpoint=lambda *_: None))
    reject("duplicate_prefix", "either a bound prefix", lambda: audit_page(
        model, frontend, iq, acquired, fixture=True, prefix=x, prefix_factory=lambda: x))

    class BadBypass:
        calls = 0

        def __call__(self, iq, acquired, *, mode):
            self.calls += 1

    reject("encoder_on_absent", "bypass invoked", lambda: p.bypass(BadBypass()))
    events = []

    def stop(*args):
        events.append(args)
        raise ProbeError("meter interrupted")

    reject("checkpoint_stop", "meter interrupted", lambda:
           trace_text(model, p.q["T"], fixture=True, checkpoint=stop))
    if events != [("control", "text.0", "before")]:
        raise AssertionError("operation proceeded after stop")
    signed = difference(torch.tensor([0., 0.]), torch.tensor([-0., 0.]))
    boundary = difference(torch.tensor([1., .5]), torch.tensor([1., .75]), logits=True)
    if signed["exact"] or not signed["diagnostic_pass"] or boundary["strict_margin"]:
        raise AssertionError("signed zero or strict numerical margin")
    reject("metric_nan", "nonfinite metric", lambda: difference(
        torch.tensor([1.]), torch.tensor([float("nan")])))
    return faults
