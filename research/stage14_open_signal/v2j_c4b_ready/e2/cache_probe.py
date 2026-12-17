"""Stage C E2, single bound in-process host. No allocation API or model loading.

Same-partition cache ownership O is mandatory and exact. Whole-vs-split N is
diagnostic only and never repairs O. The caller owns upstream provenance,
synchronized resource limits, control pairs, W and frozen-model signatures.
"""
from contextlib import contextmanager
import copy
import time

import torch
import transformers
from transformers import Qwen3_5ForConditionalGeneration

from .evidence import Frame, abi, clock, difference, digest, need, observe, sha, slots

WIDTH = 2560
PAGES = (1, 4, 8, 16)
_REAL = dict(num_hidden_layers=32, hidden_size=WIDTH, intermediate_size=9216,
             vocab_size=248320, num_attention_heads=16, num_key_value_heads=4, head_dim=256,
             linear_num_key_heads=16, linear_num_value_heads=32, linear_key_head_dim=128,
             linear_value_head_dim=128, linear_conv_kernel_dim=4)
_SMALL = dict(num_hidden_layers=4, hidden_size=WIDTH, intermediate_size=32,
              vocab_size=2048, num_attention_heads=4, num_key_value_heads=2, head_dim=16,
              linear_num_key_heads=2, linear_num_value_heads=4, linear_key_head_dim=8,
              linear_value_head_dim=8, linear_conv_kernel_dim=4)


def prompts(fixture=False):
    need(type(fixture) is bool, "explicit scope")
    if fixture:
        return dict(T=(1, 2, 3, 4), A=tuple(range(5, 10)), B=tuple(range(10, 20)), forced=(799, 1330))
    # .../v2j_c_paired_cpu/tokens.json, pinned in E4/PREFREEZE.md. No special tokens.
    return dict(T=(4274, 279, 8028, 13), A=(22365, 19899, 557, 15766, 30),
                B=(3710, 557, 279, 8410, 9956, 1881, 279, 1330, 63486, 30), forced=(799, 1330))


def _host(model, fixture, checkpoint):
    need(type(fixture) is bool and transformers.__version__ == "5.24.0", "version or scope")
    need(type(model) is Qwen3_5ForConditionalGeneration, "wrong Qwen host class")
    c = model.config.text_config
    d = next(model.parameters()).device
    spec = _SMALL if fixture else _REAL
    need(all(getattr(c, k, None) == v for k, v in spec.items()), "fixture/native geometry mismatch")
    need(c.layer_types == (["linear_attention"]*3 + ["full_attention"])*(c.num_hidden_layers//4)
         and c._attn_implementation == "sdpa", "layer order or SDPA")
    need(checkpoint is None or callable(checkpoint), "invalid checkpoint")
    if fixture:
        need(d.type == "cpu" and torch.__version__ == "2.14.1+cpu" and torch.version.cuda is None,
             "fixture requires pinned CPU backend")
    else:
        # Structural guard only. These checks cannot grant launch or prove source identity.
        need(d.type == "cuda" and torch.__version__ == "2.14.1+cu130"
             and callable(checkpoint), "no bound native environment/meter")
        need(model.get_input_embeddings().weight is model.get_output_embeddings().weight,
             "untied native output")
    need(all(not sub.training for sub in model.modules()) and all(
        not v.requires_grad and v.grad is None and v.dtype == torch.bfloat16 and v.device == d
        for v in model.parameters()), "host is not frozen BF16 eval")
    return c, d


def _independent(model, x, cache, start, retain):
    """Fresh direct host call. Never calls the candidate forward wrapper or clock builder."""
    n = start + x.size(1)
    mask = torch.tensor([[1] * n], dtype=torch.long, device=x.device)
    pos = torch.tensor([list(range(start, n))], dtype=torch.long, device=x.device)
    y = model(input_ids=x if x.dim() == 2 else None, inputs_embeds=x if x.dim() == 3 else None,
              cache=cache, attention_mask=mask, position_ids=pos, logits_to_keep=1, use_cache=retain)
    return y, mask, pos


class Probe:
    def __init__(self, model, fixture, checkpoint=None):
        self.cfg, self.device = _host(model, fixture, checkpoint)
        self.model = model
        self.q = prompts(fixture)
        self.path = "start"
        self.checkpoint = checkpoint
        self.operations = []
        self.held = []
        self.boundaries = self.held_checks = 0
        self.prefix = self.prefix_sha = None

    def ids(self, seq):
        if isinstance(seq, torch.Tensor):
            abi(seq, (1, seq.shape[-1]), torch.long, self.device, "ids")
            x = seq
        else:
            need(seq and all(type(t) is int for t in seq), "noninteger ids")
            x = torch.tensor([list(seq)], dtype=torch.long, device=self.device)
        need(0 <= x.min() and x.max() < self.cfg.vocab_size, "out-of-range ids")
        return x

    def sync(self):
        if self.device.type == "cuda":
            torch.cuda.synchronize(self.device)

    def timed(self, operation, fn, start=0, end=0):
        if self.checkpoint is not None:
            self.checkpoint(self.path, operation, "before")
        self.sync()
        t0 = time.perf_counter_ns()
        v = fn()
        self.sync()
        duration = time.perf_counter_ns() - t0
        need(duration > 0, "nonpositive clock")
        self.operations.append(dict(path=self.path, operation=operation,
                                    seconds=duration/1e9, start=start, end=end))
        if self.checkpoint is not None:
            self.checkpoint(self.path, operation, "after")
        return v

    @staticmethod
    def identity(triple):
        # Ephemeral only: no addresses, process IDs or identity tokens leave this guard.
        f, _, _ = triple
        refs = [f, f.cache, f.cache.layers, *f.cache.layers]
        tensors = [f.mask, f.position, f.logits]
        for layer in f.cache.layers:
            for value in vars(layer).values():
                if isinstance(value, (dict, list)):
                    refs.append(value)
                if isinstance(value, dict):
                    tensors.extend(t for t in value.values() if isinstance(t, torch.Tensor))
                if isinstance(value, torch.Tensor):
                    tensors.append(value)
        return (tuple(map(id, refs)), tuple((id(t), t.untyped_storage().data_ptr(),
                                             t.storage_offset()) for t in tensors))

    def guard(self, *active):
        self.sync()
        if self.prefix is not None:
            need(sha(self.prefix) == self.prefix_sha, "prefix changed")
        rows = observe([item[0] for item in self.held] + list(active), self.cfg, self.device)
        for row, (triple, old, owner) in zip(rows[:len(self.held)], self.held, strict=True):
            need(row == old, "inactive state changed")
            need(self.identity(triple) == owner, "inactive ownership changed")
            self.held_checks += 1
        self.boundaries += 1
        return rows[len(self.held):]

    @contextmanager
    def holding(self, *idle):
        boundary = len(self.held)
        self.held.extend(zip(idle, self.guard(*idle), map(self.identity, idle), strict=True))
        try:
            yield
            self.guard()
        finally:
            del self.held[boundary:]

    def clone(self, triple):
        before, = self.guard(triple)
        f, start, end = triple
        child = (self.timed("clone", lambda: copy.deepcopy(f), end, end), start, end)
        old, new = self.guard(triple, child)
        need(before == old == new, "clone differed")
        return child

    def candidate(self, x, cache, start):
        end = start + x.shape[1]
        mask = torch.ones((1, end), dtype=torch.long, device=self.device)
        pos = torch.arange(start, end, device=self.device)[None]
        clock(mask, pos, start, end, self.device)
        args = {"input_ids" if x.ndim == 2 else "inputs_embeds": x}
        if cache is not None:
            args["cache"] = cache
        out = self.model(**args, attention_mask=mask, position_ids=pos, use_cache=True,
                         logits_to_keep=1)
        return out, mask, pos

    def step(self, x, previous, start, operation, *, direct=False, retain=True):
        need((previous is None) == (start == 0), "wrong initial cursor")
        need(retain or (direct and previous is None), "invalid no-cache path")
        if previous is None:
            self.guard()
            cache = None
        else:
            need(previous[2] == start, "incoming cursor differs from plan")
            self.guard(previous)
            cache = previous[0].cache
        end = start + x.shape[1]
        need(0 <= start < end <= 4096 and x.ndim in (2, 3), "context")
        if x.ndim == 2:
            self.ids(x)
        else:
            abi(x, (1, end-start, WIDTH), torch.bfloat16, self.device, "embeddings")
        signature = sha(x)
        need(getattr(self.model.model, "rope_deltas", None) is None, "stale RoPE")
        fn = (lambda: _independent(self.model, x, cache, start, retain)) if direct else (
            lambda: self.candidate(x, cache, start))
        y, mask, pos = self.timed(operation, fn, start, end)
        need(sha(x) == signature, "input changed")
        clock(mask, pos, start, end, self.device)
        need(getattr(y, "rope_deltas", None) is None
             and getattr(self.model.model, "rope_deltas", None) is None, "RoPE residue")
        need((y.cache is not None) == retain and (cache is None or y.cache is cache),
             "changed cache contract")
        abi(y.logits, (1, 1, self.cfg.vocab_size), torch.bfloat16, self.device, "logits")
        f = (Frame(y.cache, y.logits, mask, pos, end, signature), start, end)
        if not retain:
            self.guard()
            return f, None
        row, = self.guard(f)
        return f, row

    def trace(self, ids, prefix, steps, direct=False):
        need(type(steps) is int and 1 <= steps <= 4, "trace length")
        x = self.ids(ids)
        if prefix is not None:
            need(prefix.shape[1] in (116, 464, 928, 1856), "control page count")
            abi(prefix, (1, prefix.shape[1], WIDTH), torch.bfloat16, self.device, "control prefix")
            x = self.timed("embed.control", lambda: torch.cat(
                (prefix, self.model.get_input_embeddings()(x)), dim=1))
        rows, state, n = [], None, 0
        for i in range(steps):
            state, row = self.step(x, state, n, "text." + str(i), direct=direct)
            rows.append(row)
            n += x.shape[1]
            x = self.ids((row["token"],))
        return rows

    def bypass(self, frontend):
        start = frontend.calls
        self.path = "bypass.text"
        ref = self.trace(self.q["T"], None, 4, direct=True)
        dark = torch.full((1, 8192), complex(float("nan"), float("inf")),
                          dtype=torch.complex64, device=self.device)
        mask = torch.zeros_like(dark, dtype=torch.bool)
        checks = {}
        for key, args in (("no_iq", (None, None)), ("all_dark", (dark, mask))):
            self.path = "bypass." + key
            p = self.timed("frontend", lambda: frontend(*args, mode="full"))
            need(p is None and frontend.calls == start, "bypass invoked encoder or emitted slots")
            compared = self.trace(self.q["T"], p, 4)
            need(compared == ref, "bypass changed host trace")
            checks[key] = dict(slots=0, encoder_calls=0, trace_sha256=digest(compared))
        self.path = "bypass.valid_zero"
        z = self.timed("frontend", lambda: frontend(
            torch.zeros_like(dark), torch.ones_like(mask), mode="full"))
        abi(z, (1, 116, WIDTH), torch.bfloat16, self.device, "visible zero")
        need(frontend.calls == start + 1, "zero incorrectly bypassed")
        return dict(text=ref, text_sha256=digest(ref), visible_zero_slots=116, **checks)

    def numeric(self, split, suffix, label):
        """Independent from-empty whole recompute (with and without a fresh cache)."""
        n = self.prefix.size(1) + len(suffix)
        need(split[2] == n, "numeric context cursor")
        ids = self.ids(suffix)
        with self.holding(split):
            # Keep host API accepting inputs_embeds; no second signal encode.
            def replay(retain):
                joined = self.timed("embed." + label, lambda: torch.cat(
                    [self.prefix, self.model.model.language_model.embed_tokens(ids)], dim=1))
                return self.step(joined, None, 0, ("whole." if retain else "uncached.") + label,
                                 direct=True, retain=retain)[0]
            whole = replay(True)
            with self.holding(whole):
                nc = replay(False)
            f, w, u = split[0], whole[0], nc[0]
            need(w.input_sha256 == u.input_sha256 and torch.equal(f.mask, w.mask)
                 and torch.equal(f.mask, u.mask) and torch.equal(w.position, u.position)
                 and torch.equal(w.position[:, split[1]:], f.position), "numeric context drift")
            ref = slots(w.cache, self.cfg, n, self.device)
            cur = slots(f.cache, self.cfg, n, self.device)
            need(ref.keys() == cur.keys(), "numeric slot mismatch")
            states = {name: difference(ref[name], cur[name]) for name in ref}
            return dict(cursor=n, whole=difference(w.logits, f.logits, logits=True),
                        uncached=difference(u.logits, f.logits, logits=True), states=states)

    def branch(self, root, q, reference=None, *, direct=False, cross=False):
        """Return records, independent N if requested, and both terminal frames."""
        query = self.q[q]
        start = self.prefix.size(1)
        n = start + len(query)
        rows, fixed, free = [], [], []

        def check(row):
            if reference is not None:
                need(reference[len(rows)] == row, "same-partition drift " + self.path)
            rows.append(row)

        def compare_free(row):
            return row["whole"]["same_argmax"] and row["uncached"]["same_argmax"]

        state, first = self.step(self.ids(query), root, start, "question." + q, direct=direct)
        check(first)
        if cross:
            first_n = self.numeric(state, query, "question")
            fixed.append(first_n)
            free.append(first_n)
        greedy = self.clone(state)
        with self.holding(greedy):
            for j, token in enumerate(self.q["forced"]):
                state, row = self.step(self.ids((token,)), state, n+j, "forced." + str(j), direct=direct)
                check(row)
                if cross:
                    fixed.append(self.numeric(state, query + self.q["forced"][:j+1], "fixed." + str(j)))
        with self.holding(state):
            chosen = [first["token"]]
            for j in range(2):
                greedy, row = self.step(self.ids((chosen[-1],)), greedy, n+j,
                                        "free." + str(j), direct=direct)
                check(row)
                if cross and all(compare_free(candidate) for candidate in free):
                    free.append(self.numeric(greedy, query + tuple(chosen), "free." + str(j)))
                chosen.append(row["token"])
        need(len(rows) == 5, "incomplete same-partition trace")
        if not cross:
            return rows, None, (state, greedy)
        first_diff = next((i for i, r in enumerate(free) if not compare_free(r)), None)
        need(len(fixed) == 3 and len(free) == (3 if first_diff is None else first_diff+1),
             "mismatched comparison horizon")
        return rows, dict(fixed=fixed, free=free, split_choices=chosen,
                          first_free_difference=first_diff), (state, greedy)

    def paired(self, prefix):
        self.prefix = prefix
        self.prefix_sha = sha(prefix)
        roots, refs, paths, numeric = [], {}, {}, {}

        def empty(name, direct=False):
            self.path = name
            root, row = self.step(prefix, None, 0, "prefill", direct=direct)
            need(not roots or roots[0] == row, "root drift")
            roots.append(row)
            return root

        def run(name, root, q, *, cross=False):
            self.path = name
            trace, obs, done = self.branch(root, q, refs[q], cross=cross)
            paths[name] = digest(trace)
            if cross:
                numeric[q] = obs
            return done

        for q in "AB":
            refs[q] = self.branch(empty("R." + q, direct=True), q, direct=True)[0]
            run("Rprime." + q, empty("Rprime." + q), q)
        need(refs["A"][0]["logits_sha256"] != refs["B"][0]["logits_sha256"],
             "indistinguishable queries")
        for q in "AB":
            root = empty("S." + q)
            child = self.clone(root)
            with self.holding(root):
                run("S." + q, child, q)
            del child, root
        for order in ("AB", "BA", "ATB"):
            root = empty(order)
            left = self.clone(root)
            with self.holding(left):
                right = self.clone(root)
            with self.holding(root):
                with self.holding(right):
                    done = run(order + "." + order[0], left, order[0])
                with self.holding(*done, right):
                    if order == "ATB":
                        self.path = "ATB.T"
                        paths[self.path] = digest(self.trace(self.q["T"], None, 2))
                with self.holding(*done):
                    run(order + "." + order[-1], right, order[-1])
            del left, right, root, done
        for q in "AB":
            run("N." + q, empty("N." + q), q, cross=True)
        self.guard()
        need(len(roots) == 11 and len(paths) == 13 and not self.held, "incomplete O/N schedule")
        return dict(root=roots[0], root_prefills=len(roots), references=refs,
                    same_partition_sha256=paths, numerical=numeric)


def summarize(data):
    comparisons = []
    for item in data["numerical"].values():
        # The question's terminal read starts both the fixed and free tracks.
        for row in item["fixed"] + item["free"][1:]:
            comparisons += [row["whole"], row["uncached"], *row["states"].values()]
    need(len(comparisons) > 0, "missing N evidence")
    free_ok = all(item["first_free_difference"] is None for item in data["numerical"].values())
    return dict(exact_pass=True, free_choice_agreement=free_ok,
                cross_partition_exact=all(x["exact"] for x in comparisons),
                numerical_diagnostic_pass=all(x["diagnostic_pass"] for x in comparisons))


@torch.no_grad()
def trace_text(model, ids, prefix=None, *, fixture=False, steps=2, checkpoint=None, path="control"):
    p = Probe(model, fixture, checkpoint)
    p.path = path
    return p.trace(ids, None if prefix is None else prefix.detach(), steps)


@torch.no_grad()
def audit_page(model, frontend, iq, acquired, *, fixture=False, prefix=None, prefix_factory=None,
               checkpoint=None):
    """If prefix is already encoded, E3 verifies its single encoding and retains its W graph."""
    p = Probe(model, fixture, checkpoint)
    need(type(getattr(frontend, "calls", None)) is int, "missing encoder counter")
    need(type(iq) is torch.Tensor and iq.dim() == 2 and iq.size(1) % 8192 == 0, "I/Q rank or width")
    pages = iq.size(1) // 8192
    need(pages in PAGES, "page count")
    abi(iq, (1, 8192*pages), torch.complex64, p.device, "active I/Q")
    abi(acquired, (1, 8192*pages), torch.bool, p.device, "acquired")
    need(acquired.all() and iq.isfinite().all(), "active data must be dense finite")
    need(prefix_factory is None or (callable(prefix_factory) and prefix is None),
         "provide either a bound prefix or its factory")
    before = frontend.calls
    bypass = p.bypass(frontend) if pages == 1 else None
    supplied = prefix is not None
    factory = prefix_factory is not None
    if factory:
        # E3 meters this callback and retains the original W graph in the caller.
        with torch.enable_grad():
            prefix = prefix_factory()
    elif not supplied:
        p.path = "signal"
        prefix = p.timed("frontend", lambda: frontend(iq, acquired, mode="full"))
    need(type(prefix) is torch.Tensor, "missing active prefix")
    prefix = prefix.detach()
    abi(prefix, (1, 116*pages, WIDTH), torch.bfloat16, p.device, "active prefix")
    expected = before + int(pages == 1) + int(not supplied)
    need(frontend.calls == expected, "unexpected encoder count")
    data = p.paired(prefix)
    if bypass is not None:
        need(data["same_partition_sha256"]["ATB.T"] == digest(bypass["text"][:2]),
             "interposed text drift")
    need(frontend.calls == expected, "re-encoded frontend")
    need(sum(op["operation"] == "clone" for op in p.operations) == 22, "clone count")
    return dict(schema="emff-e2/v1", fixture=fixture, real_4b_verified=False, stage_C="NOT_EVALUATED",
                pages=pages, prefix_sha256=p.prefix_sha, prefix_from_caller=supplied or factory,
                local_signal_encodes=int(not supplied and not factory),
                factory_signal_encodes=int(factory), bypass=bypass,
                boundaries=p.boundaries, protected_rechecks=p.held_checks,
                operations=p.operations, **summarize(data), **data)
