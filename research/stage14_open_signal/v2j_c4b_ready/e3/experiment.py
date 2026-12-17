"""One in-process engineering path. No optimizer, fit, remote load or allocation."""
import hashlib
import math
import torch
from e1 import e1_validate
from e2.cache_probe import audit_page, prompts, trace_text
from e2.evidence import clock, digest, sha
from .admission import need
from .frontend import MODES, WIDTH, signal
from .timeline import ordered


def freeze(host, frontend):
    d = next(host.parameters()).device
    w = frontend.W
    need(type(w) is torch.nn.Linear and w.bias is None and w.weight.shape == (WIDTH,17)
         and w.weight.dtype == torch.float32, "W is not bias-free FP32")
    need(not any(m.training for m in frontend.modules()) and
         [k for k,v in frontend.named_parameters() if v.requires_grad] == ["packet.W.weight"]
         and all(v.grad is None for v in frontend.parameters()), "not W-only clean eval")
    base = e1_validate.frozen_fingerprint(host, device=str(d))
    rows = {}
    for k,t in list(frontend.named_parameters(remove_duplicate=False)) + list(
            frontend.named_buffers(remove_duplicate=False)):
        need(t.device == d and k not in rows and (not t.requires_grad or t is w.weight), "frontend drift")
        h = hashlib.sha256()
        for part in t.detach().reshape(-1).split(1 << 20):
            need(part.isfinite().all(), "nonfinite frontend")
            h.update(memoryview(part.contiguous().view(torch.uint8).cpu().numpy()))
        rows[k] = [str(t.dtype), list(t.shape), str(t.device), h.hexdigest()]
    return dict(host_sha256=base, frontend_sha256=digest(rows), W_sha256=sha(w.weight))


@torch.no_grad()
def controls(host, frontend, p, monitor, fixture):
    """Distinct diagnostic twins; no repetition of the main question prefix."""
    d = next(host.parameters()).device
    text = prompts(fixture)["T"]
    rows = {}
    for mode in (*MODES, "full"):
        start = frontend.calls
        paths, packets, inputs = [], [], []
        twins = (0, 2 if mode == "metadata_only" else 1)
        for k in twins:
            name = f"p{p}.{mode}.{k}"
            x, v = signal(p,k,device=d)
            # Distinguish the diagnostic pair from the paired question input.
            # A *common* phase rotation preserves the intended twin relation.
            x = torch.complex(-x.imag, x.real)
            inputs.append(sha(x))
            with monitor.measure(name, "encode_control"):
                z = frontend(x, v, mode=mode)
            if mode in ("power_only","metadata_only"):
                cuts = z.view(p,116,WIDTH)
                n = 64 if mode == "power_only" else 88
                need(cuts[:,:n].contiguous().view(torch.uint8).count_nonzero() == 0 and
                     cuts[:,92:].contiguous().view(torch.uint8).count_nonzero() == 0, "forbidden lane")
            packets.append(sha(z))
            paths.append(trace_text(host, text, z, fixture=fixture, steps=1 if mode=="full" else 2,
                                    checkpoint=monitor.checkpoint, path=name))
            need(inputs[-1] == sha(x) and packets[-1] == sha(z), "control mutation")
        need(inputs[0] != inputs[1], "identical twins")
        calls = frontend.calls - start
        if mode == "full":
            need(calls == 2 and packets[0] != packets[1] and
                 paths[0][0]["cache_sha256"] != paths[1][0]["cache_sha256"], "absent full response")
        else:
            need(calls == 0 and packets[0] == packets[1] and paths[0] == paths[1], "negative control leak")
        rows[mode] = dict(encoder_calls=calls, source_sha256=inputs, packet_sha256=packets,
                          trajectory_sha256=[digest(t) for t in paths],
                          first_cache_sha256=[t[0]["cache_sha256"] for t in paths],
                          first_logits_sha256=[t[0]["logits_sha256"] for t in paths],
                          observed_forwards=sum(map(len,paths)), passed=True)
    need(sum(row["observed_forwards"] for row in rows.values()) == 14, "controls incomplete")
    return rows


def backward(host, frontend, prefix, p, monitor, fixture):
    """One W-only gradient probe on the original graph, not a parameter update."""
    device = prefix.device
    w = frontend.W.weight
    need(prefix.requires_grad and prefix.grad_fn is not None and w.grad is None
         and w.requires_grad and not any(t.requires_grad or t.grad is not None for t in host.parameters()),
         "unfrozen host, dirty W or detached prefix")
    ids = torch.tensor([prompts(fixture)["A"]],device=device,dtype=torch.long)
    length = 116*p + ids.size(1)
    mask = torch.ones((1,length),device=device,dtype=torch.long)
    pos = torch.arange(length,device=device,dtype=torch.long)[None]
    clock(mask,pos,0,length,device)
    try:
        with monitor.measure(f"p{p}.W", "uncached_forward") as forward:
            joined = torch.cat((prefix,host.get_input_embeddings()(ids)),dim=1)
            sig = sha(joined)
            out = host(inputs_embeds=joined, attention_mask=mask, position_ids=pos,
                       use_cache=False, logits_to_keep=1)
            clock(mask,pos,0,length,device)
            need(sig == sha(joined) and out.cache is None and out.logits.shape == (1,1,host.config.text_config.vocab_size)
                 and out.logits.dtype == torch.bfloat16 and out.logits.device == device
                 and out.logits.isfinite().all() and getattr(host.model,"rope_deltas",None) is None
                 and getattr(out,"rope_deltas",None) is None, "W forward")
            loss = out.logits.float().square().mean()
            need(loss.isfinite() and loss.requires_grad, "W loss undefined")
        with monitor.measure(f"p{p}.W", "backward_once") as bwd:
            loss.backward()
        g = w.grad
        need(g is not None and g.shape == (WIDTH,17) and g.dtype == torch.float32
             and g.device == device and g.isfinite().all(), "W missing or invalid")
        norm = float(g.double().norm())
        need(math.isfinite(norm) and norm > 0, "zero W gradient")
        need(all(v.grad is None for v in host.parameters()) and
             all(v.grad is None for v in frontend.parameters() if v is not w), "unauthorized gradient")
        return dict(optimizer_steps=0, cache=False, host_grads=0, non_W_grads=0, W_grad_shape=list(g.shape),
                    loss=float(loss.detach()), grad_l2=norm, grad_nonzero=int(g.count_nonzero()),
                    grad_sha256=sha(g), forward=forward, backward=bwd)
    finally:
        w.grad = None


def page(host, frontend, p, monitor, baseline, fixture):
    j = monitor.journal
    name = "p%02d" % p
    d = next(host.parameters()).device
    with monitor.measure(name, "page") as perf:
        with monitor.measure(name, "freeze_before") as pre_perf:
            start = freeze(host, frontend)
            need(start == baseline, "drift before page")
        x, acquired = signal(p,device=d)
        x_hash, valid_hash = sha(x), sha(acquired)
        initial = frontend.calls
        encoded = []
        def encode():
            need(not encoded, "duplicate signal encode")
            with monitor.measure(name, "encode_signal") as cost:
                z = frontend(x, acquired, mode="full")
            need(z.requires_grad, "gradient route absent")
            encoded.append((z,sha(z),cost))
            return z
        with monitor.measure(name, "paired_including_bypass") as paired_cost:
            audit = audit_page(host, frontend, x, acquired, fixture=fixture, prefix_factory=encode,
                               checkpoint=monitor.checkpoint)
        need(len(encoded) == 1, "missing or duplicate encode")
        prefix, sig, enc_cost = encoded.pop()
        need(audit["schema"] == "emff-e2/v1" and audit["pages"] == p and audit["fixture"] is fixture
             and audit["factory_signal_encodes"] == 1 and audit["local_signal_encodes"] == 0
             and audit["prefix_sha256"] == sig == sha(prefix) and audit["exact_pass"] is True
             and audit["root_prefills"] == 11 and audit["protected_rechecks"] > 0
             and (audit["bypass"] is not None) == (p == 1) and frontend.calls == initial + 1 + int(p==1)
             and sha(x) == x_hash and sha(acquired) == valid_hash, "E2 contract")
        need(all(type(audit[k]) is bool for k in
                 ("free_choice_agreement", "numerical_diagnostic_pass", "cross_partition_exact")),
             "missing cross-partition observation")
        j.save(name+"_paired",audit)
        n_pass = audit["numerical_diagnostic_pass"] and audit["free_choice_agreement"]
        # Fixture observations do not change the independently frozen real screen.
        need(fixture or n_pass, "native cross-partition screen failure")
        with monitor.measure(name, "controls") as ctrl_cost:
            ctrl = controls(host,frontend,p,monitor,fixture)
        with monitor.measure(name, "freeze_before_W"):
            before_w = freeze(host,frontend)
        need(before_w == baseline and sha(prefix) == sig, "drift before W")
        j.save(name+"_before_W", dict(pages=p, freeze=before_w, controls=ctrl, prefix_sha256=sig,
                                      paired_sha256=digest(audit), W_attempted=False))
        gradient = backward(host,frontend,prefix,p,monitor,fixture)
        # Persist the backward observation separately, even if final fingerprint fails.
        j.save(name+"_after_W", dict(pages=p, gradient=gradient, freeze_after="PENDING"))
        with monitor.measure(name, "freeze_after_W") as post_perf:
            stop = freeze(host, frontend)
        need(stop == baseline and sha(prefix) == sig and frontend.calls == initial+3+int(p==1),
             "changed frozen bytes, re-encode or prefix corruption")
    return dict(pages=p, slots=116*p, engineering_pass=True, fixture=fixture,
                prefix_sha256=sig, signal_encodes=1, control_full_encodes=2, valid_zero_encodes=int(p==1),
                bypass_tested_this_page=(p==1), exact_O=True, N_screen=audit["numerical_diagnostic_pass"],
                N_byte_equal=audit["cross_partition_exact"], free_agreement=audit["free_choice_agreement"],
                native_numeric_screen_would_progress=n_pass, stage_C="NOT_EVALUATED",
                root_prefills=audit["root_prefills"], root_logical_cache_bytes=sum(
                    item["logical_bytes"] for item in audit["root"]["slots"].values()),
                first_free_difference={k:r["first_free_difference"] for k,r in audit["numerical"].items()},
                controls=ctrl, gradient=gradient, freeze_before=start, freeze_after=stop,
                measurements=dict(page=perf, encode_signal=enc_cost, paired=paired_cost, controls=ctrl_cost,
                                  freeze_before=pre_perf, freeze_after=post_perf))


def sequence(host, frontend, monitor, *, fixture, expand, before, expected_host_sha):
    d = next(host.parameters()).device
    need((fixture is True and d.type=="cpu" and torch.version.cuda is None) or
         (fixture is False and d == torch.device("cuda:0") and monitor.cuda is not None and monitor.watch),
         "execution context")
    with monitor.measure("series","freeze_initial"):
        baseline = freeze(host,frontend)
    need(baseline["host_sha256"] == expected_host_sha, "E1 handoff mismatch")
    monitor.journal.save("frozen", dict(origin=frontend.packet.origin, **baseline))
    pages, status = ordered(lambda p:page(host,frontend,p,monitor,baseline,fixture),
                            expand=expand, before=before, save=monitor.journal.save)
    # Last complete page already hashed both components; never schedule a new
    # device operation after a budget stop.
    need(not monitor.active, "unfinished meter")
    return dict(pages_observed=pages, outcome=status, optimizer_steps=0, stage_C="NOT_EVALUATED",
                selected_arm=None, phase3a=False, **monitor.totals())
