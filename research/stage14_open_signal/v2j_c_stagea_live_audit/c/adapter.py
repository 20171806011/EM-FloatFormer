"""Dormant C lane, *inside* a separately reviewed E4 worker; no loader or launcher.
Use the original E1, E2, E3 at a2b82752 and the separate A binding. No CPU
switch here. The private journal consists of hashes/metrics, never tensors.
"""
from contextlib import contextmanager, ExitStack
from copy import deepcopy

import torch
from torch.optim.optimizer import register_optimizer_step_pre_hook

from e1.e1_runtime import ordinary_forward
from e2.cache_probe import _host, prompts, trace_text
from b.capture import audit_page
from e2.evidence import digest, sha
from e3.experiment import freeze, backward
from e3.frontend import Flat, signal, WIDTH, SAMPLES
from .contract import (G2, MODES, ORIGIN, SCHEMA, need, plan_check, check_twins,
                       check_gradient, check_refs, check_parity)


def _protected(host, front, refs):
    """Verify ownership including the three *original* G2 W that E3 did not register."""
    w = front.W.weight
    need(not torch.is_inference_mode_enabled() and not torch.is_autocast_enabled(w.device.type)
         and w.is_leaf and w.requires_grad and w.grad is None and
         type(front.W) is torch.nn.Linear and front.W.bias is None and
         w.shape == (WIDTH, 17) and w.dtype == torch.float32, "live W")
    need([n for n,t in front.named_parameters(remove_duplicate=False) if t.requires_grad]
         == ["packet.W.weight"], "trainable names")
    ptr = w.untyped_storage().data_ptr()
    seen = set()
    stamp = []
    for m in (host, front, *refs.values()):
        need(not any(s.training for s in m.modules()), "not eval")
        for t in (*m.parameters(), *m.buffers()):
            if id(t) in seen:
                continue
            seen.add(id(t))
            storage = t.untyped_storage().data_ptr()
            need(t.device == w.device and t.grad is None and
                 (t is w or (not t.requires_grad and storage != ptr)), "grad/device/storage ownership")
            # Also catch a value-preserving in-place write on a protected tensor.
            stamp.append((id(t),storage,t._version))
    return stamp


def _identity(bound, front, refs):
    """No changes to caller's source, placement, mode, U, dtype or grad flags."""
    records = {}
    for mode in G2:
        a = refs[mode]
        bound.check(a, mode)
        f = a.frontend
        need(front.packet.origins[mode] is f and a.W.weight is not front.W.weight,
             "different G2 instance")
        need(type(a.W) is torch.nn.Linear and a.W.bias is None and
             a.W.weight.shape == (WIDTH,17) and a.W.weight.dtype == torch.float32 and
             torch.isfinite(a.W.weight).all() and not a.W.weight.requires_grad and
             a.W.weight.grad is None, "unclean original W")
        records[mode] = dict(outer_mode=a.mode, inner_mode=f.mode, variant=f.encoder_variant,
                             U_sha256=sha(f.u), beta=float(f.beta_r), orth=float(a.orth),
                             W_sha256=sha(a.W.weight), device=str(a.W.weight.device),
                             stage14b=a.stage14b_sha256, source=a.source_sha256)
    check_refs(records, sha(front.W.weight))
    return records


@contextmanager
def _no_steps():
    attempts = []
    def reject(*_):
        attempts.append(1)
        raise RuntimeError("optimizer attempt")
    with register_optimizer_step_pre_hook(reject):
        yield
    need(not attempts, "suppressed optimizer attempt")


@contextmanager
def _count(refs, front):
    """Independent encoder observations: no hooks on the host."""
    counts = dict.fromkeys((*G2,"ref_W","live_W"),0)
    def count(name):
        def record(*_):
            counts[name] += 1
        return record
    with ExitStack() as stack:
        for mode, a in refs.items():
            stack.enter_context(a.frontend.encoder.register_forward_hook(count(mode)))
            stack.enter_context(a.W.register_forward_hook(count("ref_W")))
        stack.enter_context(front.W.register_forward_hook(count("live_W")))
        yield counts


@torch.no_grad()
def _parity(front, refs, p, meter):
    """One authorised scale, never E3's up-front all-scales parity sweep."""
    x, v = signal(p,2,device=front.W.weight.device)
    before = (sha(x), sha(v))
    rows = {}
    with _count(refs,front) as counts:
        for mode in G2:
            tag = f"parity.{p}.{mode}"
            with meter.measure(tag,"G2"):
                ref = refs[mode](x.reshape(p,SAMPLES), v.reshape(p,SAMPLES))
                need(ref.shape == (1,116*p,WIDTH) and ref.dtype == torch.bfloat16 and
                     ref.device == x.device and ref.isfinite().all(), "original G2 shape")
                original = sha(ref)
                need((sha(x),sha(v)) == before, "reference input changed")
            with meter.measure(tag,"binding"):
                got = front(x,v,mode=mode)
                need((sha(x),sha(v)) == before and original == sha(got), "G2 parity mismatch")
                rows[mode] = dict(reference_sha256=original, bound_sha256=sha(got))
    obs = dict(pages=p, source_sha256=before[0], mask_sha256=before[1], rows=rows, counts=counts)
    check_parity(obs,p)
    return obs


@torch.no_grad()
def _twins(host, front, p, meter):
    """Same frozen stimuli as E3; retain mask, power, forbidden-byte & full trace witnesses."""
    records = {}
    for mode in MODES:
        first = front.calls
        rows = []
        for k in (0,2 if mode == "metadata_only" else 1):
            name = f"p{p}.{mode}.{k}"
            with meter.measure(name, "encode_control"):
                x, v = signal(p,k,device=front.W.weight.device)
                x = torch.complex(-x.imag, x.real)
                before = (sha(x),sha(v))
                pw = sha(x.real.square()+x.imag.square())
                z = front(x,v,mode=mode)
                zhash = sha(z)
                cuts = z.reshape(p,116,WIDTH)
                forbidden = []
                if mode in ("power_only", "metadata_only"):
                    stop = 64 if mode == "power_only" else 88
                    for part in (cuts[:,:stop],cuts[:,92:]):
                        raw = part.contiguous().view(torch.uint8)
                        need(not raw.count_nonzero(), "forbidden bytes including signed zero")
                        forbidden.append(sha(raw))
            trace = trace_text(host, prompts(False)["T"], z, fixture=False,
                               steps=1 if mode=="full" else 2, checkpoint=meter.checkpoint, path=name)
            need((sha(x),sha(v)) == before and sha(z) == zhash, "control changed")
            rows.append(dict(source_sha256=before[0], mask_sha256=before[1], power_sha256=pw,
                             forbidden_sha256=forbidden, packet_sha256=zhash, trace=trace))
        records[mode] = dict(twins=rows, encoder_calls=front.calls-first,
                             observed_forwards=sum(len(r["trace"]) for r in rows))
    check_twins(records,p)
    return records


def _gradient(host, front, z, p, meter):
    """Unmodified E3 no-cache question A, FP32 mean-square final logits, one backward."""
    seen = []
    def witness(g):
        need(g.isfinite().all() and g.dtype == torch.float32 and g.shape == (WIDTH,17)
             and g.device == z.device, "bad W gradient hook")
        seen.append(sha(g))
    need(not front.W.weight._backward_hooks and not front.W.weight._post_accumulate_grad_hooks,
         "W already instrumented")
    with front.W.weight.register_hook(witness):
        g = backward(host, front, z, p, meter, False)
    need(front.W.weight.grad is None and seen == [g["grad_sha256"]], "W capture mismatch")
    g.update(grad_events=seen, W_grad_dtype="torch.float32", loss_kind="A.final_logits.fp32.square.mean")
    check_gradient(g,p)
    return g


def _main(host, front, p, meter):
    x,v = signal(p,device=front.W.weight.device)
    before = (sha(x),sha(v))
    outputs = []
    def encode():
        need(not outputs, "duplicate main encode")
        with meter.measure(f"p{p:02}", "encode_signal") as cost:
            z = front(x,v,mode="full")
            need(z.requires_grad and z.grad_fn is not None, "detached prefix")
            outputs.append((z,sha(z),cost))
        return z
    audit = audit_page(host,front,x,v,fixture=False,prefix_factory=encode,checkpoint=meter.checkpoint)
    need(len(outputs)==1 and (sha(x),sha(v)) == before, "input or encoder count")
    z,sig,cost = outputs.pop()
    need(audit["fixture"] is False and audit["pages"] == p and audit["exact_pass"] is True and
         audit["root_prefills"] == 11 and audit["protected_rechecks"]>0 and
         audit["factory_signal_encodes"]==1 and audit["local_signal_encodes"]==0 and
         audit["prefix_sha256"] == sig == sha(z) and (audit["bypass"] is not None)==(p==1),
         "unbound paired observation")
    meter.journal.save(f"p{p:02}_paired",audit)
    need(audit["numerical_diagnostic_pass"] is True and audit["free_choice_agreement"] is True,
         "native N screen/free failure")
    return audit,z,sig,cost


def _page(host, front, bound, refs, p, meter, frozen, identities, stamp):
    name = f"p{p:02}"
    j = meter.journal
    start = front.calls
    with meter.measure(name,"page") as page:
        with meter.measure(name,"freeze_before") as prior:
            need(_protected(host,front,refs)==stamp and freeze(host,front)==frozen and
                 _identity(bound,front,refs)==identities, "drift before page")
        with meter.measure(name,"parity"):
            parity = _parity(front,refs,p,meter)
        j.save(name+"_parity",parity)
        with _count(refs,front) as counts:
            with meter.measure(name,"paired_including_bypass") as pair:
                audit,z,sig,encode = _main(host,front,p,meter)
            paired_counts = counts.copy()
            expected = 1+int(p==1)
            need(counts == dict(full=expected, power_only=0,metadata_only=0,ref_W=0,live_W=expected)
                 and front.calls==start+1+expected, "main/bypass encoder count")
            with meter.measure(name,"controls") as ctrl:
                twins = _twins(host,front,p,meter)
        expected += 2
        need(counts == dict(full=expected, power_only=0,metadata_only=0,ref_W=0,live_W=expected)
             and front.calls==start+1+expected, "control encoder count")
        with meter.measure(name,"freeze_before_W"):
            before = freeze(host,front)
            need(before == frozen and _protected(host,front,refs)==stamp and
                 _identity(bound,front,refs)==identities and sha(z)==sig, "drift before W")
        j.save(name+"_before_W",dict(pages=p, freeze=before, references=identities, controls=twins,
                                     prefix_sha256=sig, parity_sha256=digest(parity),
                                     paired_sha256=digest(audit),W_attempted=False,
                                     counts_after_paired=paired_counts, counts_after_controls=counts))
        g = _gradient(host,front,z,p,meter)
        j.save(name+"_after_W",dict(pages=p, gradient=g, freeze_after="PENDING"))
        with meter.measure(name,"freeze_after_W") as post:
            stop = freeze(host,front)
            need(stop==frozen and _protected(host,front,refs)==stamp and sha(z)==sig and
                 front.calls==start+1+expected and _identity(bound,front,refs)==identities and
                 ordinary_forward(host)=="direct_forward_only", "changed after W")
    return dict(pages=p, slots=116*p, engineering_pass=True, fixture=False,
                prefix_sha256=sig, signal_encodes=1, control_full_encodes=2, valid_zero_encodes=int(p==1),
                bypass_tested_this_page=(p==1), exact_O=True, N_screen=True,
                N_byte_equal=audit["cross_partition_exact"], free_agreement=True,
                native_numeric_screen_would_progress=True, stage_C="NOT_EVALUATED",
                root_prefills=audit["root_prefills"], root_logical_cache_bytes=sum(
                    s["logical_bytes"] for s in audit["root"]["slots"].values()),
                first_free_difference={k:r["first_free_difference"] for k,r in audit["numerical"].items()},
                controls=twins,gradient=g,freeze_before=before,freeze_after=stop,references_after=identities,
                calls_before=start,calls_after=front.calls,optimizer_attempts=0,
                measurements=dict(page=page,encode_signal=encode,paired=pair,controls=ctrl,
                                  freeze_before=prior,freeze_after=post))


def run_native_bound(host, bound, adapters, monitor, *, before, plan, expected_host_sha,
                     page_committed=None):
    """Only an internal step of E4. No CLI, loader, device transfer of caller data or admission.

    `bound` is A's reviewed versioned binding; E4 owns the provider, reservation,
    verified module manifest, E1 artifact load and final authenticated ledger.
    """
    plan_check(plan)
    need(monitor.cuda is torch.cuda and callable(monitor.watch) and callable(before) and
         torch.version.cuda=="13.0" and set(adapters)==set(G2) and not monitor.active and
         (page_committed is None or callable(page_committed)), "no bound worker")
    done = []
    j = monitor.journal
    with _no_steps():
        for p in plan:
            ok = before(p)
            if ok is False and done:
                j.save("optional_omitted",dict(next_page=p,reason="RESERVATION_INSUFFICIENT"))
                break
            need(ok is True, "reservation missing")
            j.save(f"begin_{p:02}",dict(pages=p,prior=done.copy()))
            if p==1:
                with monitor.measure("series","bind_and_freeze"):
                    _,d = _host(host,False,monitor.checkpoint)
                    need(d==torch.device("cuda:0") and ordinary_forward(host)=="direct_forward_only",
                         "native host required")
                    for mode in G2:
                        bound.check(adapters[mode],mode)
                    packet = bound.InProcessC25(**adapters)
                    need(packet.origin == ORIGIN and all(t.device==d for a in (*adapters.values(),packet)
                         for t in (*a.parameters(),*a.buffers())), "wrong binding or device")
                    front = Flat(packet)
                    need(front.calls==0,"stale frontend")
                    stamp = _protected(host,front,adapters)
                    identities = _identity(bound,front,adapters)
                    baseline = freeze(host,front)
                    need(baseline["host_sha256"]==expected_host_sha,"E1 SHA disagreement")
                j.save("frozen",dict(origin=packet.origin,**baseline))
                j.save("c_binding",dict(schema=SCHEMA,references=identities,pages_requested=list(plan)))
            try:
                receipt = _page(host,front,bound,adapters,p,monitor,baseline,identities,stamp)
            except BaseException as exc:
                # No post-stop device query, retry or recovery of partial evidence as a pass.
                j.save(f"p{p:02}_partial",dict(status="INCOMPLETE_STOP",pages=p,
                       error_type=type(exc).__name__,b_partial=getattr(exc,"b_partial",None),
                       open_boundaries=monitor.totals()["open_boundaries"]))
                raise
            need(not monitor.active and receipt["engineering_pass"] is True, "unfinished page")
            j.save(f"page_{p:02}",receipt)
            if page_committed is not None:
                need(page_committed(p,deepcopy(receipt)) is True, "coordinator did not commit page")
            done.append(p)
    return dict(pages_observed=done, pages_requested=list(plan),pages_omitted=list(plan[len(done):]),
                outcome="REQUESTED_SEQUENCE_OBSERVED" if len(done)==len(plan) else "BUDGET_STOP",
                optimizer_steps=0,stage_C="NOT_EVALUATED",selected_arm=None,phase3a=False,**monitor.totals())

