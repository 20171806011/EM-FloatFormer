#!/usr/bin/env python3
"""Exercise the new recorder only on the pinned CPU mock; no native modes."""
import copy
import hashlib
import json
import os
from pathlib import Path
import sys

os.environ.update(HF_HUB_OFFLINE="1", HF_HUB_DISABLE_TELEMETRY="1",
                  HF_HUB_DISABLE_IMPLICIT_TOKEN="1", CUDA_VISIBLE_DEVICES="",
                  OMP_NUM_THREADS="1", MKL_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1")
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from b import oracle as o


def bind(root):
    pins = dict(o.SOURCES, **{
        "fixture.py":"b956ff5582101f102532640fe26f86b05c17a0102a10819b1cc1aeacc4d28911",
        "__init__.py":"8f264f42388b1c369acb999873d2493f7514dbc124658da5ba232d5e52f13d99"})
    for name,pin in pins.items():
        src = root/"e2"/name
        o.must(src.is_file() and not src.is_symlink() and hashlib.sha256(src.read_bytes()).hexdigest()==pin,
               "wrong CPU fixture or E2 source")
    import torch
    o.must(torch.version.cuda is None and torch.__version__ == "2.14.1+cpu","CPU-only wheel required")
    sys.path.insert(1,str(root))
    from b.capture import audit_page
    from e2.fixture import make_fixture
    return audit_page,make_fixture()


def damage(a):
    bad = []
    def reject(tag,fn):
        m = copy.deepcopy(a)
        fn(m)
        try:
            o._inspect(m,1,tiny=True)
        except (ValueError,KeyError,TypeError,IndexError):
            bad.append(tag)
        else:
            raise AssertionError("accepted "+tag)

    for name,trail,val in (
        ("true_host_claim",["real_4b_verified"],True),
        ("native_spoof",["fixture"],False),
        ("source_drift",["b_trace","sources","cache_probe.py"],"0"*64),
        ("extra_encoder",["factory_signal_encodes"],2),
        ("zero_encoded_twice",["b_trace","visible_zero_encodes"],2),
        ("zero_treated_as_bypass",["b_trace","zero_host",0,"cursor"],0),
        ("masked_zero_extra_slot",["b_trace","masked_zero","slots"],1),
        ("masked_nan_encoder_call",["bypass","all_dark","encoder_calls"],1),
        ("absent_iq_leak",["bypass","no_iq","trace_sha256"],"0"*64),
        ("interposed_text",["b_trace","atb",1,"mask_sha256"],"1"*64),
        ("root_alias",["root_prefills"],10),("recheck_omission",["protected_rechecks"],1),
        ("cursor",["references","A",4,"cursor"],124),
        ("fixed_input",["references","B",1,"input_sha256"],"1"*64),
        ("order_journal",["operations",25,"path"],"BA"),
        ("clock_bool",["operations",1,"start"],False),
        ("nonfinite_time",["operations",0,"seconds"],float("inf")),
        ("swapped_sibling",["same_partition_sha256","BA.A"],a["same_partition_sha256"]["AB.B"]),
        ("uncached_carries_state",["b_trace","numeric","N.A.question","uncached","slots"],{}),
        ("uncached_wrong_join",["b_trace","numeric","N.B.question","uncached","input_sha256"],"1"*64),
        ("whole_wrong_suffix",["b_trace","numeric","N.A.fixed.0","suffix_ids_sha256"],"1"*64),
        ("gather_drift",["b_trace","numeric","N.B.question","independent_embedding_sha256"],"0"*64),
        ("wrong_N_byte",["numerical","A","fixed",1,"states","3.keys","first_byte"],10**10),
        ("censored_first_difference",["numerical","A","first_free_difference"],0),
        ("fake_screen",["numerical_diagnostic_pass"],not a["numerical_diagnostic_pass"]),
        ("fake_byte_match",["cross_partition_exact"],not a["cross_partition_exact"]),
    ):
        def alter(m):
            t = m
            for k in trail[:-1]:
                t = t[k]
            t[trail[-1]] = val
        reject(name,alter)

    def update_whole(m):
        w = m["b_trace"]["numeric"]["N.A.fixed.0"]["whole"]
        split = m["references"]["A"][1]
        role = "1.recurrent"
        old = split["slots"][role]["sha256"]
        # Flip the equal/different relation while repairing the whole-frame hash.
        slot = w["slots"][role]
        slot["sha256"] = old if old != slot["sha256"] else "1"*64
        w["cache_sha256"] = o.digest(w["slots"])
    reject("rehashed_whole_recurrent",update_whole)
    def owner(m):
        return next(c for c in m["b_trace"]["calls"] if
                    m["operations"][c["i"]]["path"]=="AB.B" and
                    m["operations"][c["i"]]["operation"]=="question.B")
    reject("write_into_completed_branch",lambda m:owner(m).update(result_owner=owner(m)["held_owners"][-1]))
    reject("equal_bytes_changed_owner",lambda m:owner(m)["held_owners"].reverse())
    reject("incomplete_guard",lambda m:owner(m)["held"].pop())
    reject("false_direct",lambda m:owner(m).update(direct=True))
    reject("omitted_nested_N",lambda m:m["b_trace"]["numeric"].pop("N.B.free.1"))
    reject("shortened_free",lambda m:m["numerical"]["A"]["free"].pop())
    reject("missing_clone",lambda m:m["b_trace"]["calls"].pop(25))
    o.must(len(bad)==len(set(bad)),"duplicate negative tests")
    try:
        o.paired(a,1)
    except ValueError:
        bad.append("fixture_rejected_by_native_checker")
    else:
        raise AssertionError("tiny accepted as native")
    return bad


def main(root):
    audit,(model,front,x,valid) = bind(root)
    o.must(next(model.parameters()).device.type == "cpu","no accelerator")
    events,targets,fired = [],set(),[]
    def step(*event):
        events.append(event)
    def alter(module,unused,output):
        # In-memory injection on a disposable CPU mock, never a native model.
        # Shift only these two cross-partition choices; leave the O tracks intact.
        path,op,edge = events[-1]
        if edge=="before" and (path,op) in targets:
            y = output.logits[0,0]
            y[(int(y.argmax())+1)%len(y)] = y.max()+4
            fired.append((path,op))
    def call():
        events.clear()
        return audit(model,front,x,valid,fixture=True,prefix_factory=lambda:front(x,valid),checkpoint=step)
    def replay(a):
        r = o._inspect(o.read_json(o.canon(a)),1,tiny=True)
        o.must(events == [(op["path"],op["operation"],edge) for op in a["operations"]
                           for edge in ("before","after")],"checkpoint linkage")
        o.must(r["clones"]==22 and r["missing"]==[] and r["visible_zero_host_record_consistent"]
               and r["exact_O_record_consistent"] and r["whole_state_bindings_checked"],"capture")
        return dict(operations=r["operations"],forwards=r["host_forwards"],clones=r["clones"],
                    boundaries=r["boundaries"],protected_rechecks=r["protected_rechecks"],
                    checkpoints=len(events),first_free=r["N_first_free_difference"])
    clean = call()
    clean_result = replay(clean)
    o.must(clean_result == dict(operations=177,forwards=121,clones=22,boundaries=417,
                                protected_rechecks=642,checkpoints=354,first_free={"A":None,"B":None}),
           "unexpected clean fixture schedule")
    rejections = damage(clean)
    handle = model.register_forward_hook(alter)
    try:
        targets.update({("N.A","uncached.question"),("N.B","whole.free.0")})
        disrupted = call()
        early = replay(disrupted)
        o.must(set(fired)==targets and len(fired)==2 and early["first_free"]=={"A":0,"B":1} and
               not disrupted["numerical_diagnostic_pass"] and not disrupted["free_choice_agreement"]
               and early["operations"]==162 and early["forwards"]==115
               and early["protected_rechecks"]==588 and early["boundaries"]==393,
               "failed first disagreement or failed to shorten N")
        for q,expected in (("A",1),("B",2)):
            o.must(len(disrupted["numerical"][q]["free"])==expected and
                   len(disrupted["numerical"][q]["fixed"])==3 and
                   len(disrupted["references"][q])==5,"wrong comparison horizon")
        false = copy.deepcopy(disrupted)
        false["numerical"]["A"]["free"].append(copy.deepcopy(clean["numerical"]["A"]["free"][1]))
        false["b_trace"]["numeric"]["N.A.free.0"] = clean["b_trace"]["numeric"]["N.A.free.0"]
        try:
            o._inspect(false,1,tiny=True)
        except ValueError as exc:
            o.must("first free disagreement" in str(exc),"unexpected rejection of false continuation")
            rejections.append("past_first_free_disagreement")
        else:
            raise AssertionError("comparison continued after divergence")
        targets.clear()
        targets.add(("bypass.no_iq","text.0"))
        try:
            call()
        except RuntimeError as exc:
            stop = exc.b_partial
            o.must(stop["first_O_difference"]==dict(path="bypass.no_iq",operation="text.0",
                                                    cursor=4,field="logits_sha256")
                   and stop["status"]=="INCOMPLETE_STOP" and len(events)==12,"wrong O failure")
            rejections.append("actual_mock_O_logit_drift")
        else:
            raise AssertionError("missed O disagreement")
    finally:
        handle.remove()
    o.must(all(not t.requires_grad and t.grad is None for t in model.parameters()),"test host gradients")
    print(json.dumps(dict(**o.NO_AUTH,scope="ADAPTER_TEST_CPU_MOCK_ONLY",gpu_used=False,
            optimizer_steps=0,clean=clean_result,deliberate_disagreement=early,
            O_stop=stop,rejections=len(rejections),rejected=rejections),sort_keys=True,indent=2))


if __name__=="__main__":
    if len(sys.argv)!=2 or sys.argv[1].startswith("--"):
        raise SystemExit("test_capture.py PINNED_V2J_C4B_READY_DIRECTORY")
    main(Path(sys.argv[1]).resolve())
