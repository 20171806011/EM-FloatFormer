"""Run a full authentic-G2 + diagnostic binder CPU audit. Outputs summaries only."""
import argparse
from contextlib import contextmanager
from hashlib import sha256
import importlib.metadata as md
from pathlib import Path
import json
import os
import resource
import sys
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from linux_binding import ASSET_PAIR, BETA, C25, FRONT_REF, HIST_U, LABEL, LINUX_U, MODES, ORIGIN, W_SHA
from linux_binding import Reject, device_policy, make_bound, need, u_gate
CAP = 2_999_984_128
FREEZE_SHA = "d718f8662f0a4c47e804cbc041330d6c37e0055b7bc6dffce01ebd6a2915b4d7"
A_SHA = "a52d56d84fe39c784b29d989c79ba761bd5ab98c063e055568bc9ad75c2f9517"
RUNTIME_PINS = {
    "python_executable":"23bc148d2b48964b621c5561ff2b81c1d9c7b717967a7491efbf12f4304882b5",
    "torch_cpu_library":"5acf62dcd9d367db4788122f8fefd506027ed5a7aec70467a7fffd08a97ad64c",
    "torch_C_extension":"b09d26e7781dffdf26001f7f89d85fc1e7866c9d241cde7ecc5277e11950d6e0",
}
PAGES = (1,4,8,16)
EXPECTED_GEN = {"q_perp":"8eb9eebbc752b7801e72e7abbd01de1b8e3688a4e3425cc1c4afbd1c2b4a4651",
                "raw_u_weight":"9c81950f13fca9d543a864bd4e8509011a49d330a3941fc396202a10a9af1f67"}


def file_hash(path):
    from hashlib import file_digest
    with path.open("rb") as f:
        return file_digest(f,"sha256").hexdigest()


def raw_sha(t):
    import torch
    h=sha256()
    y=t.detach().reshape(-1)
    for chunk in y.split(2**20):
        h.update(memoryview(chunk.contiguous().view(torch.uint8).cpu().numpy()))
    return h.hexdigest()


def descriptor(t):
    return dict(sha256=raw_sha(t), dtype=str(t.dtype), shape=list(t.shape),
                stride=list(t.stride()), storage_offset=t.storage_offset())


def capture_generation(G2, projector, build_frontend):
    """Observe exactly the uninstrumented orthogonal_u calls that become f.u."""
    import torch
    need(sys.gettrace() is None and sys.getprofile() is None, "NO_INDEPENDENT_TRACER")
    target, caller = projector.orthogonal_u.__code__, build_frontend.__init__.__code__
    traces = {}
    objs = {}
    for mode in MODES:
        data = {}
        def trace(frame,event,arg):
            if event == "call" and frame.f_code is target and frame.f_back.f_code is caller:
                need(not data,"ONE_GENERATION_PER_ADAPTER")
                obj = frame.f_locals["self"]
                data["q_perp"] = descriptor(obj.q_perp)
                data["raw_u_weight"] = descriptor(obj.raw_u_weight)
                def body(frame,event,arg):
                    f=frame.f_locals
                    if event == "line":
                        if "u_loc" in f and "qr_Q" not in data:
                            data["qr_Q"],data["qr_R"] = descriptor(f["u_loc"]),descriptor(f["r_u"])
                        if "diag_sign" in f and "diag_sign" not in data:
                            data["diag_R"] = descriptor(torch.diagonal(f["r_u"]))
                            data["diag_sign"] = descriptor(f["diag_sign"])
                    elif event == "return" and arg is not None:
                        data["Q_after_sign"] = descriptor(f["u_loc"])
                        data["u_from_original_function"] = descriptor(arg)
                    return body
                return body
            return None
        with torch.random.fork_rng(devices=[]):
            torch.manual_seed(613)
            sys.settrace(trace)
            try:
                obj = G2(mode=mode,encoder_variant=C25).eval().requires_grad_(False)
            finally:
                sys.settrace(None)
        names={"q_perp","raw_u_weight","qr_Q","qr_R","diag_R","diag_sign","Q_after_sign",
               "u_from_original_function"}
        need(set(data)==names, "COMPLETE_GENERATION_TRACE")
        data["u_used_by_g2"] = descriptor(obj.frontend.u)
        need(all(data[k]["sha256"] == v for k,v in EXPECTED_GEN.items()) and
             data["u_from_original_function"]["sha256"] == LINUX_U == data["u_used_by_g2"]["sha256"],
             "EFFECTIVE_U_OR_INPUT")
        traces[mode],objs[mode] = data,obj
    need(len({json.dumps(r,sort_keys=True) for r in traces.values()}) == 1,
         "MODE_DEPENDENT_GENERATION")
    return objs,traces


def observe_snapshot(adapters, wrapper=None):
    """Private cross-boundary freeze evidence; no raw state or digests returned."""
    import torch
    refs = dict(adapters)
    if wrapper is not None:
        refs["bound"] = wrapper
    values = {}
    for label,obj in refs.items():
        vals = []
        for name,t in list(obj.named_parameters()) + list(obj.named_buffers()):
            need(t.device.type == "cpu" and torch.isfinite(t).all() and
                 (not t.requires_grad or (label=="bound" and name=="packet.W.weight")),
                 "FROZEN_INVENTORY")
            vals.append((name,str(t.dtype),tuple(t.shape),str(t.device),t.requires_grad,raw_sha(t)))
        values[label]=vals
    return values


def bytes_equal(x,y):
    import torch
    return (type(x) is torch.Tensor and type(y) is torch.Tensor and x.shape==y.shape
            and x.dtype==y.dtype and x.device==y.device
            and torch.equal(x.contiguous().view(torch.uint8), y.contiguous().view(torch.uint8)))


def expect_reject(name, func, reason):
    try:
        func()
    except (ValueError,RuntimeError) as ex:
        need(str(ex)==reason, "UNEXPECTED_NEGATIVE_REASON")
        return name
    raise Reject("NEGATIVE_ACCEPTED_"+name)


class Monitor:
    def __init__(self):
        self.records = []

    @contextmanager
    def measure(self,name,op):
        self.records.append((name,op))
        yield {}


def hook_encoder(adapters, counts):
    def mark(m):
        def h(*_):
            counts[m] += 1
        return h
    return [obj.frontend.encoder.register_forward_hook(mark(k)) for k,obj in adapters.items()]


def objects_audit(adapters, bound, original, packet, G2, signal, bind_original, *, thin=False):
    import copy
    import torch
    counts = {m:0 for m in MODES}
    unsub=hook_encoder(adapters,counts)
    try:
        return _objects_audit(adapters,bound,original,packet,G2,signal,bind_original,counts,copy,torch,thin)
    finally:
        for h in unsub:
            h.remove()


def _objects_audit(adapters,bound,original,packet,G2,signal,bind_original,counts,copy,torch,thin):
    need(type(bound.label) is str and bound.label==LABEL,"DIAGNOSTIC_BOUNDER")
    def old_stops(when):
        return [expect_reject("old_Windows_U_"+when+"_"+m,lambda:original.check(adapters[m],m),
                              "projection identity") for m in MODES]
    reject = old_stops("before")
    reject += [
        expect_reject("Linux_rejects_historical_digest",lambda:u_gate(HIST_U),"LINUX_DIAGNOSTIC_U_MISMATCH"),
        expect_reject("non_CPU_target",lambda:device_policy("cuda:0"),"LINUX_DIAGNOSTIC_CPU_ONLY"),
        expect_reject("outer_alias_wrong",lambda:bound.check(adapters["full"],"metadata_only"),"MODE_ALIAS"),
        expect_reject("inner_alias_exposed",lambda:bound.check(adapters["metadata_only"],"meta_only"),"UNKNOWN_MODE"),
        expect_reject("aliased_original_objects",lambda:bound.InProcessC25(
            adapters["full"],adapters["full"],adapters["metadata_only"]),"ALIASED_ORIGINAL")]
    for m in MODES:
        need(bound.check(adapters[m],m) is adapters[m].frontend,"BOUND_SOURCE_ID")
    for desc,mode,reason in [("bad_u","full","LINUX_DIAGNOSTIC_U_MISMATCH"),
                           ("bad_inner_mode","metadata_only","MODE_ALIAS"),
                           ("bad_source_frozen_bit","power_only","SOURCE_FREEZE"),
                           ("bad_w_bytes","full","ORIGINAL_W")]:
        clone=copy.deepcopy(adapters[mode])
        with torch.no_grad():
            if desc=="bad_u":
                clone.frontend.u[0,0] += 0.125
            elif desc=="bad_inner_mode":
                clone.frontend.legacy.ablation_mode="metadata_only"
            elif desc=="bad_source_frozen_bit":
                clone.W.weight.requires_grad_(True)
            else:
                clone.W.weight[0,0] += 0.125
        reject.append(expect_reject(desc,lambda:bound.check(clone,mode),reason))
        del clone
    before_sources = observe_snapshot(adapters)
    meter = Monitor()
    # Run the actual E3 reusable helper. A scoped global observer counts W by
    # module identity; no method is intercepted or replaced.
    touched_W = {}
    def watch_W(module, _inp, _out):
        if type(module) is torch.nn.Linear and module.weight.shape==(2560,17):
            marker=id(module)
            touched_W[marker]=touched_W.get(marker,0)+1
    h=torch.nn.modules.module.register_module_forward_hook(watch_W)
    try:
        front = bind_original(bound,adapters,torch.device("cpu"),meter)
    finally:
        h.remove()
    need(touched_W=={id(adapters["full"].W):4,id(front.W):4},"G2_PARITY_W_CALLS")
    expect_measures=[(f"parity.{p}.{m}",k) for p in PAGES for m in MODES for k in ("G2","binding")]
    need(meter.records==expect_measures and front.calls==4 and counts=={"full":8,"power_only":0,"metadata_only":0}
         and front.packet.origin==ORIGIN and all(front.packet.origins[m] is adapters[m].frontend for m in MODES),
         "E3_ACTUAL_PARITY_TRACE")
    need(before_sources == observe_snapshot(adapters),"PARITY_CHANGED_SOURCE")
    w = front.W.weight
    need(w.requires_grad and w.grad is None and list(w.shape)==[2560,17] and w.dtype==torch.float32
         and all(w.data_ptr()!=a.W.weight.data_ptr() for a in adapters.values())
         and all(raw_sha(a.W.weight)==W_SHA for a in adapters.values())
         and raw_sha(w)==W_SHA,"RUNTIME_W_ORIGINAL")
    before=observe_snapshot(adapters,front)
    # Test detection using an independent cloned wrapper, never alter main objects.
    drift=copy.deepcopy(front)
    with torch.no_grad():
        drift.packet.W.weight[0,0] += 0.125
    need(observe_snapshot(adapters,drift)!=before,"BOUND_W_DRIFT_NOT_SEEN")
    del drift
    reject.append("bound_W_drift")
    bypass={}
    f0,c0=front.calls,counts["full"]
    nan, vv = signal(1,0)
    nan=torch.full_like(nan,complex(float("nan"),float("inf")))
    dark=torch.zeros_like(vv)
    zeros=torch.zeros_like(nan)
    need(front(None,None) is None and front(nan,dark) is None and front.calls==f0 and counts["full"]==c0,
         "BYPASS_NONENCODE")
    bypass["absent_and_dark_no_encoder"]=True
    zz=front(zeros,vv)
    need(zz is not None and list(zz.shape)==[1,116,2560] and front.calls==f0+1 and counts["full"]==c0+1,
         "VALID_ZERO_PRESERVED")
    del zz
    bypass["valid_zeros_are_not_bypassed"]=True
    reject.append(expect_reject("nonfinite_acquired",lambda:front(nan,vv),"visible finite dense only"))
    rows=[]
    for p in PAGES:
        bypass_before=observe_snapshot(adapters,front)
        need(before==bypass_before,"BOUND_STATE_DRIFT_BEFORE_PAGE")
        x,v=signal(p,0)
        a,b=front.calls,counts["full"]
        prefix=front(x,v)
        need(prefix.requires_grad and front.calls==a+1 and counts["full"]==b+1,"SINGLE_MAIN_ENCODE")
        shaped=prefix.view(p,116,2560)
        # Sum all relational outputs once. Each source-projection column gets
        # one FP32 multiply-add per slot. The independent closed form is exact
        # in float32 (all addends are small binary rationals).
        y=shaped[:,92:116,:].float().sum()
        need(torch.isfinite(y) and w.grad is None,"BAD_W_LOSS")
        y.backward()
        plain=torch.zeros(17,dtype=torch.float32)
        plain[[3,4,5,6,7,14,16]]=torch.tensor([12,8,8,8,24,24,24],dtype=torch.float32)*p
        expected=plain.expand(2560,17)
        need(w.grad is not None and bytes_equal(w.grad,expected) and w.grad.isfinite().all(),
             "W_CLOSED_FORM_GRADIENT")
        need(all(d.grad is None for label,obj in (adapters | {"bound":front}).items()
                 for _,d in obj.named_parameters() if d is not w),"ONLY_W_GRAD")
        grad=dict(exact_closed_form_bytes=True,nonzero_elements=int(w.grad.count_nonzero()),
                  l2=float(w.grad.double().norm()),sum=float(w.grad.sum()))
        w.grad=None
        need(front.calls==a+1 and counts["full"]==b+1,"W_REENCODE")
        ctrl={}
        for m in MODES:
            start,current=front.calls,counts[m]
            cases=(0,2 if m=="metadata_only" else 1)
            twin_inputs=[signal(p,k) for k in cases]
            need(not bytes_equal(twin_inputs[0][0],twin_inputs[1][0]),"CONTROL_IDENTICAL_INPUT")
            with torch.no_grad():
                values=[front(i,q,mode=m) for i,q in twin_inputs]
            need(bytes_equal(*values)==(m!="full")
                 and front.calls-start==2*int(m=="full") and counts[m]-current==2*int(m=="full"),
                 "CONTROL_MODE_"+m)
            if m!="full":
                for tensor in values:
                    z=tensor.view(p,116,2560)
                    need(z[:,:64 if m=="power_only" else 88].contiguous().view(torch.uint8).count_nonzero()==0
                         and z[:,92:].contiguous().view(torch.uint8).count_nonzero()==0,"FORBIDDEN_CONTROL_SLOTS")
            ctrl[m] = "different" if m=="full" else "same"
        need(observe_snapshot(adapters,front)==before and not any(t.grad is not None for t in front.parameters()),
             "BOUND_STATE_DRIFT_AFTER_PAGE")
        rows.append(dict(pages=p,slots=116*p,main_encoder_calls=1,controls=ctrl,
                         exact_original_parity_modes=list(MODES),W=grad,full_state_frozen=True))
    need(front.calls==17 and counts=={"full":21,"power_only":0,"metadata_only":0},"AUDIT_CALL_COUNT")
    reject += old_stops("after")
    extra=None
    if thin:
        # This explicit supplemental path is NOT 4B; no fallback to it.
        from e1 import e1_validate
        from e3.experiment import backward
        host,host_receipt=e1_validate.tiny_host(profile="e2")
        before_host=e1_validate.frozen_fingerprint(host)
        x,v=signal(1)
        old=front.calls
        z=front(x,v)
        cost=backward(host,front,z,1,Monitor(),True)
        need(front.calls==old+1 and e1_validate.frozen_fingerprint(host)==before_host == host_receipt["after_sha256"]
             and observe_snapshot(adapters,front)==before,"THIN_W_FREEZE")
        extra=dict(kind="RANDOM_TINY_QWEN_CPU_ONLY",e1_fixture_profile=host_receipt["fixture_profile"],
                   grad_nonzero=cost["grad_nonzero"],grad_l2=cost["grad_l2"],
                   host_frozen=True,only_W_has_gradient=True,no_update=True)
    return dict(pages=rows,claimed_historical_equivalence=False,source_frozen_for_main=True,
                exact_original_binding_helper="e3.frontend.bind_original",
                parity_measurements=len(meter.records),paired_mode_slots=12,negative_cases=reject,
                parity_W_calls={"original_full":4,"bound_full":4,"cuts":0},
                original_windows_guard_rejections_before=3,original_windows_guard_rejections_after=3,
                bypass=bypass,bound_signal_calls=17,observed_encoder_calls=dict(full=21,power_only=0,metadata_only=0),
                supplementary_thin_host=extra)


def go(args):
    need(file_hash(HERE/"PREFREEZE.md")==FREEZE_SHA,"PREFREEZE_SHA")
    need(sys.platform=="linux" and sys.version_info[:3]==(3,12,16),"CPU_PYTHON")
    resource.setrlimit(resource.RLIMIT_AS,(CAP,CAP))
    os.environ.update(CUDA_VISIBLE_DEVICES="",HF_HUB_OFFLINE="1",HF_HUB_DISABLE_IMPLICIT_TOKEN="1",
                      HF_HUB_DISABLE_TELEMETRY="1",OMP_NUM_THREADS="4",MKL_NUM_THREADS="4",
                      OPENBLAS_NUM_THREADS="1",TOKENIZERS_PARALLELISM="false",TORCH_FORCE_WEIGHTS_ONLY_LOAD="1")
    for t in ("a_package","project_src","prior","cache","parent_host","scipy_wheel"):
        need(getattr(args,t).is_absolute(),"APPROVED_ABSOLUTE_SOURCE_REQUIRED")
    pkg=args.a_package
    manifests = pkg/"SHA256SUMS"
    need(file_hash(manifests)==A_SHA,"A_PACKAGE_LOCK")
    for line in manifests.read_text().splitlines():
        k,n=line.split("  ",1)
        need(not (pkg/n).is_symlink() and file_hash(pkg/n)==k,"A_PACKAGE_FILE")
    sys.path.insert(0,str(pkg))
    import g2_preflight as old
    source,n,s=old.verify_source(args.project_src,args.prior)
    old.verify_checkpoints(args.cache)
    sys.path[:0]=[str(source),str(args.prior)]
    os.environ["STAGE14_PUBLIC_CACHE_DIR"]=str(args.cache)
    with old.exact_wheel(args.scipy_wheel):
        versions={k:md.version(k) for k in ("torch","transformers","numpy","scipy","safetensors")}
        need(versions==dict(torch="2.14.1+cpu",transformers="5.24.0",numpy="2.3.5",
                            scipy="1.17.0",safetensors="0.8.0"),"PYTHON_DEPENDENCIES")
        import torch
        need(str(torch.__version__) == versions["torch"] and torch.version.cuda is None,"CPU_TORCH")
        measured_runtime={
            "python_executable":file_hash(Path(sys.executable).resolve()),
            "torch_cpu_library":file_hash(Path(torch.__file__).parent/"lib"/"libtorch_cpu.so"),
            "torch_C_extension":file_hash(Path(torch._C.__file__)),
        }
        need(measured_runtime==RUNTIME_PINS,"CPU_RUNTIME_PAYLOAD_PINS")
        torch.set_num_threads(4)
        torch.set_num_interop_threads(1)
        from e3.frontend import bind_original,signal,verified_parent
        from research.stage14_open_signal.phase2_v2g_host_amp32 import Qwen35HostPrefixAdapter as G2
        from research.stage14_open_signal.phase2_relational_encoder import OrthogonalSubspaceProjector
        from research.stage14_open_signal.phase2_v2_116tok import DedicatedRelationalFrontend
        adapters,trace=capture_generation(G2,OrthogonalSubspaceProjector,DedicatedRelationalFrontend)
        with verified_parent(args.parent_host) as (packet,parent):
            bound=make_bound(parent,packet,G2)
            replay=objects_audit(adapters,bound,parent,packet,G2,signal,bind_original,thin=args.thin)
    old.verify_checkpoints(args.cache)
    return dict(status="LINUX_CPU_DIAGNOSTIC_OBSERVED",reference=LABEL,model4b_loaded=False,stage_C="NOT_EVALUATED",
                native_run=False,gpu=False,optimizer_steps=0,cu=0,passed_production_binding=False,
                parent_ref=old.PARENT_REF,prefreeze_sha256=FREEZE_SHA,pinned_stagea_files=n,
                pinned_source_files=40,pinned_stage14_files=s,asset_count=2,versions=versions,RLimit_AS=CAP,
                runtime_payload_sha256=measured_runtime,
                generation=trace,historical_U_sha256=HIST_U,diagnostic_U_sha256=LINUX_U,
                frozen_frontend_parameter_sha256=FRONT_REF,beta_r=BETA,
                orthogonality_max=max(float(a.orth) for a in adapters.values()),W_seed=613,W_sha256=W_SHA,
                integration=replay)


if __name__ == "__main__":
    p=argparse.ArgumentParser(allow_abbrev=False)
    for name in ("a-package","project-src","prior","cache","parent-host","scipy-wheel"):
        p.add_argument("--"+name,required=True,type=Path)
    p.add_argument("--thin",action="store_true")
    try:
        report=go(p.parse_args())
        print(json.dumps(report,indent=2,sort_keys=True,allow_nan=False))
    except Exception as ex:
        status=dict(status="INCOMPLETE_CPU_DIAGNOSTIC",stage_C="NOT_EVALUATED",error_type=type(ex).__name__)
        if isinstance(ex,(ValueError,RuntimeError)) and len(str(ex))<180 and "/" not in str(ex):
            status["reason"]=str(ex)
        print(json.dumps(status,sort_keys=True))
        sys.exit(1)
