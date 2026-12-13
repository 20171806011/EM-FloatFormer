"""A2: observe pinned source without replacing, patching, or tuning any numerical op.

Import-only core. The caller MUST supply a real, independently checked guard;
this is not a Windows launch permission or a stand-alone checkpoint reader.
"""
from __future__ import annotations
from contextlib import contextmanager
from hashlib import sha256
from pathlib import Path
import os
import sys

HEAD = "51d194876ac71d5f1c89833770cd68c8719ac413"
PIN = "1619bded35762e98aa66f8712908e0dc6be211cf"
MANIFEST = "6b0fd9fbd9c9f811da12504a7cf83099583cad7f4462a54918adcbb8afb689fc"
EXPECTED = "ab776b5f4bae0c3230434aeedca46ee0f85dbd1f7d01f9f5cac74fe5dda6a9ea"
R5 = "3f454bffa0909bb69ce85051eddca124db06007087d7ba40ed700564821cdaac"
NEGATIVE = "9056c2df57fa31fcafd9ab837be8ae70b8ba53fcad442eb3292f1ba7c667f6e3"
LIMIT = 2_999_984_128
RECON = "global_recon_only"
CONST = "const_nuisance"
ARMS = ("qr_rho0", RECON, CONST)
INPUTS = ("q_perp", "raw_u_weight")
STAGES = (*INPUTS, "Q", "R", "diag_R", "diag_sign", "Q_corrected", "U_matmul", "U_contiguous")
INIT = ("q_r","q_s","q_m","q_block","q_full","q_perp","seed_mat","Q_init","R_init",
        "init_diag_sign","raw_u_weight")
SHA = {"stage14b":"ba4822a0dcffb81cfbb2cbc70f59f27290e7f55ea99bb367537f738dad2fe698",
       "qr_rho0":"a0b99e4efb9d831dc952c093763d6490266a0e638c4962883e9a7ff9fc394c38",
       RECON:"a203f56aa7b822976cc71f3b0c6013399ee47479cb7c03e71d6ec4f9a098053e",
       CONST:"5f4c6558df101abbd1655a557eeb49fd1439ebbc8f077840f377e8f48041431d"}
POLICY = dict(classification="DIAGNOSTIC_HISTORY_ONLY", decision="NO_GO",
    selected_arm=None, phase3a_admitted=False, independent_parent_confirmation=False,
    historical_fits=0, historical_updates=0, fresh_accessed=False, gpu_spend_usd=0,
    admission_rerun=False, windows_intermediates_supplied=False, cause="UNKNOWN")


def need(test, msg):
    if not test:
        raise ValueError(msg)


def file_digest(path):
    from hashlib import file_digest as fd
    p = Path(path)
    need(p.absolute() == p.resolve(strict=True) and p.is_file() and not p.is_symlink()
         and p.stat().st_nlink == 1, "linked or special input")
    with p.open("rb") as f:
        return fd(f, "sha256").hexdigest()


def prehash(cache, contract):
    need(contract.PIN == PIN and contract.MANIFEST == MANIFEST and contract.WEIGHTS == SHA
         and contract.U == EXPECTED and contract.LIMIT == LIMIT, "contract mismatch")
    files = contract.weight_paths(cache)
    need(set(files) == set(SHA) and all(q.is_relative_to(cache) for q in files.values()),
         "unexpected input list")
    need({k:file_digest(p) for k,p in files.items()} == SHA, "checkpoint mismatch")
    return {p:k for k,p in files.items()}


def digest(tensor, torch, authoritative):
    t = tensor.detach()
    need(t.device.type == "cpu" and t.dtype == torch.float32 and sys.byteorder == "little"
         and t.layout == torch.strided and 1 <= t.ndim <= 2
         and bool(torch.isfinite(t).all()), "noncanonical intermediate")
    c = t.contiguous()
    h = sha256(c.view(torch.uint8).numpy().tobytes(order="C")).hexdigest()
    need(h == authoritative(t), "source byte hash differs")
    return dict(shape=list(t.shape), stride=list(t.stride()), storage_offset=t.storage_offset(),
                is_contiguous=bool(t.is_contiguous()), nbytes=t.numel()*4, sha256=h,
                dtype="float32-le", device="cpu")


@contextmanager
def observe(tracer):
    need(sys.gettrace() is None and sys.getprofile() is None, "another tracer active")
    sys.settrace(tracer)
    try:
        yield
    finally:
        sys.settrace(None)


def trace_u(proj, reference, torch, authoritative):
    """Retain original locals by reference. No digest or substitute arithmetic inside QR/GEMM."""
    taps = {}
    def watch(frame,event,arg):
        if frame.f_code is not proj.orthogonal_u.__func__.__code__:
            return None
        if event=="line":
            d=frame.f_locals
            need(d["self"] is proj, "different projector")
            if frame.f_lineno==976:
                taps.update(q_perp=proj.q_perp, raw_u_weight=proj.raw_u_weight)
            elif frame.f_lineno==977:
                taps.update(Q=d["u_loc"], R=d["r_u"])
            elif frame.f_lineno==978:
                taps.update(diag_sign=d["diag_sign"])
            elif frame.f_lineno==979:
                taps.update(Q_corrected=d["u_loc"])
        elif event=="return":
            taps["U_matmul"]=arg
        return watch
    with torch.no_grad(), observe(watch):
        direct=proj.orthogonal_u()
    need(taps["U_matmul"] is direct,"missing return")
    taps.update(diag_R=torch.diagonal(taps["R"]),U_contiguous=direct.detach().contiguous())
    need(set(taps)==set(STAGES),"missing intermediate")
    stages={k:digest(taps[k],torch,authoritative) for k in STAGES}
    diag=taps["diag_R"]
    signs=taps["diag_sign"]
    need(bool(((signs==1.0) | (signs==-1.0)).all()) and
         torch.equal(signs==1.0,diag>=0.0), "source sign contract")
    counts=dict(positive=int((signs==1.0).sum()), negative=int((signs==-1.0).sum()),
                exact_zero_on_diagonal=int((diag==0.0).sum()))
    need(direct.shape==reference.shape and direct.dtype==reference.dtype==torch.float32
         and torch.equal(taps["U_contiguous"].view(torch.uint8),
                         reference.detach().contiguous().view(torch.uint8)),
         "traced output differs bitwise from uninstrumented bases")
    h=authoritative(reference)
    need(h==stages["U_contiguous"]["sha256"]==stages["U_matmul"]["sha256"],
         "source digest check failed")
    return dict(stages=stages, signs=counts, original_au_bases_sha256=h,
                bitwise_equal_uninstrumented=True, hash_agreement_all_stages=True)


def observe_sources(au, files, torch, guard):
    """Trace strict load vs constructor on all three inputs; detailed init only for RECON."""
    from research.stage14_open_signal import phase2_eval as ev, phase2_relational_encoder as enc
    candidate = ev.load_phase2_candidate_checkpoint.__code__
    ctor = enc.OrthogonalSubspaceProjector.__init__.__code__
    load = torch.load.__code__
    observations, loads, init = {}, [], {}
    active = [None]
    def sig(t):
        return digest(t,torch,au.tensor_hash)
    def pair(obj):
        return {k:sig(getattr(obj,k)) for k in INPUTS}
    def watch(frame,event,arg):
        code=frame.f_code
        if code is load and event=="call":
            d=frame.f_locals
            p=Path(d["f"])
            need(p in files and d["map_location"]=="cpu" and d["weights_only"] is True
                 and d["pickle_module"] is None and file_digest(p)==SHA[files[p]],
                 "unverified torch.load")
            loads.append(files[p])
            return None
        if code is candidate:
            line=frame.f_lineno
            if event=="call":
                need(active[0] is None, "nested load")
                guard()
                key=files[Path(frame.f_locals["candidate_ckpt"])]
                need(key in ARMS and key not in observations, "invalid candidate")
                active[0]=key
                observations[key]={"branch":"constructor_only", "strict_load_line":None}
            elif event=="line" and line in (1163,1169,1171,1173):
                d=frame.f_locals
                report=observations[active[0]]
                proj=d["cand_fe"].orth_proj
                if line==1163:
                    report.update(initial=pair(proj), checkpoint=None)
                elif line in (1169,1171):
                    if line==1169:
                        sd=d["orth_sd"]
                        prefix=("phase2_frontend_state_dict" if
                            d["full_sd"] is d["payload"].get("phase2_frontend_state_dict")
                            else "frontend_state_dict")
                        branch=prefix+".orth_proj.*"
                    else:
                        sd=d["payload"]["orth_proj_state_dict"]
                        branch="orth_proj_state_dict"
                    need(set(sd)==set(INPUTS), "unexpected orthogonal state keys")
                    report.update(branch=branch, strict_load_line=line,
                                  checkpoint={k:sig(sd[k]) for k in INPUTS})
                else:
                    report["effective"]=pair(proj)
                    selected=report["checkpoint"] or report["initial"]
                    need(all(selected[k]["sha256"]==report["effective"][k]["sha256"]
                             for k in INPUTS), "effective source differs from selected branch")
            elif event=="return":
                active[0]=None
            return watch
        if code is ctor and active[0]==RECON:
            if event=="line":
                d=frame.f_locals
                line=frame.f_lineno
                if line==962:
                    for name in ("q_r","q_s","q_m","q_block"):
                        init[name]=sig(d[name])
                elif line==963:
                    init["q_full"]=sig(d["q_full"])
                elif line==970:
                    init.update(q_perp=sig(d["q_perp"]),seed_mat=sig(d["mat"]),
                                Q_init=sig(d["u_init"]),R_init=sig(d["r_init"]))
                elif line==971:
                    init["init_diag_sign"]=sig(d["diag_sign"])
                elif line==972:
                    init["raw_u_weight"]=sig(d["u_init"])
            return watch
        return None
    with observe(watch):
        src,qr,hashes,orth=au.sources()
    need(tuple(observations)==ARMS and set(init)==set(INIT)
         and loads==[k for arm in ARMS for k in (arm,"stage14b")]
         and hashes==SHA, "incomplete source observation")
    need(set(orth)=={RECON,CONST} and all(v["passed"] and max(v["max_cross_u_error"],
         v["max_isometry_error"])<1e-4 for v in orth.values()), "orthogonality failure")
    need(all(init[k]["sha256"]==observations[RECON]["initial"][k]["sha256"]
             for k in INPUTS),"constructor mismatch")
    return src,qr,dict(arms=observations,init_recon=init,safe_load_sequence=loads,
                       original_orthogonality_passed=True)


def collect(cache, contract, torch, guard):
    """For use only INSIDE an authorized CPU worker whose native limits are already bound."""
    guard()
    need(__debug__ and os.environ.get("TORCH_FORCE_WEIGHTS_ONLY_LOAD")=="1"
         and os.environ.get("STAGE14_PUBLIC_CACHE_DIR")==str(cache)
         and torch.__version__=="2.12.1+cpu" and torch.version.cuda is None
         and torch.version.hip is None and torch.get_num_threads()==4
         and torch.get_default_dtype()==torch.float32 and torch.get_default_device().type=="cpu"
         and not torch.is_autocast_enabled("cpu"), "CPU contract")
    from research.stage14_open_signal import phase2_v2i_probe_protocol as pp
    au=pp.au
    need(au.RECON==RECON, "target mismatch")
    files=prehash(cache,contract)
    src,qr,provenance=observe_sources(au,files,torch,guard)
    guard()
    # Original computation, no line observer. No downstream gate or fitting code is invoked.
    original=au.bases(qr,src)[1][au.RECON]
    result=trace_u(src[RECON].orth_proj, original, torch, au.tensor_hash)
    guard()
    need(all(result["stages"][k]==provenance["arms"][RECON]["effective"][k] for k in INPUTS)
         and prehash(cache,contract)==files,"state drift")
    return dict(schema="v2j_a2_basis_trace_v1",public_head=HEAD,numerical_pin=PIN,
        source_manifest_sha256=MANIFEST,checkpoint_sha256=SHA,arm=RECON,
        byte_format="SHA256(detach.contiguous.numpy raw bytes; little-endian FP32; no header)",
        torch_version=str(torch.__version__),torch_git=torch.version.git_version,
        cpu_capability=torch.backends.cpu.get_cpu_capability(),
        torch_config_sha256=sha256(torch.__config__.show().encode()).hexdigest(),
        threads=torch.get_num_threads(),interop_threads=torch.get_num_interop_threads(),
        platform=sys.platform,provenance=provenance,**result)

