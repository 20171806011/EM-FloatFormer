"""CPU-only authentic G2 observation. No GPU, Qwen weight access, network, or admission.
Native requirements are unchanged even when the isolated diagnostic is positive.
"""
import argparse
from contextlib import contextmanager
from hashlib import file_digest, sha256
import importlib.metadata
import inspect
import json
from pathlib import Path, PurePosixPath
import os
import resource
import stat
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

PARENT_REF = "a2b8275261bcd1a21ff82aaa61138845f6618e8a"
PARENT_LOCK = "a733130203db21178842ac0b27c4f95652f7401bc841c0c54b7ebaa3491e7d33"
SOURCE_LOCK = "6b0fd9fbd9c9f811da12504a7cf83099583cad7f4462a54918adcbb8afb689fc"
G2_SHA = "0c0a8e9138bf2f9d17412b5a374d28d27ef380e87fb009eccb73c2fef33e608c"
SCIPY_SHA = "9eeb9b5f5997f75507814ed9d298ab23f62cf79f5a3ef90031b1ee2506abdb5b"
HISTORICAL_U = "ab776b5f4bae0c3230434aeedca46ee0f85dbd1f7d01f9f5cac74fe5dda6a9ea"
PUBLISHED_LINUX_U = "3f454bffa0909bb69ce85051eddca124db06007087d7ba40ed700564821cdaac"
MODES = ("full", "power_only", "metadata_only")
PAGES = (1, 4, 8, 16)
C25 = "v2f_ext_c_g025"
ORTH_BOUND = 1e-4
CAP = 2_999_984_128
SOURCES = {
    "checkpoints/stage14b/stage14b_full_final.pt":
        (6_582_565, "ba4822a0dcffb81cfbb2cbc70f59f27290e7f55ea99bb367537f738dad2fe698"),
    "checkpoints/phase2_ssl/phase2_global_recon_only_s24101_exported.pt":
        (24_471_211, "a203f56aa7b822976cc71f3b0c6013399ee47479cb7c03e71d6ec4f9a098053e"),
}


class Reject(ValueError):
    pass


def need(test, message):
    if not test:
        raise Reject(message)


def blob(p):
    f = p.lstat()
    need(stat.S_ISREG(f.st_mode) and f.st_nlink == 1, "regular single-link inputs only")
    stamp = (f.st_ino,f.st_dev,f.st_size,f.st_mtime_ns,f.st_ctime_ns)
    fd = os.open(p,os.O_RDONLY | getattr(os,"O_NOFOLLOW",0))
    with os.fdopen(fd,"rb") as fh:
        def current(s): return (s.st_ino,s.st_dev,s.st_size,s.st_mtime_ns,s.st_ctime_ns)
        need(current(os.fstat(fd)) == stamp, "source changed before read")
        h = file_digest(fh,"sha256").hexdigest()
        need(current(os.fstat(fd)) == stamp == current(p.lstat()), "source changed during read")
    return h


def under(where, rel):
    name = PurePosixPath(rel)
    need(not name.is_absolute() and all(p not in (".", "..") for p in name.parts),
         "invalid anchored source path")
    cur = where
    for p in name.parts:
        cur = cur/p
        need(not cur.is_symlink(), "linked path rejected")
    return cur


def verify_source(tree, stagea):
    parents = stagea/"SHA256SUMS"
    need(blob(parents)==PARENT_LOCK, "wrong Stage A checksum manifest")
    entries = [line.split("  ",1) for line in parents.read_text().splitlines()]
    need(len(entries) == len({rel for _,rel in entries}), "duplicate artifact")
    need(all(blob(under(stagea,rel)) == h for h,rel in entries), "Stage A artifact mismatch")
    manifest = tree/"source_sha256.json"
    need(blob(manifest)==SOURCE_LOCK, "source manifest mismatch")
    manifest = json.loads(manifest.read_bytes())["sources"]
    src = tree/"src"
    paths = list(src.rglob("*"))
    need(not any(p.is_symlink() for p in paths) and src.is_dir() and not src.is_symlink(),
         "source directory or symlink")
    need(set(manifest) == {p.relative_to(src).as_posix() for p in paths if p.is_file()}
         and len(manifest) == 40, "source file set")
    seen = {rel:blob(under(src,rel)) for rel in manifest}
    need(all(v in (manifest[k]["sha256"],manifest[k]["sha256_lf"]) for k,v in seen.items()),
         "historical loader source mismatch")
    need(seen["research/stage14_open_signal/phase2_v2g_host_amp32.py"] == G2_SHA, "G2 source")
    return src, len(entries), sum(f.startswith("research/stage14") for f in seen)


def verify_checkpoints(cache):
    need(cache.is_absolute() and cache.is_dir() and not cache.is_symlink(), "local cache not staged")
    for k,(n,h) in SOURCES.items():
        p = under(cache,k)
        need(p.stat().st_size == n and blob(p) == h, "checkpoint bytes or SHA")


@contextmanager
def exact_wheel(file):
    need(blob(file) == SCIPY_SHA, "SciPy wheel identity")
    with TemporaryDirectory(prefix="stagea-g2-scipy-") as target, ZipFile(file) as z:
        names = z.namelist()
        need(len(names) == len(set(names)) and sum(n.file_size for n in z.infolist()) < 130*2**20,
             "bad SciPy wheel member set")
        need(all(n.startswith(("scipy/", "scipy.libs/", "scipy-1.17.0.dist-info/")) and
                 ".." not in PurePosixPath(n).parts and "\\" not in n for n in names), "bad wheel path")
        need(all(not stat.S_ISLNK(n.external_attr >> 16) for n in z.infolist()),
             "bad wheel symlink")
        z.extractall(target)
        sys.path.insert(0,target)
        try:
            yield
        finally:
            sys.path.remove(target)


def mode_v2(adapter, mode):
    """The only proposed ABI normalization. This function is not an authorization."""
    need(mode in MODES and adapter.mode == mode, "outer adapter mode mismatch")
    inside = "meta_only" if mode == "metadata_only" else mode
    need(adapter.frontend.mode == inside, "inner frontend mode mismatch")
    return inside


def projection_v2(bound, adapter, mode, device):
    """Preflight variant addressing only mode spelling and object colocation.

    It is NOT used by the original binder or native runner. No change to U, beta,
    checkpoint checks, orthogonality, underlying frozen full parameter digest, or W.
    """
    import torch
    mode_v2(adapter,mode)
    need(type(adapter).__name__ == "Qwen35HostPrefixAdapter"
         and blob(Path(inspect.getfile(type(adapter)))) == bound.G2_SHA, "G2 identity")
    f = adapter.frontend
    need(adapter.stage14b_sha256 == bound.HIST["stage14b_full_final.pt"]
         and adapter.source_sha256 == bound.HIST["phase2_global_recon_only_s24101_exported.pt"],
         "checkpoint identity")
    need(f.encoder_variant == bound.C25 and f.encoder.variant == bound.C25, "C25 identity")
    need(bound.sha(f.u) == bound.HIST["U"], "historical U digest mismatch")
    need(float(f.beta_r) == bound.HIST["beta_r"] and 0 <= float(adapter.orth) < ORTH_BOUND,
         "beta or orthogonality")
    need(not any(m.training for m in f.modules()) and all(
        p.dtype == torch.float32 and not p.requires_grad and p.grad is None for p in f.parameters()),
         "unfrozen G2")
    need(bound.old_hash(f) == bound.FRONTEND_PARAMETER_DIGEST, "original parameter digest")
    need(all(str(t.device) == device for t in (*tuple(adapter.parameters()),*tuple(adapter.buffers()))),
         "G2 device colocation including original W")
    w = adapter.W
    need(type(w) is torch.nn.Linear and w.bias is None and tuple(w.weight.shape) == (2560,17)
         and w.weight.dtype == torch.float32 and w.weight.grad is None, "W contract")


def state(adapter, bh):
    """Observation only: dtype/device/value digest without exporting any tensor."""
    import torch
    h = sha256()
    for k,t in list(adapter.named_parameters())+list(adapter.named_buffers()):
        h.update(str((k,t.shape,str(t.dtype),str(t.device),t.requires_grad)).encode("utf-8"))
        for p in t.detach().contiguous().reshape(-1).view(torch.uint8).split(2**20):
            h.update(memoryview(p.cpu().numpy()))
    return h.hexdigest(),bh(adapter.W.weight)


def failures(check, adapter, mode, acceptable):
    try:
        check()
    except (Reject,RuntimeError) as exc:
        message = str(exc)
        need(message in acceptable, "unexpected binding rejection")
        return message
    return None


def bit_equal(x,y):
    import torch
    return (x is not None and y is not None and x.dtype == y.dtype
            and x.shape == y.shape and x.device == y.device
            and torch.equal(x.contiguous().view(torch.uint8),y.contiguous().view(torch.uint8)))


def diagnostic(adapters, packet, signal):
    """Compare authentic G2 direct calls with independent composition of its layers.
    Never call or modify InProcessC25; no model, staged runtime, admission or saved outputs.
    """
    import torch
    from torch.nn import functional as F
    from research.stage14_open_signal.iq_frontend import AcquisitionMetadata
    from e3.frontend import WIDTH, SAMPLES
    counts = {m:0 for m in MODES}
    handles = []
    def watch(mode):
        def hook(*_):
            counts[mode] += 1
        return hook
    for k,adapter in adapters.items():
        handles.append(adapter.frontend.encoder.register_forward_hook(watch(k)))
    pages = []
    try:
        with torch.no_grad():
            for p in PAGES:
                row = dict(pages=p, slots=116*p, same_process_bytes={},
                           direct_calls={}, decomposed_calls={}, control_pairs={})
                x, v = signal(p,2)
                x,v = x.reshape(p,SAMPLES),v.reshape(p,SAMPLES)
                for mode,a in adapters.items():
                    begin = counts[mode]
                    original = a(x,v)
                    after = counts[mode]
                    y = torch.zeros_like(x) if mode == "metadata_only" else x
                    z = a.frontend(y, [AcquisitionMetadata()]*p, sample_valid_mask=v,
                                   out_dtype=torch.float32)
                    if mode == "full":
                        # Previously pinned question-free structural reference. It is
                        # independent of the G2 _public_rel implementation.
                        rel = z[:,92:116] + F.linear(packet.structural(v),a.W.weight)
                        z = torch.cat((z[:,:92],rel),dim=1)
                    z = z.bfloat16().reshape(1,116*p,WIDTH)
                    exp = int(mode == "full")
                    need(after-begin == counts[mode]-after == exp, "encoder isolation")
                    need(z.isfinite().all() and bit_equal(original,z), "local composition mismatch")
                    row["same_process_bytes"][mode] = True
                    row["direct_calls"][mode] = after-begin
                    row["decomposed_calls"][mode] = counts[mode]-after
                    q = z.view(p,116,WIDTH)
                    if mode != "full":
                        need(q[:,:(64 if mode == "power_only" else 88)].contiguous()
                             .view(torch.uint8).count_nonzero() == 0
                             and q[:,92:].contiguous().view(torch.uint8).count_nonzero() == 0,
                             "forbidden negative-control lanes")
                    twins = [signal(p,k) for k in (0,2 if mode == "metadata_only" else 1)]
                    need(not bit_equal(twins[0][0],twins[1][0]), "identical diagnostic inputs")
                    pending = counts[mode]
                    x0,x1 = (a(w.reshape(p,SAMPLES),mask.reshape(p,SAMPLES))
                             for w,mask in twins)
                    need(counts[mode]-pending == 2*exp and bit_equal(x0,x1) == (not exp),
                         "unexpected negative or positive control")
                    row["control_pairs"][mode] = ("DIFFERENT" if exp else "SAME")
                pages.append(row)
            bypass = {}
            full = adapters["full"]
            n = counts["full"]
            valid = torch.ones(1,8192,dtype=torch.bool)
            dark = torch.zeros_like(valid)
            zero = torch.zeros_like(valid,dtype=torch.complex64)
            need(full(None) is None and full(zero,dark) is None and counts["full"]==n, "bypass")
            bypass["absent_and_dark_no_encoding"] = True
            need(tuple(full(zero,valid).shape)==(1,116,WIDTH) and counts["full"]==n+1, "valid zero lost")
            bypass["valid_zero_preserved"] = True
    finally:
        for h in handles:
            h.remove()
    return dict(kind="LOCAL_ORIGINAL_G2_COMPOSITION_ONLY", production_binding_used=False,
                pages=pages, bypass=bypass, totals=counts)


def evaluate(opts):
    need(sys.platform == "linux" and sys.version_info[:3] == (3,12,16), "required CPU environment")
    old = resource.getrlimit(resource.RLIMIT_AS)
    need(old[1] == resource.RLIM_INFINITY or old[1] >= CAP, "insufficient permitted virtual address limit")
    resource.setrlimit(resource.RLIMIT_AS,(CAP,CAP))
    os.environ.update(CUDA_VISIBLE_DEVICES="",HF_HUB_OFFLINE="1",HF_HUB_DISABLE_IMPLICIT_TOKEN="1",
        HF_HUB_DISABLE_TELEMETRY="1",OMP_NUM_THREADS="4",MKL_NUM_THREADS="4",
        OPENBLAS_NUM_THREADS="1",TOKENIZERS_PARALLELISM="false",TORCH_FORCE_WEIGHTS_ONLY_LOAD="1")
    if __package__:
        from .binding_v2 import versioned_binding
    else:
        sys.path.insert(0,str(Path(__file__).resolve().parent))
        sys.modules.setdefault("g2_preflight",sys.modules[__name__])
        from binding_v2 import versioned_binding
    for directory in (opts.project_src,opts.prior,opts.cache,opts.parent_host):
        need(directory.is_absolute(), "absolute local material required")
    src, n, s = verify_source(opts.project_src, opts.prior)
    verify_checkpoints(opts.cache)
    os.environ["STAGE14_PUBLIC_CACHE_DIR"]=str(opts.cache)
    sys.path[:0] = [str(src),str(opts.prior)]
    with exact_wheel(opts.scipy_wheel):
        versions = {k:importlib.metadata.version(k) for k in ("torch","transformers","numpy","scipy")}
        need(versions == {"torch":"2.14.1+cpu","transformers":"5.24.0","numpy":"2.3.5","scipy":"1.17.0"},
             "software versions")
        import torch
        need(str(torch.__version__) == versions["torch"] and torch.version.cuda is None, "CPU torch")
        torch.set_num_threads(4)
        torch.set_num_interop_threads(1)
        from e1.e1_validate import lock
        from e3.frontend import signal, verified_parent
        from research.stage14_open_signal.phase2_v2g_host_amp32 import Qwen35HostPrefixAdapter
        need(blob(Path(inspect.getfile(Qwen35HostPrefixAdapter)))==G2_SHA, "G2 import drift")
        records, adapters = {}, {}
        with torch.random.fork_rng(devices=[]):
            for mode in MODES:
                torch.manual_seed(613)
                adapters[mode] = Qwen35HostPrefixAdapter(mode=mode,encoder_variant=C25).eval().requires_grad_(False)
        with verified_parent(opts.parent_host) as (packet,bound):
            expected = lock()["historical_frontend"]
            need(expected == bound.HIST and bound.HIST["U"] == HISTORICAL_U and bound.G2_SHA == G2_SHA,
                 "historical lock divergence")
            proposed = versioned_binding(bound,packet,expected_device="cpu")
            before = {mode:state(adapter,bound.sha) for mode,adapter in adapters.items()}
            for label,a in adapters.items():
                f = a.frontend
                actual_u = bound.sha(f.u)
                inner = mode_v2(a,label)
                params = bound.old_hash(f)
                need(a.stage14b_sha256 == expected["stage14b_full_final.pt"]
                     and a.source_sha256 == expected["phase2_global_recon_only_s24101_exported.pt"],
                     "loaded source identity")
                need(f.encoder_variant == C25 and f.encoder.variant == C25 and params == bound.FRONTEND_PARAMETER_DIGEST,
                     "froze original C25")
                need(all(t.device.type=="cpu" and t.dtype==torch.float32 and not t.requires_grad
                         and t.grad is None for t in f.parameters()) and not any(m.training for m in f.modules()),
                     "source freeze")
                wrong = 0
                for mode in (*MODES,"meta_only","sham"):
                    if mode == label:
                        continue
                    need(failures(lambda:mode_v2(a,mode),a,label,{"outer adapter mode mismatch"})
                         is not None,"incorrect requested mode accepted")
                    wrong += 1
                # Isolate the second failure with a wrong inner state, independent of U.
                m = f.legacy.ablation_mode
                try:
                    f.legacy.ablation_mode = "power_only" if inner != "power_only" else "full"
                    need(failures(lambda:mode_v2(a,label),a,label,{"inner frontend mode mismatch"})
                         is not None,"incorrect inner mode accepted")
                finally:
                    f.legacy.ablation_mode = m
                init_w = bound.sha(a.W.weight)
                a.to("cpu")
                need(init_w == bound.sha(a.W.weight) and a.W.weight.device.type=="cpu",
                     "original W changed at device boundary")
                other = {"projection identity","unfrozen source","frontend digest"}
                original = failures(lambda:bound.check(a,label),a,label,other)
                v2 = failures(lambda:proposed.check(a,label),a,label,
                              {"historical U digest mismatch","beta or orthogonality"})
                records[label] = dict(original_outer_mode=label, original_inner_mode=inner,
                    old_exact_mode_match=inner==label, proposed_mode_check=True,
                    wrong_requested_modes_rejected=wrong, wrong_inner_modes_rejected=1,
                    expected_U_sha256=HISTORICAL_U, observed_U_sha256=actual_u,
                    historical_U_exact=actual_u==HISTORICAL_U,
                    published_linux_U_exact=actual_u==PUBLISHED_LINUX_U,
                    beta_r_exact=float(f.beta_r)==expected["beta_r"],
                    orthogonality=float(a.orth), orthogonality_less_than_1e_4=0<=float(a.orth)<ORTH_BOUND,
                    original_parameter_digest_match=True, no_device_change_on_cpu=True, W_bytes_preserved=True,
                    original_binding_rejected=original, proposed_projection_rejected=v2)
            strict_constructor = None
            if any(not row["historical_U_exact"] for row in records.values()):
                strict_constructor = failures(lambda:proposed.InProcessC25(**adapters),
                                              adapters["full"],"full",{"historical U digest mismatch"})
                need(strict_constructor is not None,"proposed constructor admitted wrong U")
            measured = diagnostic(adapters,packet,signal) if opts.observe else None
            need(before == {mode:state(adapter,bound.sha) for mode,adapter in adapters.items()},
                 "source or W changed during observation")
        verify_checkpoints(opts.cache)
    return dict(status="BLOCKED_NO_LAUNCH", stage_C="NOT_EVALUATED", real_4b_loaded=False,
                native_run=False, gpu_used=False, optimizer_steps=0,
                parent_ref=PARENT_REF, stagea_manifest_sha256=PARENT_LOCK, pinned_stagea_files=n,
                pinned_source_files=40, pinned_stage14_files=s, torch_version=versions["torch"],
                checkpoint_files=2, checkpoint_sha256_verified=True, private_tensor_exports=0,
                expected_gate_unchanged=True, frontend_modes=records, diagnostics=measured,
                proposed_binding_constructor_rejection=strict_constructor,
                verified_native_same_process_binding=False,
                native_host_memory_minimum_bytes=16*2**30, memory_bound_bytes=CAP)


def main(args=None):
    p = argparse.ArgumentParser(allow_abbrev=False)
    for name in ("project-src","prior","cache","parent-host","scipy-wheel"):
        p.add_argument("--"+name,type=Path,required=True)
    p.add_argument("--observe",action="store_true",
                   help="local authentic frontend diagnostic; never attempts original or native binding")
    opt = p.parse_args(args)
    try:
        print(json.dumps(evaluate(opt),sort_keys=True,indent=2,allow_nan=False))
    except Reject as e:
        print(json.dumps(dict(status="BLOCKED_NO_LAUNCH",stage_C="NOT_EVALUATED",reason=str(e))))
    except Exception as e:
        print(json.dumps(dict(status="BLOCKED_NO_LAUNCH",stage_C="NOT_EVALUATED",error_type=type(e).__name__)))
    return 78


if __name__ == "__main__":
    raise SystemExit(main())
