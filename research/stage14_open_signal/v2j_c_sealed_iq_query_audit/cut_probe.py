"""Trusted-side real G2 diagnostic renders only; never invoke the full encoder."""
import argparse
from hashlib import sha256
import importlib.metadata as md
import json
import os
from pathlib import Path
import resource
import sys

CPU_CAP=2_999_984_128
MODES=("power_only","metadata_only")
ANCHOR_A="a52d56d84fe39c784b29d989c79ba761bd5ab98c063e055568bc9ad75c2f9517"
ANCHOR_LINUX="8f6cd4a112d5ac40538504d0d7aac603d82e2b9ae53c04ef07755214d296c99d"
ANCHOR_MAIN="a0a469e23d199d6ed3152d478dcf08fc3ca7af522f837f6f4029f4ee5bdf4a5c"


def need(ok,why):
    if not ok:
        raise ValueError(why)


def digest(d):
    return sha256(d).hexdigest()


def verify(root,pin):
    raw=(root/"SHA256SUMS").read_bytes()
    need(digest(raw)==pin,"verified project manifest")
    for l in raw.decode("ascii").splitlines():
        want,name=l.split("  ",1)
        rel=Path(name)
        need(not rel.is_absolute() and ".." not in rel.parts,"manifest file names")
        f=root/rel
        need(f.is_file() and not f.is_symlink() and digest(f.read_bytes())==want,"manifest bytes")


def main(a):
    need(sys.platform=="linux" and sys.byteorder=="little" and sys.version_info[:3]==(3,12,16),
         "pinned Linux CPU ABI")
    resource.setrlimit(resource.RLIMIT_AS,(CPU_CAP,CPU_CAP))
    os.environ.update(CUDA_VISIBLE_DEVICES="",HF_HUB_OFFLINE="1",HF_HUB_DISABLE_IMPLICIT_TOKEN="1",
                      HF_HUB_DISABLE_TELEMETRY="1",OMP_NUM_THREADS="4",MKL_NUM_THREADS="4",
                      OPENBLAS_NUM_THREADS="1",TOKENIZERS_PARALLELISM="false",TORCH_FORCE_WEIGHTS_ONLY_LOAD="1")
    for path,expected in ((a.host_a,ANCHOR_A),(a.linux,ANCHOR_LINUX),(a.pilot,ANCHOR_MAIN)):
        verify(path,expected)
    sys.path[:0]=[str(a.host_a),str(a.linux),str(a.pilot)]
    import g2_preflight as old
    import probe as lp
    from cases import generate
    source,n,_=old.verify_source(a.project_src,a.prior)
    old.verify_checkpoints(a.cache)
    sys.path[:0]=[str(source),str(a.prior)]
    os.environ["STAGE14_PUBLIC_CACHE_DIR"]=str(a.cache)
    with old.exact_wheel(a.scipy_wheel):
        vv={k:md.version(k) for k in ("torch","transformers","numpy","scipy","safetensors")}
        need(vv=={"torch":"2.14.1+cpu","transformers":"5.24.0","numpy":"2.3.5",
                  "scipy":"1.17.0","safetensors":"0.8.0"},"CPU dependencies")
        import torch
        need(torch.version.cuda is None and str(torch.__version__)==vv["torch"],"CPU only")
        torch.set_num_threads(4)
        torch.set_num_interop_threads(1)
        from e3.frontend import verified_parent, Flat
        from research.stage14_open_signal.phase2_v2g_host_amp32 import Qwen35HostPrefixAdapter as G2
        from research.stage14_open_signal.phase2_relational_encoder import OrthogonalSubspaceProjector
        from research.stage14_open_signal.phase2_v2_116tok import DedicatedRelationalFrontend
        from linux_binding import make_bound
        bin={ "python_executable":lp.file_hash(Path(sys.executable).resolve()),
              "torch_cpu_library":lp.file_hash(Path(torch.__file__).parent/"lib"/"libtorch_cpu.so"),
              "torch_C_extension":lp.file_hash(Path(torch._C.__file__)) }
        need(bin==lp.RUNTIME_PINS and n==52,"CPU runtime identity")
        adapters,_=lp.capture_generation(G2,OrthogonalSubspaceProjector,DedicatedRelationalFrontend)
        g=generate()
        (n1,u),(n2,v)=next(g),next(g)
        need((n1,n2)==("p1g1s0","p1g1s1") and u!=v,"fixed two raw twins")
        x=tuple(torch.frombuffer(bytearray(r),dtype=torch.complex64).reshape(1,8192) for r in (u,v))
        m=torch.ones((1,8192),dtype=torch.bool)
        need(torch.equal(x[0].real.square()+x[0].imag.square(),x[1].real.square()+x[1].imag.square()),
             "not a same-point-power pair")
        with verified_parent(a.parent_host) as (packet,parent):
            bound=make_bound(parent,packet,G2)
            front=Flat(bound.InProcessC25(**adapters)).eval()
            modes={k:0 for k in adapters}
            handles=lp.hook_encoder(adapters,modes)
            w_hits=[]
            wh=[z.register_forward_hook(lambda *a:w_hits.append(1))
                for z in (front.W,*(o.W for o in adapters.values()))]
            frozen=lp.observe_snapshot(adapters,front)
            cuts={}
            try:
                with torch.no_grad():
                    for mode in MODES:
                        z=[front(row,m,mode=mode) for row in x]
                        need(all(t.dtype==torch.bfloat16 and tuple(t.shape)==(1,116,2560)
                                 and t.is_contiguous() and t.isfinite().all() for t in z),
                             "actual complete cut output")
                        want=tuple(t.view(torch.uint8) for t in z)
                        cuts[mode]=dict(equal_exact_BF16_bytes=bool(torch.equal(*want)),
                                        different_byte_positions=int((want[0]!=want[1]).count_nonzero()),
                                        bytes_per_representation=want[0].numel(),
                                        ordered_sha256=[digest(q.numpy().tobytes()) for q in want])
                need(front.calls==0 and modes=={"full":0,"power_only":0,"metadata_only":0}
                     and not w_hits and frozen==lp.observe_snapshot(adapters,front),
                     "a cut called the full encoder/W or drifted")
            finally:
                for h in (*handles,*wh):h.remove()
    old.verify_checkpoints(a.cache)
    return dict(status="REAL_G2_DIAGNOSTIC_CUTS_ONLY",ref="C-LINUX-G2-CPU-v1",
                composition_preserved=True,cuts=cuts,full_encoder_calls_in_this_entry=0,
                source_encoders_invoked=dict(full=0,power_only=0,metadata_only=0),W_calls=0,
                raw_sha256=[digest(u),digest(v)],same_point_power=True,same_default_metadata=True,
                same_dense_acquisition_mask=True,raw_rows_count=2,native_gpu=False,
                real_4B_evaluated=False,CU_incurred=0,stage_C="NOT_EVALUATED")


if __name__=="__main__":
    ap=argparse.ArgumentParser(allow_abbrev=False,description=__doc__)
    for name in ("host-a","linux","pilot","project-src","prior","cache","parent-host","scipy-wheel"):
        ap.add_argument("--"+name,required=True,type=Path)
    opts=ap.parse_args()
    need(all(v.is_absolute() for v in vars(opts).values()),"absolute authorized inputs")
    print(json.dumps(main(opts),sort_keys=True,indent=2,allow_nan=False))
