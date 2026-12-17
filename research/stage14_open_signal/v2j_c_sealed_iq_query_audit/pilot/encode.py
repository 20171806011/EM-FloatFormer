"""Authenticated trusted-side data → Linux G2 final bytes. No query input."""
import argparse
from hashlib import sha256
import importlib.metadata
import json
import os
from pathlib import Path
import resource
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from cases import TOTAL_CASES, RAW_B
from sealed_decoder import PACKET_B
A_SHA="a52d56d84fe39c784b29d989c79ba761bd5ab98c063e055568bc9ad75c2f9517"
LIN_SHA="8f6cd4a112d5ac40538504d0d7aac603d82e2b9ae53c04ef07755214d296c99d"
PLAN_SHA="f4105fca7a1d8c961435b197f5bbf9cb47d92e2a6d38c97044cc8dee45f6839c"


def need(ok,why):
    if not ok: raise ValueError(why)


def verify(root,pin):
    need(root.is_absolute(),"absolute source input required")
    b=(root/"SHA256SUMS").read_bytes()
    need(sha256(b).hexdigest()==pin,"source manifest")
    for l in b.decode().splitlines():
        h,k=l.split("  ",1)
        f=root/k
        need(not f.is_symlink() and sha256(f.read_bytes()).hexdigest()==h,"frozen source file")


def go(a):
    resource.setrlimit(resource.RLIMIT_AS,(2_999_984_128,2_999_984_128))
    os.environ.update(CUDA_VISIBLE_DEVICES="",HF_HUB_OFFLINE="1",HF_HUB_DISABLE_IMPLICIT_TOKEN="1",
        HF_HUB_DISABLE_TELEMETRY="1",OMP_NUM_THREADS="4",MKL_NUM_THREADS="4",OPENBLAS_NUM_THREADS="1",
        TORCH_FORCE_WEIGHTS_ONLY_LOAD="1",TOKENIZERS_PARALLELISM="false")
    need(sys.version_info[:3]==(3,12,16) and sys.platform=="linux" and sys.byteorder=="little","Linux CPU")
    need(sha256((HERE/"PREFREEZE.md").read_bytes()).hexdigest()==PLAN_SHA,"pre-freeze changed")
    verify(a.linux,LIN_SHA)
    verify(a.a_package,A_SHA)
    sys.path[:0]=[str(a.a_package),str(a.linux)]
    import g2_preflight as up
    import probe as linux
    source,n,_=up.verify_source(a.project_src,a.prior)
    up.verify_checkpoints(a.cache)
    sys.path[:0]=[str(source),str(a.prior)]
    os.environ["STAGE14_PUBLIC_CACHE_DIR"]=str(a.cache)
    with up.exact_wheel(a.scipy_wheel):
        want=dict(torch="2.14.1+cpu",transformers="5.24.0",numpy="2.3.5",scipy="1.17.0",safetensors="0.8.0")
        need({k:importlib.metadata.version(k) for k in want}==want,"CPU versions")
        import torch
        from e3.frontend import verified_parent, Flat
        from research.stage14_open_signal.phase2_v2g_host_amp32 import Qwen35HostPrefixAdapter as G2
        from research.stage14_open_signal.phase2_relational_encoder import OrthogonalSubspaceProjector
        from research.stage14_open_signal.phase2_v2_116tok import DedicatedRelationalFrontend
        need(str(torch.__version__)==want["torch"] and torch.version.cuda is None,"CPU-only")
        tree={"python_executable":linux.file_hash(Path(sys.executable).resolve()),
              "torch_cpu_library":linux.file_hash(Path(torch.__file__).parent/"lib"/"libtorch_cpu.so"),
              "torch_C_extension":linux.file_hash(Path(torch._C.__file__))}
        need(tree==linux.RUNTIME_PINS and n==52,"runtime pin")
        torch.set_num_threads(4); torch.set_num_interop_threads(1)
        adapters,_=linux.capture_generation(G2,OrthogonalSubspaceProjector,DedicatedRelationalFrontend)
        with verified_parent(a.parent_host) as (packet,parent):
            bound=linux.make_bound(parent,packet,G2)
            front=Flat(bound.InProcessC25(**adapters)).eval()
            modes={k:0 for k in adapters}
            handles=linux.hook_encoder(adapters,modes)
            frozen=linux.observe_snapshot(adapters,front)
            mask=torch.ones(1,8192,dtype=torch.bool)
            distinct=set()
            try:
                with torch.no_grad():
                    for i in range(TOTAL_CASES):
                        raw=sys.stdin.buffer.read(RAW_B)
                        need(len(raw)==RAW_B,"bad trusted raw frame")
                        r=sha256(raw).digest()
                        need(r not in distinct,"one encode per distinct waveform")
                        distinct.add(r)
                        x=torch.frombuffer(bytearray(raw),dtype=torch.complex64).reshape(1,8192)
                        y=front(x,mask)
                        need(front.calls==i+1==modes["full"] and modes["power_only"]==modes["metadata_only"]==0,
                             "exactly one authentic call")
                        need(y.shape==(1,116,2560) and y.is_contiguous() and y.dtype==torch.bfloat16,
                             "original literal contiguous BF16")
                        # view a fixed native word stream, NOT an FP32 cast or an export of inputs.
                        blob=y.view(torch.uint8).numpy().tobytes()
                        need(len(blob)==PACKET_B,"full final payload")
                        sys.stdout.buffer.write(blob)
                need(not sys.stdin.buffer.read(1),"additional raw/label data at encoder")
                need(frozen==linux.observe_snapshot(adapters,front),"frozen source or W drift")
                try: parent.check(adapters["full"],"full")
                except RuntimeError as e: need(str(e)=="projection identity","wrong original negative")
                else: raise ValueError("wrong historical acceptance")
            finally:
                for h in handles: h.remove()
        up.verify_checkpoints(a.cache)
    return 0


if __name__=="__main__":
    p=argparse.ArgumentParser(allow_abbrev=False)
    for k in ("a-package","linux","project-src","prior","cache","parent-host","scipy-wheel"):
        p.add_argument("--"+k,required=True,type=Path)
    try:
        args=p.parse_args()
        need(all(x.is_absolute() for x in vars(args).values()),"absolute input paths")
        sys.exit(go(args))
    except Exception as e:
        # No partial or text output is accepted by the outer reviewer.
        print(json.dumps(dict(status="INCOMPLETE",error_type=type(e).__name__)),file=sys.stderr)
        sys.exit(1)
