"""Small authenticated official-Qwen CPU leaf probes. Not a decoder or model forward."""
from contextlib import contextmanager
from hashlib import sha256
import json
import mmap
import os
from pathlib import Path
from tempfile import TemporaryFile
import resource
import sys
import time

import plan as p
from ranges import Reader,RangeError

MODELS=("model.language_model.layers.0.linear_attn.conv1d.weight",
        "model.language_model.layers.0.linear_attn.in_proj_b.weight",
        "model.language_model.layers.3.self_attn.k_proj.weight")
# 65,536 + 163,840 + 5,242,880 + 3,161; no retry or payload outside these ranges.
PROBE_CAP=5_475_417
E1_SOURCE={"e1_validate.py":"9df3c531917286896d45010b1da562bf09f76bed612ea5fcba21d9e8a3efc35c",
           "e1_runtime.py":"1718c94af8345b8515249f188d47220f85b046b1a7161b99a53cf8a792f58490"}


def setup(e1):
    for key,value in E1_SOURCE.items():
        p.pinned(e1/key,value)
    sys.path.insert(0,str(e1))
    import e1_runtime as rt
    software=rt.setup()
    return rt,software


def hashes(torch,t):
    raw=t.detach().contiguous().view(torch.uint8).numpy()
    return sha256(memoryview(raw)).hexdigest()


def compact(root,e1,stream):
    # Do not claim zero external spend from this record; this process never
    # opens a pay-enabled interface or requests a runtime/purchase.
    outcome=dict(status="STOPPED",exact_4b_text_forward=False,loaded_723=False,device="cpu",
                 stage_C="NOT_EVALUATED",training_steps=0,real_vision_weights=0,
                 real_mtp_weights=0,observations=[],revision=p.REV,source="official_sha_verified_only")
    reader=Reader(root,PROBE_CAP)
    target="preflight"
    try:
        p.need(p.mem() >= 3*2**30 and p.free(root)>=p.DISK_RESERVE+6*2**20,"small probe reserve")
        lock,g,rows,counts=p.inventory(e1,stream)
        targets=[rows[k] for k in MODELS]
        p.need(sum(r.nbytes for r in targets)+lock["files"]["config.json"]["bytes"]==PROBE_CAP,
               "real probe bytes")
        target="cpu_operator_setup"
        _,software=setup(e1)
        outcome["software"]=software
        import torch
        from transformers import Qwen3_5Config
        from transformers.models.qwen3_5.modeling_qwen3_5 import Qwen3_5DecoderLayer,causal_conv1d_fn
        target="official_config"
        raw=reader.config(lock["files"]["config.json"])
        cfg=Qwen3_5Config.from_dict(p.unpack(raw)).text_config
        cfg._attn_implementation="sdpa"
        p.need(cfg.hidden_size==2560 and cfg.num_hidden_layers==32 and cfg.vocab_size==248320 and
               cfg.layer_types==(["linear_attention"]*3+["full_attention"])*8,"official geometry")
        outcome["actual_config_sha256"]=sha256(raw).hexdigest()
        with torch.device("meta"):
            layers = {i:Qwen3_5DecoderLayer(cfg,i).eval().requires_grad_(False) for i in (0,3)}
        for row in targets:
            target=row.key
            with TemporaryFile(dir=root) as file:
                reader.ranges(row.file,row.start,row.end,lock["files"][row.file]["bytes"],file)
                with mmap.mmap(file.fileno(),0,access=mmap.ACCESS_COPY) as mm:
                    p.need(sha256(mm).hexdigest()==row.src and row.dtype=="BF16" and row.dst==row.src,
                           "source SHA before use")
                    # mmap is copy-on-write and temporary; no retained raw data.
                    weight=torch.frombuffer(mm,dtype=torch.bfloat16).view(row.shape)
                    p.need(bool(torch.isfinite(weight).all()) and hashes(torch,weight)==row.dst,
                           "actual parameter bits")
                    layer=layers[int(row.block)]
                    path=row.key.split(".")[4:-1]
                    leaf=layer.get_submodule(".".join(path))
                    p.need(tuple(leaf.weight.shape)==row.shape and leaf.weight.is_meta and leaf.bias is None,
                           "official leaf geometry")
                    leaf.weight=torch.nn.Parameter(weight,requires_grad=False)
                    with torch.no_grad():
                        if path[-1]=="conv1d":
                            x=torch.arange(5,dtype=torch.float32).repeat(8192,1)[None].bfloat16() / 8
                            y=causal_conv1d_fn(x,leaf.weight.squeeze(1),None,activation=cfg.hidden_act)
                            kernel="pinned_transformers.causal_conv1d_fn"
                        else:
                            x=torch.arange(4*cfg.hidden_size,dtype=torch.int64)
                            x=((x%127)-63).view(1,4,cfg.hidden_size).bfloat16() / 128
                            y=leaf(x)
                            kernel="pinned_Qwen_leaf.torch.nn.Linear"
                    p.need(y.dtype==torch.bfloat16 and bool(torch.isfinite(y).all()) and y.abs().max() > 0
                           and hashes(torch,leaf.weight)==row.dst and leaf.weight.grad is None,
                           "nonfinite or mutation")
                    outcome["observations"].append(dict(key=row.key,input=hashes(torch,x),kernel=kernel,
                        shape_in=list(x.shape),shape_out=list(y.shape),output=hashes(torch,y),
                        device="cpu",dtype="bfloat16",source_file=row.file,offsets=[row.start,row.end],
                        source_sha256=row.src,deployed_sha256=hashes(torch,leaf.weight),finite=True,
                        weight_shape=list(row.shape),raw_bytes=row.nbytes,text_operator_only=True))
                    leaf.weight=torch.nn.Parameter(torch.empty(row.shape,device="meta"),requires_grad=False)
                    del weight
        outcome["status"]="REAL_OFFICIAL_TENSORS_LEAF_OPERATORS_ONLY"
    except (OSError,RuntimeError,ValueError,KeyError) as exc:
        msg = str(exc)
        if isinstance(exc,RangeError):
            outcome["reason"]=msg
        elif isinstance(exc,ValueError):
            outcome["reason"]=msg
        else:
            outcome["reason"]=type(exc).__name__
        outcome["first_unfinished"]=target
    outcome.update(network=reader.records, received_with_redirect_bodies=reader.received,
                   payload_reserved=reader.reserved,payload_limit=PROBE_CAP,
                   completed_real_tensors=len(outcome["observations"]),
                   completed_real_decoder_layers=0,actual_vocab_projection=False,
                   cpu_peak_rss_bytes=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss*1024)
    return outcome


if __name__=="__main__":
    if len(sys.argv)!=4:
        raise SystemExit("probe.py EXPLICIT_WORK_DIR PINNED_E1_DIR STREAM_RECEIPT_DIR")
    resource.setrlimit(resource.RLIMIT_CPU,(120,125))
    os.environ.update(TMPDIR=str(Path(sys.argv[1]).resolve()),
         TORCHINDUCTOR_CACHE_DIR=str(Path(sys.argv[1]).resolve()/".torch-cache"))
    r=compact(*map(lambda x:Path(x).resolve(),sys.argv[1:]))
    print(json.dumps(r,indent=2,allow_nan=False,sort_keys=True))
    sys.exit(0 if len(r["observations"])==len(MODELS) else 78)
