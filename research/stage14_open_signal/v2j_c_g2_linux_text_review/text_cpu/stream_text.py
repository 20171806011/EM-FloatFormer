"""Bounded authentic CPU probe. Full mode runs exact top-level forward with streamed text.

There is no GPU, remote job, training, MTP, or claim of loading 723 parameters.
The optional full diagnostic deliberately differs from full model staging: only
text layer weights are resident on demand; all visual parameters stay meta.
"""
from contextlib import contextmanager
from hashlib import sha256
import json
import mmap
import os
from pathlib import Path
from tempfile import TemporaryFile
import resource
import signal
import sys
import time

import plan as p
from ranges import RangeError,Reader
from probe import hashes,setup

KINDS=("block0","full")
FULL_SCOPE="AUTHENTIC_4B_TEXT_FORWARD_STREAMING_CPU_ONLY"
PART_SCOPE="AUTHENTIC_4B_DECODER_BLOCK_CPU_ONLY"
# Do not treat this public candidate as a live fetch gate. A separate review may
# bind a fresh, authenticated representative transcript and the current budget.
REVIEWED_BLOCK_RECEIPT_SHA = None
REVIEWED_FULL_RECEIPT_SHA = None


def log(file,obj):
    data=p.canonical(obj)+b"\n"
    with file.open("ab") as h:
        h.write(data);h.flush();os.fsync(h.fileno())


def eligible(path,lock,groups,mode,receipt):
    n=sum(t.nbytes for t in groups["0"].values())
    mapped=p.GROUP_BYTES_MAX if mode=="full" else n
    need = p.need
    need(p.mem()>=p.MIN_MEM and p.free(path)>=p.DISK_RESERVE+mapped,"physical preflight gate")
    need(receipt is not None and receipt.is_file() and not receipt.is_symlink() and receipt.stat().st_size<100000,
         "measured bandwidth receipt required")
    receipt_raw=receipt.read_bytes()
    approved=REVIEWED_FULL_RECEIPT_SHA if mode=="full" else REVIEWED_BLOCK_RECEIPT_SHA
    need(approved is not None and sha256(receipt_raw).hexdigest()==approved,
         "no sealed representative throughput and resource review for this scope")
    r=p.unpack(receipt_raw)
    need(r["revision"]==p.REV and r["device"]=="cpu" and
         any(u["body_verified_to_transport"] for u in r["network"]),"missing genuine probe routes")
    if mode=="block0":
        need(len(r["observations"])>=2,"two independent actual leaf routes required")
    # For starting 8.4GB we require separately measured representative multibyte
    # throughput or the completed own bounded block with 3 exact official ranges.
    if mode=="full":
        o=r.get("complete_decoder_probe")
        need(type(o) is dict and o.get("completed_layers")==[0] and o.get("received_source_bytes")==n
             and o.get("source_routes")==14 and o.get("finite") is True and
             type(o.get("network_seconds")) is float and 0<o["network_seconds"]<=45.0,
             "no representative 226MB measured throughput for full plan")
    return n,mapped


class Material:
    def __init__(self,work,lock,reader,ledger):
        self.work,self.lock,self.reader,self.ledger=work,lock,reader,ledger
        self.used=[]
        self.rows={}
        self.source_bytes=0
        self.active=None

    def observe(self,tag):
        p.need(p.mem()>=p.MIN_DURING_MEM and p.free(self.work)>=p.DISK_RESERVE and
               resource.getrusage(resource.RUSAGE_SELF).ru_maxrss*1024<=p.RSS_LIMIT,
               "live CPU RAM/disk reserve")
        self.active=tag

    @contextmanager
    def group(self,name,rows,torch,rt):
        self.observe(name)
        p.need(all(k not in self.rows for k in rows),"unexpected duplicate material route")
        with TemporaryFile(dir=self.work) as disk:
            index={}
            for shard,a,b in p.merged(rows):
                self.observe(name)
                offset=disk.tell()
                self.reader.ranges(shard,a,b,self.lock["files"][shard]["bytes"],disk)
                index[shard,a,b]=offset
            with mmap.mmap(disk.fileno(),0,access=mmap.ACCESS_COPY) as mm:
                tensors,signatures={},{}
                for key,t in sorted(rows.items()):
                    start,end=t.start,t.end
                    self.active=key
                    pieces=[]
                    for (shard,a,b),off in index.items():
                        lo=max(start,a);hi=min(end,b)
                        if shard==t.file and lo<hi:
                            pieces.append((lo,hi,off+lo-a))
                    pieces.sort()
                    p.need(pieces and pieces[0][0]==start and pieces[-1][1]==end,
                           "per-tensor range coverage")
                    cursor=start
                    base=pieces[0][2]
                    for lo,hi,offset in pieces:
                        p.need(lo==cursor and offset==base+lo-start,"no gap or reordered bytes")
                        cursor=hi
                    region=memoryview(mm)[base:base+t.nbytes]
                    p.need(sha256(region).hexdigest()==t.src,"authentic whole-tensor SHA")
                    source=torch.frombuffer(region,dtype=torch.bfloat16 if t.dtype=="BF16" else torch.float32)
                    if t.dtype=="F32":
                        actual=source.bfloat16()
                        p.need(bytes(actual.view(torch.uint8).numpy())==rt.expected_bytes(bytes(region),"F32"),
                               "CPU cast differs from independent little-endian nearest-even")
                    else:
                        actual=source
                    actual=actual.reshape(t.shape)
                    # In bounded chunks, avoid allocating a single full-size mask for the embedding.
                    p.need(all(bool(block.isfinite().all()) for block in actual.view(-1).split(1<<20)) and
                           hashes(torch,actual)==t.dst,"actual CPU BF16 load bits")
                    tensors[key] = actual
                    signatures[key] = dict(file=t.file,offsets=[start,end],source_sha256=t.src,
                             runtime_bf16_sha256=t.dst,dtype=t.dtype,shape=t.shape,bytes=t.nbytes)
                    del actual,source,region
                self.source_bytes+=sum(t.nbytes for t in rows.values())
                self.rows.update(signatures)
                self.active=name
                try:
                    yield tensors
                finally:
                    tensors.clear()
        if name != "tied":
            self.observe(name)

    def consume(self,name,rows,outputs):
        self.used.append(name)
        log(self.ledger,dict(kind="consumed",unit=name,weights={k:self.rows[k] for k in sorted(rows)},
                             **outputs))


def meta_host(cfg,torch):
    from transformers import Qwen3_5Config, Qwen3_5ForConditionalGeneration
    from transformers.models.qwen3_5.modeling_qwen3_5 import Qwen3_5TextRotaryEmbedding
    shape=Qwen3_5Config.from_dict(cfg)
    shape._attn_implementation="sdpa"
    with torch.device("meta"):
        host=Qwen3_5ForConditionalGeneration(shape).eval().requires_grad_(False)
    lang=host.model.language_model
    lang.rotary_emb=Qwen3_5TextRotaryEmbedding(shape.text_config).eval()
    return host,lang


def bind(module,prefix,rows,torch):
    p.need(not module.training,"loaded block training")
    inputs={k.removeprefix(prefix):v for k,v in rows.items()}
    ghosts=module.state_dict()
    p.need(set(inputs)==set(ghosts) and all(t.is_meta for t in ghosts.values()),"actual module key coverage")
    matched=module.load_state_dict(inputs,strict=True,assign=True)
    p.need(not matched.missing_keys and not matched.unexpected_keys,"actual load keys differ")
    p.need(all(t.device.type=="cpu" and t.dtype==torch.bfloat16 and not t.requires_grad and t.grad is None
               for t in module.parameters()),"block CPU/BF16/freeze")
    return ghosts


def check_unchanged(module,prefix,dict_rows,torch):
    for k,t in module.named_parameters():
        p.need(hashes(torch,t)==dict_rows[prefix+k]["runtime_bf16_sha256"],"loaded CPU bytes mutated")


def frame(torch,x,shape):
    p.need(type(x) is torch.Tensor and list(x.shape)==list(shape) and x.dtype==torch.bfloat16 and
           x.device.type=="cpu" and not x.requires_grad and bool(x.isfinite().all()),"observed BF16 activation")
    return dict(shape=list(x.shape),dtype="bfloat16",finite=True,sha256=hashes(torch,x))


def run_block0(host,lang,torch,rt,mat,groups):
    from transformers.masking_utils import create_recurrent_attention_mask
    path="model.language_model.layers.0."
    layer=lang.layers[0]
    seq=torch.arange(4*2560,dtype=torch.int64)
    x=((seq%127)-63).reshape(1,4,2560).bfloat16()/128
    pos=torch.arange(4,dtype=torch.long)[None]
    mask=torch.ones_like(pos)
    ropes=lang.rotary_emb(x,pos.view(1,1,4).expand(3,-1,-1))
    active_mask=create_recurrent_attention_mask(config=lang.config,inputs_embeds=x,
                                                attention_mask=mask,cache=None,position_ids=pos)
    with mat.group("0",groups["0"],torch,rt) as tensors:
        meta=bind(layer,path,tensors,torch)
        try:
            y=layer(x,position_embeddings=ropes,attention_mask=active_mask,position_ids=pos,
                    cache=None,use_cache=False)
            measured=frame(torch,y,(1,4,2560))
            check_unchanged(layer,path,mat.rows,torch)
            mat.consume("0",tensors,dict(input=frame(torch,x,(1,4,2560)),output=measured))
        finally:
            layer.load_state_dict(meta,strict=True,assign=True)
    return dict(completed_layers=[0],source_routes=len(mat.rows),received_source_bytes=mat.source_bytes,
                finite=True,activation=measured,
                network_seconds=float(sum(a["elapsed"] for a in mat.reader.records if a["file"]!="config.json")))


def run_full(host,lang,torch,rt,mat,groups):
    rt.ordinary_forward(host)
    p.need(len(list(host.named_parameters()))==723 and len(list(host.named_parameters(remove_duplicate=False)))==724
           and host.get_input_embeddings().weight is host.get_output_embeddings().weight, "initial meta geometry/tie")
    hooks=[]
    cursor = []
    active=[]
    counts={"embed":0,"head":0,"visual":0}
    observed={}

    def vision(*unused):
        counts["visual"]+=1
        raise ValueError("visual/MTP-independent text received vision")

    def mark(name):
        def record(module,args,out):
            counts[name]+=1
            observed[name]=frame(torch,out,(1,4,2560) if name=="embed" else (1,1,248320))
            if name=="head":
                observed["head_input"]=frame(torch,args[0],(1,1,2560))
        return record

    def attach(unit,module,prefix):
        def before(m,inputs):
            expected=str(len(cursor)) if len(cursor)<32 else "norm"
            p.need(unit==expected and not active,"actual decoder order changed")
            context=mat.group(unit,groups[unit],torch,rt)
            rows=context.__enter__()
            try:
                restoration=bind(m,prefix,rows,torch)
            except BaseException:
                context.__exit__(*sys.exc_info())
                raise
            active.append((context,rows,restoration,m))
        def after(m,inputs,output):
            context,rows,restoration,seen=active.pop()
            try:
                p.need(m is seen and bool(inputs),"unexpected decoder callback")
                x=frame(torch,inputs[0],(1,4,2560))
                y=frame(torch,output,(1,4,2560))
                check_unchanged(m,prefix,mat.rows,torch)
                detail = dict(input=x,output=y)
                if unit=="0":
                    p.need(observed["embed"]==x,"actual word-embedding to layer-0 link")
                if unit=="norm":
                    observed["normalized_last"]=frame(torch,output[:,-1:,:],(1,1,2560))
                    detail["last"]=observed["normalized_last"]
                mat.consume(unit,rows,detail)
                cursor.append(unit)
            finally:
                m.load_state_dict(restoration,strict=True,assign=True)
                context.__exit__(None,None,None)
        hooks.extend((module.register_forward_pre_hook(before),module.register_forward_hook(after)))

    for i,module in enumerate(lang.layers):
        attach(str(i),module,f"model.language_model.layers.{i}.")
    attach("norm",lang.norm,"model.language_model.norm.")
    hooks.extend((host.model.visual.register_forward_pre_hook(vision),
                  lang.embed_tokens.register_forward_hook(mark("embed")),
                  host.lm_head.register_forward_hook(mark("head"))))

    try:
        with mat.group("tied",groups["tied"],torch,rt) as tensors:
            original = lang.embed_tokens.weight
            weight = torch.nn.Parameter(tensors[p.TIE],requires_grad=False)
            lang.embed_tokens.weight = host.lm_head.weight = weight
            del weight
            try:
                p.need(host.get_input_embeddings().weight is host.get_output_embeddings().weight
                       and tuple(host.lm_head.weight.shape)==(248320,2560),"object tied at actual execution")
                ids = torch.tensor([p.PROMPT],dtype=torch.long)
                mask = torch.ones_like(ids)
                pos = torch.arange(ids.shape[-1],dtype=torch.long)[None]
                out = host(input_ids=ids,attention_mask=mask,position_ids=pos,use_cache=False,logits_to_keep=1)
                result = frame(torch,out.logits,(1,1,248320))
                p.need(out.cache is None and getattr(out,"image_outputs",None) is None and
                       getattr(out,"video_outputs",None) is None and host.model.rope_deltas is None and
                       counts=={"embed":1,"head":1,"visual":0} and
                       cursor==[str(i) for i in range(32)]+["norm"] and
                       hashes(torch,host.lm_head.weight)==mat.rows[p.TIE]["runtime_bf16_sha256"] and
                       host.get_input_embeddings().weight is host.get_output_embeddings().weight and
                       all(t.is_meta for t in host.model.visual.parameters()),"true text-only topology or drift")
                p.need(observed["head"]==result and observed["head_input"]==observed["normalized_last"],
                       "actual output head link")
                mat.consume("tied",tensors,dict(tie_object=True,embedding_calls=1,head_calls=1,
                      prompt_ids=list(p.PROMPT),embedding=observed["embed"],head_input=observed["head_input"],
                      output=result))
                choices=out.logits[0,0].float().topk(2).indices.tolist()
            finally:
                lang.embed_tokens.weight=host.lm_head.weight=original
                while active:
                    context,_,old,m=active.pop()
                    m.load_state_dict(old,strict=True,assign=True)
                    context.__exit__(None,None,None)
        p.need(len(mat.rows)==426 and mat.source_bytes==8411510272,"actual source coverage")
    finally:
        for h in hooks:
            h.remove()
    return dict(logits=result,token_ids_top2=choices,prompt_ids=list(p.PROMPT),
                completed_layers=list(range(32)),text_parameter_slots=426,head_tied_object=True,
                vision_calls=0,no_cache=True,real_text_model_forward=True)


def run(path,e1,stream,mode,qualification):
    p.need(mode in KINDS and path.is_dir() and not path.is_symlink(),"explicit isolated work dir")
    lock,g,rows,counts=p.inventory(e1,stream)
    block,mapped=eligible(path,lock,g,mode,qualification)
    config=lock["files"]["config.json"]
    net_limit=(sum(t.nbytes for t in rows.values()) if mode=="full" else block)+config["bytes"]
    reader=Reader(path,net_limit)
    attempts=path/f"{mode}.chain.jsonl"
    p.need(not attempts.exists(),"preserve prior attempts; no rerun into same output")
    attempts.touch(exist_ok=False)
    mat=Material(path,lock,reader,attempts)
    summary=dict(status="INCOMPLETE_STOP",device="cpu",stage_C="NOT_EVALUATED",loaded_723=False,
                 real_4b_text_forward=False,real_vision_weights=0,real_mtp_weights=0,
                 optimizer_steps=0,revision=p.REV,planned_network_cap_bytes=net_limit,
                 main_scope="not equivalent to full checkpoint runtime/accelerator acceptance")
    try:
        _,software=setup(e1)
        import e1_runtime as rt
        import torch
        summary["software"]=software
        summary["torch_num_threads"]=torch.get_num_threads()
        mat.active="official_config"
        raw=reader.config(config)
        cfg=p.unpack(raw)
        host,lang=meta_host(cfg,torch)
        p.need(cfg["text_config"]["num_hidden_layers"]==32 and cfg["text_config"]["vocab_size"]==248320 and
               set(rt.v.shape_contract(cfg))-set(rt.v.candidate())==
               {k for k,_ in host.named_parameters()} and set(rows)<=set(rt.v.shape_contract(cfg)),
               "published config/meta geometry")
        with torch.no_grad():
            if mode=="block0":
                summary.update(status=PART_SCOPE,complete_decoder_probe=run_block0(host,lang,torch,rt,mat,g))
            else:
                result=run_full(host,lang,torch,rt,mat,g)
                summary.update(status=FULL_SCOPE,real_4b_text_forward=True,full_text=result)
    except (RuntimeError,ValueError,KeyError,OSError,BufferError) as err:
        summary.update(reason=str(err) if isinstance(err,(RangeError,ValueError)) else type(err).__name__,
                       first_unfinished=mat.active)
    summary.update(network=reader.records,received_with_redirect_bodies=reader.received,
                   issued_payload_reservation=reader.reserved,actual_verified_source_bytes=mat.source_bytes,
                   actual_verified_source_keys=len(mat.rows),observed_consumption_units=mat.used,
                   max_rss_bytes=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss*1024,
                   monotonic_elapsed_s=time.monotonic()-reader.start)
    log(attempts,dict(kind="final",**summary))
    return summary


if __name__=="__main__":
    if len(sys.argv)!=6 or sys.argv[4] not in KINDS:
        raise SystemExit("stream_text.py WORK_DIR PINNED_E1 STREAM_DIR block0|full PRIOR_MEASUREMENT_JSON")
    resource.setrlimit(resource.RLIMIT_CPU,(p.BUDGET_CPU_SECONDS,p.BUDGET_CPU_SECONDS+5))
    signal.signal(signal.SIGXCPU,lambda *_:(_ for _ in ()).throw(RuntimeError("CPU time cap")))
    signal.signal(signal.SIGALRM,lambda *_:(_ for _ in ()).throw(RuntimeError("wall clock cap")))
    signal.alarm(p.BUDGET_WALL_SECONDS)
    work=Path(sys.argv[1]).resolve()
    os.environ.update(TMPDIR=str(work),TORCHINDUCTOR_CACHE_DIR=str(work/".torch-cache"))
    try:
        out=run(work,Path(sys.argv[2]).resolve(),Path(sys.argv[3]).resolve(),sys.argv[4],Path(sys.argv[5]).resolve())
    except (OSError,ValueError) as exc:
        out=dict(status="PREFLIGHT_STOP",reason=str(exc),device="cpu",revision=p.REV,
                 stage_C="NOT_EVALUATED",actual_verified_source_keys=0,real_4b_text_forward=False,loaded_723=False)
    print(json.dumps(out,indent=2,allow_nan=False,sort_keys=True))
    sys.exit(0 if out["status"] in (FULL_SCOPE,PART_SCOPE) else 78)
