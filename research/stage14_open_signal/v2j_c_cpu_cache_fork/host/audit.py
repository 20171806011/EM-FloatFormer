"""No optimizer. One forward-only prefill shared across both questions; one gradient sentinel/page count."""
from pathlib import Path
import gc, hashlib, json, math, time
import torch
from packet import PAGES, MODES, WIDTH, signal, require, sha
from cache_audit import LIMITS, ABS_FLOOR, view, digest, isolated_clone, metric, compare_states

def frozen_hash(m):
    h=hashlib.sha256()
    for n,x in m.state_dict().items():
        h.update(f"{n}:{x.dtype}:{list(x.shape)}\0".encode())
        for part in x.detach().flatten().split(2**23):
            require(part.isfinite().all(),"nonfinite model state")
            h.update(memoryview(part.contiguous().view(torch.uint8).cpu().numpy()))
    return h.hexdigest()

def measured(fn,device):
    if device.type=="cuda":
        torch.cuda.synchronize()
        torch.cuda.reset_peak_memory_stats()
        start=torch.cuda.memory_allocated()
    t=time.perf_counter()
    value=fn()
    if device.type=="cuda":
        torch.cuda.synchronize()
    elapsed=time.perf_counter()-t
    data={"wall_s":elapsed,"GPU":None}
    if device.type=="cuda":
        free,total=torch.cuda.mem_get_info()
        data["GPU"]=dict(start_allocated=start,peak_allocated=torch.cuda.max_memory_allocated(),
                         peak_reserved=torch.cuda.max_memory_reserved(),
                         increment_peak_allocated=torch.cuda.max_memory_allocated()-start,
                         free_at_sync=free,total=total)
    return value,data

class Audit:
    def __init__(self,host,packet,prompts):
        self.m,self.p=host,packet
        self.d=next(host.parameters()).device
        self.c=host.config.text_config
        self.calls=0
        self.status={}
        require(not host.training and not packet.training and self.c.hidden_size==WIDTH,"model contract")
        require([k for k,v in packet.named_parameters() if v.requires_grad]==["W.weight"] and
                packet.W.weight.dtype==torch.float32 and packet.W.weight.shape==(WIDTH,17)
                and packet.W.bias is None,"FP32 W only")
        require(all(not v.requires_grad and v.grad is None and v.dtype==torch.bfloat16 and v.device==self.d
                    for v in host.parameters()),"frozen host BF16")
        require(len(prompts)==3 and prompts[0]!=prompts[1] and prompts[1]!=prompts[2],"prompts")
        self.q=[torch.tensor([p],device=self.d,dtype=torch.long) for p in prompts]
        require(all(1<q.shape[-1]<96 and 0<=q.min() and q.max()<self.c.vocab_size for q in self.q),"questions")

    def invoke(self,x,start=0,cache=None,*,use_cache=True):
        require((start==0)==(cache is None) and (cache is None or int(cache.get_seq_length())==start),
                "invalid cursor input")
        is_ids=x.ndim==2
        require(x.shape[0]==1 and ((is_ids and x.dtype==torch.long) or
                (not is_ids and x.ndim==3 and x.shape[2]==WIDTH and x.dtype==torch.bfloat16)),
                "input ABI")
        end=start+x.shape[1]
        require(0<end<=4096,"context")
        mask=torch.ones((1,end),dtype=torch.long,device=self.d)
        pos=torch.arange(start,end,device=self.d)[None]
        kwargs={"input_ids" if is_ids else "inputs_embeds":x}
        if cache is not None:
            kwargs["cache"]=cache
        self.calls+=1
        y=self.m(**kwargs,attention_mask=mask,position_ids=pos,use_cache=use_cache,logits_to_keep=1)
        require((y.cache is not None)==use_cache and y.logits.shape==(1,1,self.c.vocab_size)
                and y.logits.isfinite().all(), "cache/logit return")
        require(getattr(self.m.model,"rope_deltas",None) is None,"unexpected model-level RoPE state")
        if use_cache:
            require(int(y.cache.get_seq_length())==end,"cursor advancement")
        return y,mask,pos

    def record(self,out):
        y,mask,pos=out
        info=dict(cache=view(y.cache,self.c,mask.shape[1],self.d),
                  mask=sha(mask),positions=sha(pos),token=int(y.logits.argmax()),
                  logits=sha(y.logits),logits_dtype=str(y.logits.dtype))
        return dict(**info,sha256=digest(info))

    def embeds(self,packet,ids):
        return torch.cat((packet,self.m.get_input_embeddings()(ids)),dim=1)

    @torch.no_grad()
    def trace(self,ids,prefix=None,steps=2):
        x=ids if prefix is None else self.embeds(prefix,ids)
        rows=[]
        past=None
        n=0
        for _ in range(steps):
            out=self.invoke(x,n,past)
            rows.append(dict(input=sha(x),**self.record(out)))
            past=out[0].cache
            n+=x.shape[1]
            x=out[0].logits.argmax(-1)
        return rows

    @torch.no_grad()
    def bypass(self):
        ids=self.q[0]
        start=self.p.calls
        ref=self.trace(ids,steps=4)
        dark=torch.full((1,8192),complex(float("nan"),float("inf")),dtype=torch.complex64,device=self.d)
        zero=torch.zeros_like(dark,dtype=torch.bool)
        body={}
        for name,args in (("absent",(None,)),("all_dark",(dark,zero))):
            prefix=self.p(*args)
            require(prefix is None and self.p.calls==start,"bypass inserted slots or reached encoder")
            r=self.trace(ids,prefix,4)
            require(ref==r,"raw/absent/dark nonidentical")
            body[name]=dict(bytes_identical=True,inserted_slots=0,encoder_calls=0,steps=[x["sha256"] for x in r])
        return dict(plain=ref,**body)

    @torch.no_grad()
    def controls(self):
        out={}
        ids=self.q[0]
        # one minimal engineering pair per arm, not the old 16-pair screening suite
        for mode in MODES:
            n=self.p.calls
            a=signal().to(self.d)
            b=signal(1,2 if mode=="metadata_only" else 1).to(self.d)
            require(not torch.equal(a,b),"negative twins identical at source")
            p,q=[self.p(x,mode=mode) for x in (a,b)]
            require(torch.equal(p,q) and sha(p)==sha(q) and n==self.p.calls,"cut not closed: "+mode)
            if mode!="sham":
                require(p[:,:64 if mode=="power_only" else 88].contiguous().view(torch.uint8).count_nonzero()==0
                        and p[:,92:].contiguous().view(torch.uint8).count_nonzero()==0,"cut contains blocked rows")
            t,u=self.trace(ids,p),self.trace(ids,q)
            require(t==u,"negative control trace: "+mode)
            out[mode]=dict(encoder_calls=0,packet_sha256=[sha(p),sha(q)],source_sha256=[sha(a),sha(b)],
                           logit_cache_mask_position_bytes_identical=True,trace=t)
        # Positive sensitivity witness is not task accuracy.
        positive=[self.p(signal(1,k).to(self.d)) for k in (0,1)]
        require(sha(positive[0])!=sha(positive[1]),"uninformative full packet")
        traces=[self.trace(ids,p,1)[0] for p in positive]
        require(traces[0]["cache"]["sha256"]!=traces[1]["cache"]["sha256"],"host ignored signal")
        out["full"]=dict(packet_sha256=[sha(t) for t in positive],
            logit_sha256=[t["logits"] for t in traces],cache_sha256=[t["cache"]["sha256"] for t in traces])
        return out

    @torch.no_grad()
    def recompute(self,prefix,suffix,inc):
        ref=self.invoke(self.embeds(prefix,suffix))
        y=inc[0]
        logits=metric(ref[0].logits,y.logits,"logits")
        states=compare_states(ref[0].cache,y.cache,self.c,prefix.shape[1]+suffix.shape[1],self.d)
        require(torch.equal(ref[1],inc[1]) and torch.equal(ref[2][:,-inc[2].shape[1]:],inc[2]),
                "recomputation masks or positions")
        # Second independent oracle does not even instantiate a DynamicCache.
        nc=self.invoke(self.embeds(prefix,suffix),use_cache=False)
        no_cache=metric(nc[0].logits,y.logits,"logits")
        return dict(full_replay=logits,no_cache_replay=no_cache,states=states,
                    passed=logits["passed"] and states["passed"] and no_cache["passed"])

    @torch.no_grad()
    def branch(self,prefix,root,question,reference):
        n=prefix.shape[1]
        copy,clonecost=measured(lambda:isolated_clone(root,self.c,n,self.d),self.d)
        qout,qcost=measured(lambda:self.invoke(question,n,copy),self.d)
        qlog=self.record(qout)
        qref=self.recompute(prefix,question,qout) if reference else None
        token=qout[0].logits.argmax(-1)
        step,scost=measured(lambda:self.invoke(token,n+question.shape[1],qout[0].cache),self.d)
        slog=self.record(step)
        sref=self.recompute(prefix,torch.cat([question,token],1),step) if reference else None
        return dict(question=qlog,decode=slog,recomputed=[qref,sref] if reference else None,
                    costs=dict(clone_including_audit=clonecost,question=qcost,decode=scost),
                    passed=(qref["passed"] and sref["passed"]) if reference else None)

    @torch.no_grad()
    def ebq(self,prefix):
        base,cost=measured(lambda:self.invoke(prefix),self.d)
        root=base[0].cache
        initial=self.record(base)
        n=prefix.shape[1]
        paths={}
        for i in (1,2,2,1):
            if i in paths and i==2:
                # A different text-only request must not contaminate the next cloned root.
                self.trace(self.q[0],None,2)
            branch=self.branch(prefix,root,self.q[i],i not in paths)
            require(self.record(base)==initial,"sealed root mutated")
            if i in paths:
                require(all(branch[k]==paths[i][k] for k in ("question","decode")),"question-order leakage")
                paths[i]["reverse_order_equal"]=True
            else:
                paths[i]=branch
        require(paths[1]["question"]["logits"]!=paths[2]["question"]["logits"],"questions not distinct")
        require(n==initial["cache"]["cursor"],"root length")
        return dict(root=initial,prefill=cost,paths=paths,order=[1,2,2,1],interleaved_plain=True,
                    root_prefill_count=1,passed=all(b["passed"] for b in paths.values()))

    def backward(self,prefix):
        self.p.zero_grad(set_to_none=True)
        y=self.invoke(self.embeds(prefix,self.q[1]),use_cache=False)[0]
        loss=y.logits.float().square().mean()
        loss.backward()
        g=self.p.W.weight.grad
        require(g is not None and g.shape==(WIDTH,17) and g.dtype==torch.float32 and
                g.isfinite().all() and 0<float(g.norm())<float("inf"), "W gradient")
        require(all(v.grad is None for v in self.m.parameters()) and
                all(v.grad is None for name,v in self.p.named_parameters() if name!="W.weight"),"base gradient")
        data=dict(loss=float(loss.detach()),grad_norm=float(g.norm()),grad_sha256=sha(g),
                  grad_nonzero=int(g.count_nonzero()),params=g.numel(),optimizer_steps=0,
                  host_grads=0,non_W_packet_grads=0,cache=False)
        self.p.zero_grad(set_to_none=True)
        return data

    def page(self,count):
        gc.collect()
        x=signal(count).to(self.d)
        before=self.p.calls
        prefix,encode=measured(lambda:self.p(x),self.d)
        require(prefix.requires_grad and prefix.shape==(1,count*116,WIDTH),"live prefix ABI")
        before_hash=sha(prefix)
        ebq=self.ebq(prefix.detach())
        grad,bwd=measured(lambda:self.backward(prefix),self.d)
        require(self.p.calls==before+1 and sha(prefix)==before_hash,"reencoded or mutated packet")
        return dict(pages=count,slots=count*116,encode_once=True,encode=encode,packet_sha256=before_hash,
                    ebq=ebq,backward_cost=bwd,backward=grad,passed=ebq["passed"])

    def run(self,save):
        before=[frozen_hash(obj) for obj in (self.m,self.p)]
        s=self.status
        s.update(host_and_packet_before=before,limits=LIMITS,abs_floor=ABS_FLOOR,prompts=[q.tolist()[0] for q in self.q],
                 origin=self.p.origin,orth=self.p.orth,variant="v2f_ext_c_g025",profiles=[])
        s["clean"]=self.bypass()
        save(s)
        s["controls"]=self.controls()
        save(s)
        for pages in PAGES:
            s["profiles"].append(self.page(pages))
            save(s)
        after=[frozen_hash(obj) for obj in (self.m,self.p)]
        require(before==after,"model state changed")
        s.update(host_and_packet_after=after,forward_calls=self.calls,exact_path_passed=True,
                 cross_partition_passed=all(z["passed"] for z in s["profiles"]))
        return s

