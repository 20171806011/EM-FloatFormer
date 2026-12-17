"""Non-allocating two-query audit component for the pinned v2j C contract.

No API, provider, model loader, execution admission, fitting or optimizer.
Keep receipts in-process until reviewed; only the tiny fixture is public.
"""
import copy
import gc
import time
from contextlib import contextmanager
import torch
from audit import Audit, measured, frozen_hash
from packet import signal, require, sha
from cache_audit import view, digest, metric
from strict_schema import inspect_cache


def disjoint(states, cfg, device):
    """Distinct objects, cross-layer storage, and no orphan fields, not just K/V."""
    objects, spans, live_bytes = set(), [], 0
    def remember(obj):
        require(id(obj) not in objects, "shared mutable object")
        objects.add(id(obj))
    for cache, n in states:
        vals=inspect_cache(cache, cfg, n, device)
        remember(cache)
        remember(cache.layers)
        for layer in cache.layers:
            remember(layer)
            for field in vars(layer).values():
                if isinstance(field, (list, dict)):
                    remember(field)
        for t in vals.values():
            remember(t)
            st=t.untyped_storage()
            start=st.data_ptr()
            size=st.nbytes()
            require(start>0 and size>=t.numel()*t.element_size(),"storage size or address")
            spans.append((start,start+size))
            live_bytes+=size
    spans.sort()
    require(all(a[1]<=b[0] for a,b in zip(spans,spans[1:])), "intersecting storage")
    return live_bytes


def first_byte(ref,inc):
    a=ref.detach().contiguous().view(torch.uint8).flatten()
    b=inc.detach().contiguous().view(torch.uint8).flatten()
    require(a.shape==b.shape,"shape mismatch")
    diff=a!=b
    return int(diff.to(torch.uint8).argmax().item()) if bool(diff.any()) else None


def difference(a,b,kind):
    stat=metric(a,b,kind)
    # Expose legacy diagnostics; engineering observations are not a stage decision.
    stat["legacy_alarm"]=not stat.pop("passed")
    stat["first_byte_zero_based"]=first_byte(a,b)
    if kind=="logits":
        stat["reference_tied"]=stat["margin"]==0
        vals=b.flatten().float().topk(2).values
        stat["tested_tied"]=bool(vals[0]==vals[1])
    return stat


class Paired(Audit):
    """Batch 1. Caller is trusted to supply previously verified frozen host and packet."""
    def __init__(self,host,packet,prompts,forced):
        super().__init__(host,packet,prompts)
        require(len(set(tuple(q) for q in prompts))==3,"distinct prompts")
        require(self.c.num_hidden_layers==32 and self.c._attn_implementation=="sdpa",
                "32-layer SDPA path only")
        require(len(forced)==2 and all(type(x) is int and 0<=x<self.c.vocab_size for x in forced),
                "two forced ids")
        self.forced=tuple(forced)
        self.held=[]
        self.checked=0
        self.peak_live=0
        self.boundaries=0
        self.timings=[]
        self.stage="controls"

    def sync(self):
        if self.d.type=="cuda":
            torch.cuda.synchronize(self.d)

    def state(self,cache,n):
        inspect_cache(cache,self.c,n,self.d)
        # The old view additionally checks all known finite values, flags and dtypes.
        return view(cache,self.c,n,self.d)

    def guard(self,extra=()):
        self.sync()
        live=[(c,n) for c,n,_ in self.held]+list(extra)
        size=disjoint(live,self.c,self.d)
        self.peak_live=max(self.peak_live,size)
        for c,n,expected in self.held:
            require(self.state(c,n)["sha256"]==expected,"inactive state changed")
            self.checked+=1
        self.boundaries+=1

    @contextmanager
    def holding(self,*pairs):
        base=len(self.held)
        try:
            for c,n in pairs:
                self.held.append((c,n,self.state(c,n)["sha256"]))
            self.guard()
            yield
            self.guard()
        finally:
            del self.held[base:]

    def clone(self,c,n):
        self.guard([(c,n)])
        before=self.state(c,n)
        child,cost=measured(lambda:copy.deepcopy(c),self.d)
        self.timings.append(dict(path=self.stage,operation="clone",**cost))
        self.guard([(c,n),(child,n)])
        require(self.state(c,n)==before==self.state(child,n),"copy changed state")
        return child

    def invoke(self,x,start=0,cache=None,*,use_cache=True):
        self.guard([] if cache is None else [(cache,start)])
        before=sha(x)
        if self.stage=="W": # outer meter covers forward+backward without nested CUDA resets
            out=super().invoke(x,start,cache,use_cache=use_cache)
            cost={"outer_backward_measurement":True}
        else:
            out,cost=measured(lambda:super(Paired,self).invoke(x,start,cache,use_cache=use_cache),self.d)
        end=start+x.shape[1]
        y,mask,pos=out
        require(sha(x)==before and torch.equal(mask,torch.ones_like(mask))
                and torch.equal(pos,torch.arange(start,end,device=self.d)[None]),"mutated input/clock")
        require(getattr(y,"rope_deltas",None) is None,"untracked RoPE state")
        if use_cache:
            require(cache is None or y.cache is cache,"replaced dynamic cache")
            self.guard([(y.cache,end)])
            self.state(y.cache,end)
        else:
            self.guard()
        self.timings.append(dict(path=self.stage,operation="forward",start=start,end=end,cache=use_cache,**cost))
        return out

    def numerical(self,prefix,ids,step):
        n=prefix.shape[1]+ids.shape[1]
        with self.holding((step[0].cache,n)):
            joined=self.embeds(prefix,ids)
            single=self.invoke(joined)
            with self.holding((single[0].cache,n)):
                nc=self.invoke(joined,use_cache=False)
            require(torch.equal(single[1],step[1]) and torch.equal(nc[1],step[1])
                    and torch.equal(single[2][:,-step[2].shape[1]:],step[2])
                    and torch.equal(single[2],nc[2]),"N context differs")
            a=inspect_cache(single[0].cache,self.c,n,self.d)
            b=inspect_cache(step[0].cache,self.c,n,self.d)
            rows={k:difference(a[k],b[k],"state") for k in a}
            return dict(end=n,whole=difference(single[0].logits,step[0].logits,"logits"),
                        uncached=difference(nc[0].logits,step[0].logits,"logits"),
                        states=rows,first_different_slot=next((k for k,v in rows.items()
                                                          if v["first_byte_zero_based"] is not None),None))

    def path(self,prefix,c,q,compare=None,cross=False):
        ids=self.q[q]
        state=self.invoke(ids,prefix.shape[1],c)
        record=[self.record(state)]
        def same():
            if compare is not None:
                require(record[-1]==compare[len(record)-1],"same-chunk branch mismatch: "+self.stage)
        same()
        errors=[]
        if cross:
            errors.append(self.numerical(prefix,ids,state))
            # The root of both trajectories is the very same question.
            self.free_N[q]={"split":[record[0]["token"]],"joint":[errors[0]["whole"]["reference_token"]],
                            "no_cache":[errors[0]["uncached"]["reference_token"]]}
        n=state[1].shape[-1]
        free=self.clone(state[0].cache,n)
        tok=state[0].logits.argmax(-1)
        with self.holding((free,n)):
            for t in self.forced:
                x=torch.tensor([[t]],device=self.d)
                ids=torch.cat((ids,x),1)
                state=self.invoke(x,state[1].shape[-1],state[0].cache)
                record.append(self.record(state))
                same()
                if cross:errors.append(self.numerical(prefix,ids,state))
        with self.holding((state[0].cache,n+2)):
            grown=self.q[q]
            for j in range(2):
                nxt=self.invoke(tok,n+j,free)
                record.append(self.record(nxt))
                same()
                if cross:
                    row=self.free_N[q]
                    grown=torch.cat([grown,tok],dim=1)
                    if row["joint"]==row["split"]==row["no_cache"]:
                        vals=self.numerical(prefix,grown,nxt)
                        row["joint"].append(vals["whole"]["reference_token"])
                        row["no_cache"].append(vals["uncached"]["reference_token"])
                    row["split"].append(record[-1]["token"])
                tok=nxt[0].logits.argmax(-1)
        # Retain both terminal children for later sibling checks.
        return record,errors,[(state[0].cache,n+2),(free,n+2)]

    @torch.no_grad()
    def ebq(self,prefix):
        self.checked=self.peak_live=self.boundaries=0
        self.timings=[]
        roots=[]
        def empty(name):
            self.stage=name
            o=self.invoke(prefix)
            row=self.record(o)
            require(not roots or row==roots[0],"prefill mismatch")
            roots.append(row)
            return o[0].cache
        n=prefix.shape[1]
        ref={}
        observations={}
        self.free_N={}
        logs={}
        for q in (1,2):
            c=empty(f"R{q}")
            ref[q],_,_=self.path(prefix,c,q)
            c=empty(f"Rprime{q}")
            trace,_,_=self.path(prefix,c,q,ref[q])
            logs[self.stage]=digest(trace)
        for q in (1,2):
            c=empty(f"S{q}")
            child=self.clone(c,n)
            with self.holding((c,n)):
                trace,_,_=self.path(prefix,child,q,ref[q])
                logs[self.stage]=digest(trace)
        for name,order in (("AB",(1,2)),("BA",(2,1)),("ATB",(1,2))):
            root=empty(name)
            with self.holding((root,n)):
                children=[]
                def make():
                    new,cost=measured(lambda:copy.deepcopy(root),self.d)
                    self.timings.append(dict(path=self.stage,operation="clone",**cost))
                    extra=[(x,n) for x in children]+[(new,n)]
                    self.guard(extra)
                    require(all(self.state(t,n)==roots[0]["cache"] for t,_ in extra),"root clone mismatch")
                    children.append(new)
                make()
                make()
                a,b=order
                self.stage=name+"."+str(a)
                with self.holding((children[1],n)):
                    trace,_,done=self.path(prefix,children[0],a,ref[a])
                    logs[self.stage]=digest(trace)
                with self.holding(*done,(children[1],n)):
                    if name=="ATB":
                        self.stage="ATB.T"
                        logs["ATB.T"]=digest(self.trace(self.q[0],steps=2))
                self.stage=name+"."+str(b)
                with self.holding(*done):
                    trace,_,_=self.path(prefix,children[1],b,ref[b])
                    logs[self.stage]=digest(trace)
                del done,children
        for q in (1,2):
            c=empty(f"N{q}")
            trace,observations[q],_=self.path(prefix,c,q,ref[q],True)
            logs[self.stage]=digest(trace)
        require(ref[1][0]["logits"]!=ref[2][0]["logits"],"identical question outputs")
        require(len(roots)==11 and not self.held,"schedule incomplete")
        for row in self.free_N.values():
            row["first_argmax_difference"]=next((i for i,items in enumerate(zip(row["split"],row["joint"],
                                                    row["no_cache"])) if len(set(items))>1),None)
        return dict(root=roots[0],prefill_count=len(roots),references=ref,trace_hashes=logs,
                    N=observations,N_free=self.free_N,ownership="EXACT_ON_TESTED_SCHEDULES",
                    boundaries=self.boundaries,protected_checks=self.checked,
                    max_checked_simultaneous_state_bytes=self.peak_live,costs=self.timings)

    def page(self,count):
        self.stage="encode"
        gc.collect()
        sig=signal(count).to(self.d)
        before=self.p.calls
        p,cost=measured(lambda:self.p(sig),self.d)
        require(p.requires_grad and p.shape==(1,116*count,2560) and p.dtype==torch.bfloat16,"prefix shape")
        original=sha(p)
        branches=self.ebq(p.detach())
        self.stage="W"
        self.timings=[]
        grad,bwd=measured(lambda:self.backward(p),self.d)
        require(self.p.calls==before+1 and original==sha(p),"second encoding or prefix corruption")
        return dict(pages=count,forward_prefixes=1,encode_cost=cost,packet_sha256=original,
                    paired=branches,gradient=grad,backward=bwd)

    def smoke(self,pages,save):
        require(tuple(pages) in ((1,),(1,4,8,16)),"predeclared schedules only")
        start=time.monotonic()
        before=[frozen_hash(m) for m in (self.m,self.p)]
        rows=dict(before=before,baseline=self.bypass(),controls=self.controls(),profiles=[],
                  baseline_and_control_timing=list(self.timings))
        save(rows)
        for n in pages:
            rows["profiles"].append(self.page(n))
            save(rows)
        after=[frozen_hash(m) for m in (self.m,self.p)]
        require(after==before,"parameters or persistent buffers changed")
        rows.update(after=after,forwards=self.calls,elapsed_s=time.monotonic()-start)
        save(rows)
        return rows

