"""Optional, non-launching, in-process capture for an already admitted host.

No allocation, loader, model acquisition, monkey patch, network path, optimizer,
journal authority or automatic fallback. E3 owns the meter and retained W graph.
This additional schedule is NOT wired into the frozen entry point.
"""
from hashlib import sha256
from pathlib import Path
import weakref

import torch
from e2 import cache_probe as base
from e2 import evidence as ev
from . import oracle as check


def _pins():
    pins = {Path(m.__file__).name:sha256(Path(m.__file__).read_bytes()).hexdigest()
            for m in (base,ev)}
    ev.need(pins == check.SOURCES, "unmatched E2 modules")
    return pins


def _delta(reference,seen):
    """Localize first unequal recorded field. No tensor values or private strings."""
    for key in ("start","cursor","input_sha256","mask_sha256","position_sha256",
                "logits_sha256","token"):
        if reference[key] != seen[key]:
            return key
    for name in reference["slots"]:
        if seen["slots"].get(name) != reference["slots"][name]:
            return name
    return "cache_schema_or_commitment"


class _RecordingProbe(base.Probe):
    def __init__(self,model,fixture,checkpoint):
        pins = _pins()
        super().__init__(model,fixture,checkpoint)
        self.fixture = fixture
        self.extra = dict(schema=check.TRACE,fixture=fixture,sources=pins,calls=[],numeric={},
                          atb=[],masked_zero=None,visible_zero_encodes=None,zero_host=None,
                          zero_prefix_sha256=None,hardware=None)
        self._owners = {}
        self._seen = {}
        self._intent = self._active = self._join = self._zero = None
        self.first_O_difference = None
        self.last_operation = "init"
        self._hardware()

    def _hardware(self):
        if self.fixture:
            ev.need(self.device.type == "cpu" and torch.version.cuda is None, "CPU-only adapter test")
            return
        ev.need(self.device == torch.device("cuda:0") and callable(self.checkpoint),
                "missing native meter")
        # No card choice here: record the previously provisioned device only.
        self.checkpoint("B.hardware","observe","before")
        prop = torch.cuda.get_device_properties(0)
        ev.need(torch.cuda.device_count() == 1 and
                torch.cuda.is_bf16_supported(including_emulation=False),"native BF16 required")
        self.extra["hardware"] = dict(card=prop.name,compute_capability=[prop.major,prop.minor],
                                      total=prop.total_memory,native_bf16=True)
        self.checkpoint("B.hardware","observe","after")

    def _owner(self,cache):
        ref,index = self._owners[id(cache)]
        ev.need(ref() is cache,"stale cache identity")
        return index

    def guard(self,*active):
        rows = super().guard(*active)  # validates object/storage disjointness and idle frames
        self._active = [ev.digest(row) for row in rows]
        return rows

    def timed(self,operation,fn,start=0,end=0):
        self.last_operation = operation
        if self._intent is not None:
            self._incoming = (list(self._active),
                              [ev.digest(row) for _,row,_ in self.held],
                              [self._owner(triple[0].cache) for triple,_,_ in self.held])
        result = super().timed(operation,fn,start,end)
        if self.path == "bypass.valid_zero" and operation == "frontend":
            self._zero = result
        return result

    def _finish(self,triple,row):
        before,held,idle = self._incoming
        src,direct,retain,i = self._intent
        ev.need(len(before) == int(src is not None) and len(self.operations) == i+1,
                "missing source observation")
        cache = triple[0].cache
        if cache is None:
            ev.need(not retain,"unexpected missing cache")
            result = None
        elif direct is None or src is None:
            previous = self._owners.get(id(cache))
            ev.need(previous is None or previous[0]() is None,"reused root/child cache")
            self._owners[id(cache)] = weakref.ref(cache),i
            result = i
        else:
            result = self._owner(cache)
            ev.need(result == src,"changed identity on continuation")
        self.extra["calls"].append(dict(i=i,direct=direct,retain=retain,
             before=before[0] if before else None,after=self._active[1] if direct is None else ev.digest(row),
             held=held,parent_owner=src,result_owner=result,held_owners=idle))
        self._intent = None

    def clone(self,triple):
        self._intent = (self._owner(triple[0].cache),None,True,len(self.operations))
        child = super().clone(triple)
        # The cloned frame's equality and distinct live allocation were just
        # verified by the parent guard. Keep its newly assigned ordinal.
        ev.need(len(self._active)==2 and self._active[0] == self._active[1], "clone result")
        old = self._incoming[0][0]
        ev.need(self._active[1] == old,"clone source")
        self._finish(child,None)
        return child

    def _same_partition(self,op,row):
        if op == "prefill":
            key = ("root",op)
        elif self.path.split(".")[0] in ("R","Rprime","S","AB","BA","ATB","N") and (
                op.startswith(("question.","forced.","free."))):
            key = (self.path[-1],op)
        elif self.path.startswith("bypass.") and op.startswith("text.") and op != "text.zero":
            key = ("text",op)
        else:
            return
        expected = self._seen.setdefault(key,row)
        if row != expected:
            self.first_O_difference = dict(path=self.path,operation=op,cursor=row["cursor"],
                                           field=_delta(expected,row))
            raise ev.ProbeError("same-partition B drift")

    def step(self,x,previous,start,operation,*,direct=False,retain=True):
        self.last_operation = operation
        src = self._owner(previous[0].cache) if previous is not None else None
        self._intent = (src,direct,retain,len(self.operations))
        if self._join is not None:
            width = self.prefix.shape[1]
            ev.need(start == 0 and previous is None and direct and
                    ev.sha(x[:,:width]) == self.prefix_sha and
                    ev.sha(x[:,width:]) == self._join["independent_embedding_sha256"],
                    "fresh join differs from direct embedding lookup")
            self._join["suffix_embedding_sha256"] = ev.sha(x[:,width:])
        triple,row = super().step(x,previous,start,operation,direct=direct,retain=retain)
        if not retain:
            f,begin,end = triple
            observed = dict(start=begin,cursor=end,input_sha256=f.input_sha256,
                            position_sha256=ev.sha(f.position),mask_sha256=ev.sha(f.mask),
                            logits_sha256=ev.sha(f.logits),token=int(f.logits.argmax()))
        else:
            observed = row
        self._finish(triple,observed)
        if self._join is not None:
            kind = "whole" if retain else "uncached"
            ev.need(kind not in self._join,"duplicate N join")
            self._join[kind] = observed
        self._same_partition(operation,observed)
        if self.path == "ATB.T":
            self.extra["atb"].append(observed)
        return triple,row

    def numeric(self,split,suffix,label):
        # Compare the actual joined input against an independent direct gather
        # from the same frozen, tied matrix. No second signal encoding.
        def independent():
            ids = self.ids(suffix)
            lookup = self.model.get_input_embeddings().weight.index_select(0,ids[0])
            return dict(suffix_ids_sha256=ev.sha(ids),prefix_sha256=self.prefix_sha,
                        independent_embedding_sha256=ev.sha(lookup))
        self._join = self.timed("bind."+label,independent)
        row = super().numeric(split,suffix,label)
        key = self.path+"."+label
        ev.need(key not in self.extra["numeric"],"reused N join")
        self.extra["numeric"][key],self._join = self._join,None
        return row

    def bypass(self,frontend):
        start = frontend.calls
        result = super().bypass(frontend)
        self.path = "bypass.masked_zero"
        dark = torch.zeros((1,8192),dtype=torch.complex64,device=self.device)
        mask = torch.zeros_like(dark,dtype=torch.bool)
        before = frontend.calls
        none = self.timed("frontend",lambda:frontend(dark,mask,mode="full"))
        ev.need(before == start+1 and none is None and frontend.calls == before,
                "zero visibility misrouted")
        masked = self.trace(self.q["T"],None,4)
        ev.need(masked == result["text"],"finite all-masked changed text")
        self.extra["masked_zero"] = dict(encoder_calls=0,slots=0,trace_sha256=ev.digest(masked))
        self.path = "bypass.valid_zero_host"
        z,self._zero = self._zero,None
        sig = ev.sha(z)
        root,first = self.step(z,None,0,"prefill.zero",direct=True)
        _,second = self.step(self.ids(self.q["T"]),root,116,"text.zero",direct=True)
        ev.need(ev.sha(z) == sig and frontend.calls == before,"visible zero or encoder drift")
        self.extra.update(zero_host=[first,second],zero_prefix_sha256=sig,visible_zero_encodes=before-start)
        return result


@torch.no_grad()
def audit_page(model,frontend,iq,acquired,*,fixture=False,prefix_factory,checkpoint):
    """Prospective E3 paired callback. No CLI; no fixture-to-native conversion.

    Caller must bind verified original frontend, pin worker, journal, monitor and
    pre-approve this amended schedule. An exception carries a sanitized b_partial
    attribute if execution was started; do not retry or discard the observed stop.
    """
    ev.need(callable(prefix_factory) and callable(checkpoint),"required factory or meter")
    if not fixture:
        ev.need(getattr(getattr(frontend,"packet",None),"origin",None) ==
                check.ORIGIN,"unverified frontend origin")
    probe = _RecordingProbe(model,fixture,checkpoint)
    try:
        ev.need(type(iq) is torch.Tensor and iq.dim()==2 and iq.size(1)%8192==0,"I/Q rank")
        p = iq.size(1)//8192
        ev.need(p in base.PAGES and type(frontend.calls) is int,"page/encoding scope")
        ev.abi(iq,(1,p*8192),torch.complex64,probe.device,"signal")
        ev.abi(acquired,(1,p*8192),torch.bool,probe.device,"acquired")
        ev.need(acquired.all() and iq.isfinite().all(),"dense finite active signal required")
        hashes = ev.sha(iq),ev.sha(acquired)
        start = frontend.calls
        bypass = probe.bypass(frontend) if p==1 else None
        with torch.enable_grad():
            z = prefix_factory()
        ev.need(type(z) is torch.Tensor and (fixture or (z.requires_grad and z.grad_fn is not None)),
                "missing active W route")
        prefix = z.detach()
        ev.abi(prefix,(1,116*p,2560),torch.bfloat16,probe.device,"prefix")
        count = start+1+int(p==1)
        ev.need(frontend.calls == count,"not one main signal encoding")
        obs = probe.paired(prefix)
        ev.need(frontend.calls == count and hashes == (ev.sha(iq),ev.sha(acquired)),
                "re-encoding or input drift")
        receipt = dict(schema="emff-e2/v1",fixture=fixture,real_4b_verified=False,
                       stage_C="NOT_EVALUATED",pages=p,prefix_sha256=probe.prefix_sha,
                       prefix_from_caller=True,local_signal_encodes=0,factory_signal_encodes=1,
                       bypass=bypass,boundaries=probe.boundaries,protected_rechecks=probe.held_checks,
                       operations=probe.operations,b_trace=probe.extra,**base.summarize(obs),**obs)
        check._inspect(receipt,p,tiny=fixture)
        return receipt
    except BaseException as exc:
        exc.b_partial = dict(status="INCOMPLETE_STOP",path=probe.path,operation=probe.last_operation,
                             completed_operations=len(probe.operations),boundaries=probe.boundaries,
                             first_O_difference=probe.first_O_difference,**check.NO_AUTH)
        raise
