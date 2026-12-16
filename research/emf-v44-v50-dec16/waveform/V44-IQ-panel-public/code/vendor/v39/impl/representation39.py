"""V39 experimental API; only ORACLE_CLOCK_DIAG accepts phase/clock side information."""
from __future__ import annotations
from dataclasses import dataclass
import numpy as np
from soft39 import events_of, weights, classes, match, EVENTS, PACKET, TOTAL, REGION
from codec39 import PARENT_BYTES, RAW_BYTES, encode, decode, digest

@dataclass(frozen=True)
class Parent:
    raw:bytes
    compact:bytes
    raw_events:tuple
    anchors:tuple
    compact_events:tuple
    compact_anchors:tuple
    oracle:bytes|None=None
    oracle_events:tuple|None=None
    oracle_anchors:tuple|None=None

def _physical(x):
    a=np.asarray(x)
    if a.dtype.kind!='c' or a.shape!=(TOTAL,) or not np.isfinite(a).all():
        raise ValueError("one 8192 complex-sample waveform")
    return a.astype('<c8',copy=False).tobytes()

def _derive(rows):
    e=events_of(rows)
    anchors=[]
    for a,b in [r['interval'] for r in rows]:
        if int(a)!=a or b-a!=REGION or not (0<=a<b<=TOTAL) or a%REGION:
            raise ValueError("estimator event interval must be one measured time row")
        anchors.append(int(a))
    return e,tuple(anchors)

def _nuisance(spec):
    if spec is None:
        return None,None
    if set(spec)!={'period','main','refs'} or len(spec['main'])!=EVENTS:
        raise ValueError('oracle clock schema only')
    p=int(spec['period'])
    def clk(o):
        if set(o)!={'d','phase_cycles'}:raise ValueError('oracle can only see track phase and relative sample phase')
        return dict(period=p,d=float(o['d']),phase_cycles=float(o['phase_cycles']))
    return [clk(o) for o in spec['main']],[clk(o) for o in spec['refs']]

def prepare_main(x,oracle_main=None):
    # Both arms start with the same pre-query raw acquisition. The immutable
    # raw verifier may recompute its unquantized statistics from raw bytes.
    # Keeping the arrays only inside this scorer is compute amortization, not
    # extra persistent memory granted to the compact candidate or RAW arm.
    import clock39
    raw=_physical(x)
    del x
    view=np.frombuffer(raw,'<c8')
    ev,anchors=_derive(clock39.main_hypotheses(view))
    packets=encode(ev,anchors)
    ce,ca=decode(packets)
    if oracle_main is not None:
        oe,oa=_derive(clock39.main_hypotheses(view,oracle=oracle_main))
        oo=encode(oe,oa)
        oev,oar=decode(oo)
    else:oo=oev=oar=None
    return Parent(raw,packets,ev,anchors,ce,ca,oo,oev,oar)

def seal_main(x):
    """Candidate producer alone; exposes no acquired raw state."""
    import clock39
    z=_physical(x)
    del x
    return encode(*_derive(clock39.main_hypotheses(np.frombuffer(z,'<c8'))))

def classify(parent,hard=False):
    ev,anchors=decode(parent)
    return classes(ev,hard=hard,anchors=anchors)

def _ref(ref,oracle=None):
    import clock39
    if ref is None:
        return ()
    x=np.asarray(ref)
    if x.dtype.kind!='c' or x.shape!=(PACKET,):
        raise ValueError('exactly one 768-sample late complex reference')
    if not np.isfinite(x).all() or np.vdot(x,x).real<=1e-12:
        return ()
    return weights(clock39.ref_hypotheses(x,oracle=oracle))

def prepare_refs(refs,oracle_refs=None):
    """No main and no cross-reference arithmetic; call only after parent seal."""
    if refs is None:refs=[None]
    seq=list(refs)
    blind=tuple(_ref(ref) for ref in seq)
    if oracle_refs is None:
        return blind,None
    if len(oracle_refs)!=len(seq):raise ValueError("oracle ref count")
    return blind,tuple(_ref(ref,oracle=o) for ref,o in zip(seq,oracle_refs))

def presence(parent,ref,hard=False):
    ev,_=decode(parent)
    h=_ref(ref)
    out=match(ev,[h],hard_too=hard)
    return out[int(hard)][0] if hard else out[0]

def _payload(packet,before,ev,anchors,refs,hard=False):
    after=digest(packet)
    if before!=after:raise AssertionError("immutable parent changed")
    return dict(store_before=before,store_after=after,bytes=len(packet),
                classes=classes(ev,hard=hard,anchors=anchors),refs=refs,
                hyp_periods=[[int(h.period) for h in e] for e in ev])

def score_prepared(parent,refs):
    """Score presealed parent; independent branch references were also prepared independently."""
    p=parent
    r,ro=refs
    ch=digest(p.compact)
    rh=digest(p.raw)
    if not (len(p.compact)==PARENT_BYTES and len(p.raw)==RAW_BYTES):raise AssertionError("parent byte sizes")
    cx,hx=match(p.compact_events,r,hard_too=True)
    rx=match(p.raw_events,r)
    out={
       'R_CLOCKMIX':_payload(p.compact,ch,p.compact_events,p.compact_anchors,cx),
       'HARD_MAP':_payload(p.compact,ch,p.compact_events,p.compact_anchors,hx,True),
       'RAW_MATCHED':_payload(p.raw,rh,p.raw_events,p.anchors,rx),
    }
    if p.oracle is not None:
        if ro is None:raise ValueError("oracle inputs must include independently sealed references")
        oo=digest(p.oracle)
        ox=match(p.oracle_events,ro)
        out['ORACLE_CLOCK_DIAG']=_payload(p.oracle,oo,p.oracle_events,p.oracle_anchors,ox)
    elif ro is not None:raise ValueError("no oracle clock parent")
    return out

def score_record(x,refs,oracle_clock=None):
    """Read once, seal; only then independently estimate and branch late references."""
    mo,ro=_nuisance(oracle_clock)
    p=prepare_main(x,mo)
    del x
    r=prepare_refs(refs,ro)
    return score_prepared(p,r)
