"""Independent read-only raw truth detector. Does not import generators or offsets."""
from dataclasses import dataclass
from hashlib import sha256
import struct

PAGE=8192
SCALES=(64,256,1024)


def need(ok,m):
    if not ok:
        raise ValueError(m)


def data(iq,acquired):
    need(type(iq) in (tuple,list) and len(iq)==PAGE and all(
         type(z) is tuple and len(z)==2 and all(type(x) is int and -(2**19)<=x<2**19 for x in z)
         for z in iq), "invalid integer complex page")
    need(type(acquired) in (tuple,list) and len(acquired)==PAGE and all(b is True for b in acquired),
         "this exact contract requires fully acquired evidence")


def modulus(z):
    return z[0]**2+z[1]**2


def iq_sha(iq):
    return sha256(b"".join(struct.pack("<ii",r,i) for r,i in iq)).hexdigest()


def power_sha(power):
    return sha256(b"".join(struct.pack("<Q",m) for m in power)).hexdigest()


def support(power):
    peak = max(power)
    need(peak>0,"no nonzero evidence")
    edges=[]
    start=None
    for t,m in enumerate(power):
        if 4*m>=peak and start is None:
            start=t
        if 4*m<peak and start is not None:
            edges.append((start,t))
            start=None
    if start is not None:
        edges.append((start,len(power)))
    need(len(edges)==3 and len({b-a for a,b in edges})==1,
         "need exactly three equal detected coherent intervals")
    return edges


def inner(a,b):
    # E.g. (x_r + i x_i)*conj(y_r + i y_i). Products and sums exact.
    ra=ia=0
    for (x,y),(u,v) in zip(a,b,strict=True):
        ra+=x*u+y*v
        ia+=y*u-x*v
    return ra,ia


@dataclass(frozen=True)
class Burst:
    start: int
    stop: int
    dot_real: int
    dot_imag: int


def derive(iq,acquired):
    """Scale-free support and matched raw comparison with the observed reference."""
    data(iq,acquired)
    edges=support(list(map(modulus,iq)))
    a,b=edges[1]
    ref=iq[a:b]
    result={}
    for s,e in (edges[0],edges[-1]):
        x,y=inner(iq[s:e],ref)
        need(x!=0,"phase sign unidentifiable numerically")
        sign="same" if x>0 else "inverted"
        need(sign not in result,"missing distinct target signs")
        result[sign]=Burst(s,e,x,y)
    return dict(reference=(a,b),bursts=result)


def answer(info,sign,ref=None,window=None):
    need(type(sign) is str and sign in ("same","inverted"),"invalid late query")
    a,b=info["reference"]; c=info["bursts"][sign]
    d=c.start-a
    need(d!=0,"unknown event order")
    out=dict(signed_offset=d,order="EARLIER" if d<0 else "LATER",window=[c.start,c.stop])
    if ref is not None:
        need(type(ref) in (tuple,list) and len(ref)==2 and all(type(x) is int for x in ref) and
             0<=ref[0]<PAGE and -(2**52)<=ref[1]<2**52, "late clock reference ABI")
        out["absolute_tick"]=ref[1]+c.start-ref[0]
    if window is not None:
        need(type(window) in (tuple,list) and len(window)==2 and all(type(x) is int for x in window) and
             0<=window[0]<window[1]<=PAGE,"late window ABI")
        out["fully_inside"]=window[0]<=c.start and c.stop<=window[1]
    return out


def physical_power(iq0,iq1,acquired0,acquired1,meta0,meta1):
    """Exact mathematical point-power and full STFT-frame sign lift, no model precision claim."""
    data(iq0,acquired0);data(iq1,acquired1)
    need(tuple(acquired0)==tuple(acquired1) and type(meta0) is dict and type(meta1) is dict and meta0==meta1,
         "different acquired evidence or metadata")
    pa,pb=tuple(map(modulus,iq0)),tuple(map(modulus,iq1))
    need(pa==pb,"pointwise power differs")
    audit={}
    for n in SCALES:
        counts={"identical_signal":0,"inverted_signal":0,"both_zero":0}
        for start in range(0,PAGE-n+1,n//4):
            mode=0
            for (ai,aq),(bi,bq) in zip(iq0[start:start+n],iq1[start:start+n],strict=True):
                if ai==aq==bi==bq==0:
                    continue
                i=1 if (ai,aq)==(bi,bq) else -1 if (ai,aq)==(-bi,-bq) else 2
                need(i in (-1,1) and (mode==0 or mode==i),"not a whole-frame sign pair")
                mode=i
            counts[{0:"both_zero",1:"identical_signal",-1:"inverted_signal"}[mode]]+=1
        audit[str(n)]=counts
    return dict(point_power_sha256=power_sha(pa),exact_stft_power_algebraic=True,
                frame_cover=audit,sample_energies_equal=True)
