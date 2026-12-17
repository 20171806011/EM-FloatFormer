"""Immutable, fixed-size, little-endian R_CLOCKMIX parent protocol."""
from __future__ import annotations
import math
import hashlib
import struct
import numpy as np
from soft39 import Hyp, EVENTS, K, MAX_SYMBOLS, PACKET, MIN_VARIANCE, weights, interval

MAGIC=b'EMFV39A\0'
HEADER=struct.Struct('<8sHBBI')
EVENT_HEADER=struct.Struct('<BH5x')
HYP=struct.Struct('<HHffffff')
Z_BYTES=MAX_SYMBOLS*8
LOGVAR_BYTES=MAX_SYMBOLS*4
SLOT_BYTES=HYP.size+Z_BYTES+LOGVAR_BYTES
PARENT_BYTES=HEADER.size+EVENTS*(EVENT_HEADER.size+K*SLOT_BYTES)
RAW_BYTES=8192*8
assert (HEADER.size,EVENT_HEADER.size,HYP.size,SLOT_BYTES,PARENT_BYTES,RAW_BYTES)==(16,8,28,2332,14024,65536)

def digest(b):
    if type(b) is not bytes:raise ValueError("expected immutable bytes")
    return hashlib.sha256(b).hexdigest()

def encode(ev,anchors=None):
    if len(ev)!=EVENTS:raise ValueError("two ordered events required")
    result=bytearray(PARENT_BYTES)
    HEADER.pack_into(result,0,MAGIC,1,EVENTS,K,0)
    pos=HEADER.size
    if anchors is None:anchors=[interval(e[0].start)[0] if len(e) else 0 for e in ev]
    if len(anchors)!=EVENTS:raise ValueError('observable event interval count')
    for e,anchor in zip(ev,anchors):
        e=weights(e)
        if not (int(anchor)==anchor and 0<=anchor<=8064 and anchor%128==0):raise ValueError('observable event anchor')
        EVENT_HEADER.pack_into(result,pos,len(e),int(anchor))
        pos+=EVENT_HEADER.size
        for i in range(K):
            if i<len(e):
                h=e[i];n=len(h.z)
                if not (3<=n<=MAX_SYMBOLS and n==(PACKET+h.period-1)//h.period):raise ValueError("symbol count")
                HYP.pack_into(result,pos,h.period,n,h.start,h.offset,h.f0,h.sweep,h.phase,h.logw)
                k=pos+HYP.size
                z=np.asarray(h.z,dtype='<c8')
                lv=np.asarray(np.log(np.maximum(h.var,MIN_VARIANCE)),dtype='<f4')
                if not(np.isfinite(z).all() and np.isfinite(lv).all()):raise ValueError('snapshot float overflow')
                result[k:k+n*8]=z.tobytes()
                result[k+Z_BYTES:k+Z_BYTES+n*4]=lv.tobytes()
            pos+=SLOT_BYTES
    assert pos==PARENT_BYTES
    return bytes(result)

def decode(parent):
    if type(parent) is not bytes or len(parent)!=PARENT_BYTES:
        raise ValueError("exactly 14024 immutable bytes required")
    if HEADER.unpack_from(parent,0)!=(MAGIC,1,EVENTS,K,0):raise ValueError("invalid parent schema")
    pos=HEADER.size
    out=[];anchors=[]
    for _ in range(EVENTS):
        cnt,anchor=EVENT_HEADER.unpack_from(parent,pos)
        if not (0<=anchor<=8064 and anchor%128==0):raise ValueError('corrupt event anchor')
        anchors.append(anchor)
        if not(0<=cnt<=K):raise ValueError("invalid event slots")
        if any(parent[pos+3:pos+EVENT_HEADER.size]):raise ValueError("nonzero reserved event bytes")
        pos+=EVENT_HEADER.size
        e=[]
        for i in range(K):
            if i<cnt:
                p,n,start,off,f0,sw,ph,lw=HYP.unpack_from(parent,pos)
                if not (4<=p<=12 and n==(PACKET+p-1)//p):raise ValueError("corrupt compact symbol count")
                c=pos+HYP.size
                z=np.frombuffer(parent,'<c8',count=n,offset=c).astype('c16')
                lv=np.frombuffer(parent,'<f4',count=n,offset=c+Z_BYTES).astype('f8')
                var=np.exp(lv)
                if not(np.isfinite(z).all() and np.isfinite(var).all() and (var>0).all()
                       and all(math.isfinite(x) for x in (start,off,f0,sw,ph,lw))):raise ValueError("corrupt compact numerics")
                if any(parent[c+8*n:c+Z_BYTES]) or any(parent[c+Z_BYTES+4*n:c+Z_BYTES+LOGVAR_BYTES]):
                    raise ValueError("nonzero unused compact symbol slots")
                z.setflags(write=False);var.setflags(write=False)
                e.append(Hyp(p,start,off,f0,sw,ph,lw,z,var))
            elif any(parent[pos:pos+SLOT_BYTES]):
                raise ValueError("nonzero padding in unused hypothesis slot")
            pos+=SLOT_BYTES
        out.append(weights(e))
    assert pos==PARENT_BYTES
    return tuple(out),tuple(anchors)
