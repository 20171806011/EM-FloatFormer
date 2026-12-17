"""Minimal protobuf/TFRecord reader from the pinned Q16 audit (e33e462).
Decoding a specific numeric field is an explicit call, separate from framing.
"""
import struct
import numpy as np

def varint(buf,i):
    n=0
    for s in range(0,70,7):
        a=buf[i]
        i+=1
        n|=(a&127)<<s
        if a<128: return n,i
    raise ValueError('overlong varint')
def fields(buf):
    i=0
    while i<len(buf):
        t,i=varint(buf,i)
        f,w=t>>3,t&7
        if w==0: v,i=varint(buf,i)
        elif w==2:
            n,i=varint(buf,i)
            v=buf[i:i+n]
            i+=n
            if len(v)!=n: raise ValueError('short field')
        elif w in (1,5):
            n=8 if w==1 else 4
            v=buf[i:i+n]
            i+=n
            if len(v)!=n: raise ValueError('short scalar')
        else: raise ValueError(f'protobuf wire type {w}')
        yield f,v
def field(buf,k):
    out=[v for f,v in fields(buf) if k==f]
    if len(out)!=1: raise ValueError(f'missing/duplicate protobuf field {k}')
    return out[0]
def make_tab():
    out=[]
    for i in range(256):
        for _ in range(8): i=(i>>1)^ (0x82f63b78 if i&1 else 0)
        out.append(i)
    return out
TAB=make_tab()
def crc(data):
    v=0xffffffff
    for b in data: v=(v>>8)^TAB[(v^b)&255]
    v^=0xffffffff
    return (((v>>15)|(v<<17))+0xa282ead8)&0xffffffff

def features(frame):
    n,hcrc=struct.unpack_from('<QI',frame)
    if n+16!=len(frame) or crc(frame[:8])!=hcrc:
        raise ValueError('TFRecord header length/checksum')
    payload=frame[12:-4]
    if crc(payload)!=struct.unpack('<I',frame[-4:])[0]:
        raise ValueError('TFRecord payload checksum')
    feats={}
    for k,item in fields(field(payload,1)):
        name=field(item,1).decode()
        if k!=1 or name in feats:
            raise ValueError('invalid/duplicate feature')
        feats[name]=field(item,2)
    return payload,feats

def scalar(feats,name):
    return struct.unpack('<f',field(field(feats[name],2),1))[0]

def tensor(feats,name,shape,dtype,code):
    x=field(field(feats[name],1),1)
    dims=tuple(field(v,1) for k,v in fields(field(x,2)) if k==2)
    if dims!=shape or field(x,1)!=code:
        raise ValueError(f'invalid shape/dtype for {name}: {dims}')
    return np.frombuffer(field(x,4),dtype=dtype).reshape(*shape)
