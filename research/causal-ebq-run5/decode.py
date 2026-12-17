"""Narrow TensorFlow Example/TensorProto parser for the pinned public subset.
Handles only the exact shape and numeric wire types in this release.
"""
import struct
from pathlib import Path
import numpy as np
from subset import L, filename


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def step(x):
    for _ in range(8):
        x=(x>>1) ^ (0x82f63b78 if x&1 else 0)
    return x


TAB = tuple(map(step,range(256)))


def masked_crc(data):
    x = 0xffffffff
    for b in data:
        x = TAB[(x^b)&255] ^ (x>>8)
    x ^= 0xffffffff
    return (((x>>15)|(x<<17))+0xa282ead8)&0xffffffff


def varint(s,i):
    x=0
    for k in range(10):
        b=s[i]
        i+=1
        x|=(b&127)<<(7*k)
        if b<128:
            return x,i
    raise ValueError('varint')


def fields(s):
    i=0
    while i<len(s):
        key,i=varint(s,i)
        wire=key&7
        if wire==0:
            value,i=varint(s,i)
        else:
            if wire==2:
                n,i=varint(s,i)
            elif wire in (1,5):
                n=8 if wire==1 else 4
            else:
                raise ValueError('wire type')
            value=s[i:i+n]
            require(len(value)==n,'truncated field')
            i+=n
        yield key>>3,value


def message(s):
    pairs=list(fields(s))
    require(len(dict(pairs))==len(pairs),'duplicate field')
    return dict(pairs)


def tensor(s,dtype,dims):
    obj=message(message(message(s)[1])[1])
    require(obj[1]==dtype,'wrong dtype')
    shape=tuple(message(item)[1] for k,item in fields(obj[2]) if k==2)
    require(shape==dims,'shape')
    return np.frombuffer(obj[4],dtype={1:'<f4',2:'<f8'}[dtype]).reshape(dims)


def extract(base,index,want):
    # Never pair labels via a second file's sequential index.
    raw=(Path(base)/filename(index)).read_bytes()
    n,a=struct.unpack('<QI',raw[:12])
    require(n==L-16 and len(raw)==L,'record length')
    require(a==masked_crc(raw[:8]),'bad length CRC32C')
    require(struct.unpack('<I',raw[-4:])[0]==masked_crc(raw[12:-4]),'bad example CRC32C')
    members={}
    for k,data in fields(message(raw[12:-4])[1]):
        item=message(data)
        require(k==1 and item[1] not in members,'bad Example map')
        members[item[1]]=item[2]
    require(set(members)=={b'csi',b'pos-lidar',b'pos-tachy',b'rot-lidar',b'snr',b'cfo',b'time'},'schema')
    if want=='csi':
        x=tensor(members[b'csi'],1,(32,1024,2))
        require(np.isfinite(x).all(),'nonfinite CSI')
        return x[...,0].astype(np.float64)+1j*x[...,1]
    ts=struct.unpack('<f',message(message(members[b'time'])[2])[1])[0]
    if want=='clock':
        return ts
    require(want=='ref','view')
    return (tensor(members[b'pos-lidar'],2,(2,)),
            tensor(members[b'pos-tachy'],2,(3,)),ts)
