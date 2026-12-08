# RIFF decoder reused from EM-FloatFormer 91925acd42a1de063383e5ae5256073826da9ac1.
import hashlib
import struct
import numpy as np

def wav(p):
    d=p.read_bytes()
    assert d[:4]==b"RIFF" and d[8:12]==b"WAVE"
    assert len(d)==8+struct.unpack_from("<I",d,4)[0]
    chunks={}
    i=12
    while i<len(d):
        k,n=struct.unpack_from("<4sI",d,i)
        i+=8
        assert k not in chunks and i+n<=len(d)
        chunks[k]=d[i:i+n]
        i+=n+(n%2)
    codec,channels,fs,_,_,bits=struct.unpack_from("<HHIIHH",chunks[b"fmt "])
    assert (codec,channels,bits)==(1,1,16)
    _,rate,lo,start,npps,_,_,_,beacon,_=struct.unpack_from("<H2d2Q5d",chunks[b"BRA1"])
    assert abs(fs-rate)<=1
    signal=np.frombuffer(chunks[b"data"],dtype="<i2")
    pps=np.frombuffer(chunks[b"BRA2"],dtype="<u8").reshape(-1,2).astype(np.int64)
    assert len(pps)==npps and np.all(np.diff(pps,axis=0)>0)
    assert pps[0,1]>=start and pps[-1,0]<len(signal)
    return signal,pps,rate,beacon-lo,hashlib.sha256(d).hexdigest()
