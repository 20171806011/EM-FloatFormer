"""Decode numeric timestamps in the official object array, never executing pickle."""
import hashlib
import pathlib
import pickletools
import struct
import zlib
import numpy as np
from extract import IDENTITY

RANGE={1:(3995335595,4006070318,2140130378),2:(5030915874,5041586955,4145644994)}
SHA={
    1:'0424dc81d5936b2612e5dc4200ea89a29206f02173c8b093467faf2d71846cc8',
    2:'d41494482413e62029ac9c395f6b71a1fe33fdfe2534ec229b55726d1f9d44d0',
}
G = {'numpy.core.multiarray _reconstruct','numpy ndarray','numpy dtype'}

class Array:
    pass

class DType:
    def __init__(self, name):
        assert name in ('O8','f8')
        self.name=name
        self.order=None

def times(folder,week,expected,centers):
    size,tag=IDENTITY[week]
    a,z,crc=RANGE[week]
    path=pathlib.Path(folder)/f'time-{week}'
    hdr=path.with_suffix('.hdr').read_text().lower().splitlines()
    assert 'http/2 206 ' in hdr or 'http/2 206' in hdr or 'http/1.1 206 partial content' in hdr
    assert f'content-range: bytes {a}-{z}/{size}' in hdr and f'etag: {tag}' in hdr
    raw=path.read_bytes()
    assert len(raw)==z-a+1 and hashlib.sha256(raw).hexdigest()==SHA[week]
    assert raw[:4]==b'PK\x03\x04' and struct.unpack_from('<HH',raw,6)==(0,8)
    n,e=struct.unpack_from('<HH',raw,26)
    c,packed,plain=struct.unpack_from('<III',raw,14)
    assert c==crc and raw[30:30+n]==b'timestamp_bins.npy'
    d=zlib.decompressobj(-15)
    b=d.decompress(memoryview(raw)[30+n+e:],48000000)
    assert d.eof and not d.unused_data and len(b)==plain and zlib.crc32(b)==crc
    assert packed==len(raw)-(30+n+e) and b[:8]==b'\x93NUMPY\x01\x00'
    off=10+struct.unpack_from('<H',b,8)[0]
    assert b"'descr': '|O'" in b[:off] and b"'fortran_order': False" in b[:off]
    mark=object()
    stack,memo=[],{}
    out=np.full((len(expected),4,2),np.nan,np.float64)
    total=0
    for op,arg,_ in pickletools.genops(b[off:]):
        k=op.name
        if k=='PROTO': assert arg==3
        elif k=='GLOBAL':
            assert arg in G
            stack.append(arg)
        elif k in ('BINPUT','LONG_BINPUT'): memo[arg]=stack[-1]
        elif k in ('BINGET','LONG_BINGET'): stack.append(memo[arg])
        elif k in ('BININT','BININT1','BININT2','BINUNICODE','BINBYTES','SHORT_BINBYTES'): stack.append(arg)
        elif k in ('NEWTRUE','NEWFALSE','NONE','MARK','EMPTY_LIST'):
            stack.append({'NEWTRUE':True,'NEWFALSE':False,'NONE':None,'MARK':mark,'EMPTY_LIST':[]}[k])
        elif k in ('TUPLE1','TUPLE2','TUPLE3'):
            j=int(k[-1]); a=tuple(stack[-j:]); del stack[-j:]; stack.append(a)
        elif k in ('TUPLE','APPENDS'):
            j=len(stack)-1
            while stack[j] is not mark: j-=1
            items=stack[j+1:]; del stack[j:]
            if k=='TUPLE': stack.append(tuple(items))
            else:
                assert isinstance(stack[-1],list) and all(isinstance(x,Array) for x in items)
                stack[-1].extend(items)
        elif k=='REDUCE':
            args=stack.pop(); symbol=stack.pop()
            if symbol=='numpy.core.multiarray _reconstruct':
                assert args==('numpy ndarray',(0,),b'b')
                stack.append(Array())
            elif symbol=='numpy dtype':
                assert len(args)==3 and args[1:]==(False,True)
                stack.append(DType(args[0]))
            else: raise ValueError('unexpected symbol')
        elif k=='BUILD':
            state=stack.pop(); x=stack[-1]
            if isinstance(x,DType):
                assert state[0]==3 and state[1]==('|' if x.name=='O8' else '<')
                x.order=state[1]
            else:
                assert isinstance(x,Array)
                ver,shape,dtype,f,blob=state
                assert ver==1 and f is False and dtype.name=='f8' and dtype.order=='<'
                i,j=divmod(total,4)
                count=int(expected[i,j])
                assert shape==(count,) and len(blob)==8*count
                if count:
                    t=np.frombuffer(blob,dtype='<f8')
                    assert np.isfinite(t).all() and (np.diff(t)>=0).all()
                    z=centers[i]
                    assert t[0]>=z-.025-1e-6 and t[-1]<=z+.025+1e-6
                    out[i,j,:min(count,2)]=t[:2]
                total+=1
                if total==len(expected)*4:
                    return out
        else:
            raise ValueError(f'unexpected opcode {k}')
    raise ValueError('fixed prefix does not include all requested bins')
