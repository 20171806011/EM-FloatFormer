"""Decode a *fixed* NPZ initial DEFLATE range without pickle execution."""
import hashlib
import io
import pathlib
import pickletools
import struct
import zlib
import numpy as np
from extract import IDENTITY

INTERVAL = {1: (4096,8192), 2: (8192,12288)}
EXTENSION_SHA = "cc80947985dd17454d2eebd46453d4c07fb9a5449310abe48077f068ebc6f2f4"
EXTENSION_END = 734003200
LENGTHS = {1: 335544320, 2: 471859200}
SHA = {
    1: '0a360090059c466913d38141e651289c5db5e74d9f1016feb32802dd92dc8be8',
    2: '6f4cab33a3a1794aac11fe1e675af84f150e59d6f15517f21c177bb022bf7c71',
}
G = {'numpy.core.multiarray _reconstruct','numpy ndarray','numpy dtype'}

class Array:
    pass

class DType:
    def __init__(self, name):
        assert name in ('O8','c8')
        self.name=name
        self.order=None

def payload(folder, week, expected):
    path=pathlib.Path(folder)/f'prefix-{week}'
    hdr=path.with_suffix('.hdr').read_text().lower().splitlines()
    FIRST,END=INTERVAL[week]
    size,tag=IDENTITY[week]
    BYTES=LENGTHS[week]
    assert 'http/2 206 ' in hdr or 'http/2 206' in hdr or 'http/1.1 206 partial content' in hdr
    assert f'content-range: bytes 0-{BYTES-1}/{size}' in hdr and f'etag: {tag}' in hdr
    assert path.stat().st_size==BYTES
    with path.open('rb') as f:
        assert hashlib.file_digest(f,'sha256').hexdigest()==SHA[week]
    raw=path.read_bytes()
    assert raw[:4]==b'PK\x03\x04' and struct.unpack_from('<H',raw,8)[0]==8
    n,e=struct.unpack_from('<HH',raw,26)
    assert raw[30:30+n]==b'csi_bins.npy'
    d=zlib.decompressobj(-15)
    b=d.decompress(memoryview(raw)[30+n+e:], 600*1024*1024)
    del raw
    if week==2:
        ext=pathlib.Path(folder)/'extension-2'
        heads=ext.with_suffix('.hdr').read_text().lower().splitlines()
        assert any(line in ('http/2 206 ', 'http/2 206', 'http/1.1 206 partial content') for line in heads)
        assert f'content-range: bytes {BYTES}-{EXTENSION_END-1}/{size}' in heads and f'etag: {tag}' in heads
        assert ext.stat().st_size==EXTENSION_END-BYTES and not d.unconsumed_tail
        with ext.open('rb') as f:
            assert hashlib.file_digest(f,'sha256').hexdigest()==EXTENSION_SHA
        b+=d.decompress(ext.read_bytes(),250*1024*1024)
    del d
    assert b[:8]==b'\x93NUMPY\x01\x00'
    off=10+struct.unpack_from('<H',b,8)[0]
    assert b"'descr': '|O'" in b[:off]
    assert b"'fortran_order': False" in b[:off]
    # Tiny symbolic stack evaluator of the known NumPy protocol-3 layout:
    # GLOBAL makes only a string marker, REDUCE only our own inert objects,
    # BUILD only validates state and reads dtype-checked raw array bytes.
    mark=object()
    stack,memo=[],{}
    out=np.zeros((END-FIRST,4),np.float64)
    total=0
    src=io.BytesIO(b); src.seek(off); del b
    for op,arg,_ in pickletools.genops(src):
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
                assert ver==1 and f is False and dtype.name=='c8' and dtype.order=='<'
                i,j=divmod(total,4)
                count=int(expected[i,j])
                assert shape==(count,4,104) and len(blob)==8*count*4*104
                if count and i>=FIRST:
                    a=np.abs(np.frombuffer(blob,dtype='<c8',count=4*104)).astype(np.float64)
                    rms2=np.mean(a*a)
                    assert np.isfinite(rms2) and rms2>0
                    out[i-FIRST,j]=0.5*np.log(rms2)
                total+=1
                if total==END*4:
                    return out
        else:
            raise ValueError(f'unexpected opcode {k}')
    raise ValueError('fixed prefix does not include all requested bins')
