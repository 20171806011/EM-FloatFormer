"""Decode a *fixed* NPZ initial DEFLATE range without pickle execution."""
import hashlib
import pathlib
import pickletools
import struct
import zlib
import numpy as np
from extract import IDENTITY

N = 1792
BYTES = 100663296
SHA = {
    1: 'f601eec68060f204cb5d1e52f421e7cccc50dee505aec65c3e7da75a0743fd9b',
    2: '08864a3e477cbbfd709bc8f3c07b5c4fdc172c56b2fed334ee7d6ba52d46acaf',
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
    size,tag=IDENTITY[week]
    assert 'http/2 206 ' in hdr or 'http/2 206' in hdr or 'http/1.1 206 partial content' in hdr
    assert f'content-range: bytes 0-{BYTES-1}/{size}' in hdr and f'etag: {tag}' in hdr
    raw=path.read_bytes()
    assert len(raw)==BYTES and hashlib.sha256(raw).hexdigest()==SHA[week]
    assert raw[:4]==b'PK\x03\x04' and struct.unpack_from('<H',raw,8)[0]==8
    n,e=struct.unpack_from('<HH',raw,26)
    assert raw[30:30+n]==b'csi_bins.npy'
    d=zlib.decompressobj(-15)
    b=d.decompress(memoryview(raw)[30+n+e:], 135*1024*1024)
    assert b[:8]==b'\x93NUMPY\x01\x00'
    off=10+struct.unpack_from('<H',b,8)[0]
    assert b"'descr': '|O'" in b[:off]
    assert b"'fortran_order': False" in b[:off]
    # Tiny symbolic stack evaluator of the known NumPy protocol-3 layout:
    # GLOBAL makes only a string marker, REDUCE only our own inert objects,
    # BUILD only validates state and reads dtype-checked raw array bytes.
    mark=object()
    stack,memo=[],{}
    out=np.zeros((N,4,4,104),np.complex64)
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
                assert ver==1 and f is False and dtype.name=='c8' and dtype.order=='<'
                i,j=divmod(total,4)
                count=int(expected[i,j])
                assert shape==(count,4,104) and len(blob)==8*count*4*104
                if count: out[i,j]=np.frombuffer(blob,dtype='<c8',count=4*104).reshape(4,104)
                total+=1
                if total==N*4:
                    return out
        else:
            raise ValueError(f'unexpected opcode {k}')
    raise ValueError('fixed prefix does not include all requested bins')
