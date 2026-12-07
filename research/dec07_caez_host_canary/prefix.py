"""Decode a *fixed* NPZ initial DEFLATE range without pickle execution."""
import hashlib
import pathlib
import pickletools
import struct
import zlib
import numpy as np
from extract import IDENTITY

INTERVAL = {1: (4096,8192), 2: (12288,16384)}
EXTENSION_SHA = "cc80947985dd17454d2eebd46453d4c07fb9a5449310abe48077f068ebc6f2f4"
EXTENSION_END = 734003200
LAST_END = 996147200
LAST_SHA = "b1c9e2c77c5757c2fbfed36172a9b0f127ea45a13b596bab292509f63ecadd58"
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

class Inflate:
    def __init__(self, files):
        self.d=zlib.decompressobj(-15)
        self.source=self.chunks(files)
        self.buf=b''
        self.cursor=0
        self.pos=0
        self.inflated=0
    def chunks(self,files):
        for path,offset in files:
            with path.open('rb') as f:
                f.seek(offset)
                while b:=f.read(262144):
                    yield b
    def more(self):
        b=next(self.source,b'')
        if not b: return False
        d=self.d.decompress(b)
        self.inflated+=len(d)
        assert self.inflated<1300000000
        self.buf=self.buf[self.cursor:]+d
        self.cursor=0
        return True
    def read(self,n):
        assert 0<=n<16000000
        while len(self.buf)-self.cursor<n:
            if not self.more(): break
        v=self.buf[self.cursor:self.cursor+n]
        self.cursor+=len(v)
        self.pos+=len(v)
        return v
    def readline(self):
        i=self.buf.find(b'\n',self.cursor)
        while i<0 and self.more():
            i=self.buf.find(b'\n',self.cursor)
        return self.read(len(self.buf)-self.cursor if i<0 else i+1-self.cursor)
    def tell(self):
        return self.pos

def verify_range(path,a,z,size,tag,digest):
    hdr=path.with_suffix('.hdr').read_text().lower().splitlines()
    assert any(line in ('http/2 206 ', 'http/2 206', 'http/1.1 206 partial content') for line in hdr)
    assert f'content-range: bytes {a}-{z-1}/{size}' in hdr and f'etag: {tag}' in hdr
    assert path.stat().st_size==z-a
    with path.open('rb') as f:
        assert hashlib.file_digest(f,'sha256').hexdigest()==digest

def payload(folder, week, expected):
    folder=pathlib.Path(folder)
    path=folder/f'prefix-{week}'
    FIRST,END=INTERVAL[week]
    size,tag=IDENTITY[week]
    BYTES=LENGTHS[week]
    verify_range(path,0,BYTES,size,tag,SHA[week])
    with path.open('rb') as f:
        h=f.read(30)
        assert h[:4]==b'PK\x03\x04' and struct.unpack_from('<H',h,8)[0]==8
        n,e=struct.unpack_from('<HH',h,26)
        assert f.read(n)==b'csi_bins.npy'
    files=[(path,30+n+e)]
    if week==2:
        p=folder/'extension-2'
        q=folder/'extension-last'
        verify_range(p,BYTES,EXTENSION_END,size,tag,EXTENSION_SHA)
        verify_range(q,EXTENSION_END,LAST_END,size,tag,LAST_SHA)
        files.extend(((p,0),(q,0)))
    src=Inflate(files)
    assert src.read(8)==b'\x93NUMPY\x01\x00'
    h=src.read(struct.unpack('<H',src.read(2))[0])
    assert b"'descr': '|O'" in h and b"'fortran_order': False" in h
    # Tiny symbolic stack evaluator of the known NumPy protocol-3 layout:
    # GLOBAL makes only a string marker, REDUCE only our own inert objects,
    # BUILD only validates state and reads dtype-checked raw array bytes.
    mark=object()
    stack,memo=[],{}
    out=np.full((END-FIRST,4,2),np.nan,np.float64)
    total=0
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
                    count2=min(count,2)
                    a=np.abs(np.frombuffer(blob,dtype='<c8',count=count2*4*104)).astype(np.float64)
                    rms2=np.mean(a.reshape(count2,-1)**2,axis=1)
                    assert np.isfinite(rms2).all() and (rms2>0).all()
                    out[i-FIRST,j,:count2]=0.5*np.log(rms2)
                total+=1
                if total==END*4:
                    return out
        else:
            raise ValueError(f'unexpected opcode {k}')
    raise ValueError('fixed prefix does not include all requested bins')
