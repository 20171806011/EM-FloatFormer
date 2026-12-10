"""Strict TFRecord pair receipts for a 2 x 2 x 2 CSI cube. No TensorFlow required.

Length/payload framing and protobuf tensor decoding follow the technique in the
pinned EM-FloatFormer cf12 score.py (2d67f0cb), adapted to the 21-antenna schema.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import struct
import numpy as np

ROOT=Path(__file__).resolve().parent
MAN=json.loads((ROOT/'source.json').read_bytes())
RAW=ROOT/'raw'
PAIRS={'A':(10,12),'B':(14,9),'C':(0,6),'D':(15,11)}
BIN=(-128,128)
M=MAN['record_bytes']; W=MAN['window_records']; NW=MAN['windows']
PRESENCE_GUARD=.02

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

def frame_read(frame,arrays):
    n,hcrc=struct.unpack_from('<QI',frame)
    assert n+16==len(frame) and crc(frame[:8])==hcrc
    payload=frame[12:-4]
    assert crc(payload)==struct.unpack('<I',frame[-4:])[0]
    feats={}
    for k,m in fields(field(payload,1)):
        assert k==1
        f=field(m,1).decode()
        assert f not in feats
        feats[f]=field(m,2)
    csi=field(field(feats['csi'],1),1)
    assert field(csi,1)==1
    dims=[field(v,1) for k,v in fields(field(csi,2)) if k==2]
    assert dims == MAN['tensors_shape']
    # Only the allowed channel indices are evaluated numerically, even though
    # independent framing/CRC validation necessarily covers every byte.
    cube=np.frombuffer(field(csi,4),dtype='<f4').reshape(*dims)
    t=struct.unpack('<f',field(field(feats['time'],2),1))[0]
    assert np.isfinite(t)
    visible={}
    for a in arrays:
        x=cube[list(PAIRS[a])].astype(np.float64)
        z=x[:,:,0]+1j*x[:,:,1]
        assert np.isfinite(z).all()
        rms=np.sqrt(np.mean(abs(z)**2,axis=1))
        bins=z[:,[b%1024 for b in BIN]]
        ok=bool(np.all(abs(bins)>=PRESENCE_GUARD*rms[:,None]) and np.all(abs(bins)>0))
        visible[a]=(bins,ok)
    return t,sha256(payload).hexdigest(),visible

def unit(x):
    return complex(x/abs(x)) if abs(x)>1e-12 else 1+0j
def as_pair(z):
    return [z.real,z.imag]
def cube_of(pair0,pair1,alternate=False):
    x,xok=pair0
    y,yok=pair1
    if not (xok and yok): return None
    # Axis order: [antenna 1/2, k0/k1]; then temporal difference.
    if alternate:
        ratio=lambda z:(z[0,1]/z[1,1])/(z[0,0]/z[1,0])
        return unit(ratio(y)/ratio(x))
    # Work on unit phases first to avoid amplitude underflow.
    x=x/abs(x); y=y/abs(y)
    cm=lambda z:z[0,1]*z[1,0]*z[0,0].conjugate()*z[1,1].conjugate()
    return unit(cm(y)*cm(x).conjugate())

def get_offsets():
    # Scorer-only numerical invariant control; never an absolute phase label.
    p=RAW/'publisher_offsets.json'
    data=p.read_bytes()
    assert sha256(data).hexdigest()==MAN['offsets_sha256']
    obj=json.loads(data)
    assert len(obj['cpo'])==len(obj['sto'])==21
    c=np.array(obj['cpo'])[:,None]
    s=np.array(obj['sto'])[:,None]
    corr=np.exp(1j*(c+2*np.pi*s*(512+np.array(BIN))[None,:]/1024))
    return corr,sha256(p.read_bytes()).hexdigest()

def extract(root,mode):
    expected=json.loads((ROOT/'range_manifest.json').read_bytes())
    assert len(expected)==len(MAN['parents'])*NW
    test_parent={'cf14','cf15'}
    use=[r for r in expected if mode!='scorer' or r['parent'] in test_parent]
    assert len(set((r['parent'],r['window']) for r in use))==len(use)
    if mode=='scorer':offsets,offsetsha=get_offsets()
    windows=[]; data=[]; correction_delta=[]; formula_delta=[]; seen={}
    for r in use:
        name=r['parent']; j=r['window']
        addr=(2*j+1)*MAN['parents'][name]['point_count']//(2*NW)
        assert r['first_record']==addr and r['byte_start']==addr*M
        assert r['byte_end']==(addr+W)*M-1
        b=(RAW/f'{name}-{j}.bin').read_bytes()
        assert len(b)==M*W and sha256(b).hexdigest()==r['sha256']
        arrays=('D',) if mode=='scorer' else ('A','B','C','D') if name=='cf13' else ('A','B','C')
        rec=[(addr+i,*frame_read(b[i*M:(i+1)*M],arrays)) for i in range(W)]
        for x in rec:
            key=x[1]
            parent_seen=seen.setdefault(name,set())
            assert key not in parent_seen
            parent_seen.add(key)
        reversals=sum(a[1]>=b[1] for a,b in zip(rec,rec[1:]))
        rec.sort(key=lambda x:x[1])
        windows.append({'parent':name,'window':j,'first_time':rec[0][1],'last_time':rec[-1][1],
                        'file_nonincreasing_steps':reversals})
        for p in range(W//2):
            o0,t0,sha0,d0=rec[2*p]
            o1,t1,sha1,d1=rec[2*p+1]
            assert t1>t0
            uid={'parent':name,'window':j,'pair':p,'ordinals':[o0,o1],'times':[t0,t1],
                 'packet_sha256':[sha0,sha1]}
            # This identity is receipt metadata, not a model input.
            g={}
            for a in arrays:
                ans=cube_of(d0[a],d1[a])
                g[a]=None if ans is None else as_pair(ans)
                if mode=='scorer' and ans is not None:
                    ind=cube_of(d0[a],d1[a],alternate=True)
                    c=offsets[list(PAIRS[a])]
                    calibrated=cube_of((d0[a][0]*c,True),(d1[a][0]*c,True))
                    formula_delta.append(abs(ans-ind))
                    correction_delta.append(abs(ans-calibrated))
            data.append({'id':uid,'cubes':g})
    for parent in seen:
        ordered=sorted((w for w in windows if w['parent']==parent),key=lambda w:w['first_time'])
        assert all(a['last_time']<b['first_time'] for a,b in zip(ordered,ordered[1:]))
    root.mkdir(parents=True,exist_ok=True)
    file=root/('visible.json' if mode=='visible' else 'sealed.json')
    output={'windows':windows,'pairs':data}
    if mode=='scorer':
        output.update({'publisher_offsets_sha256':offsetsha,
                       'max_calibrated_cube_difference':max(correction_delta,default=0.),
                       'max_independent_ratio_difference':max(formula_delta,default=0.)})
    file.write_text(json.dumps(output,sort_keys=True,separators=(',',':'))+'\n')
    print(mode, len(data),sha256(file.read_bytes()).hexdigest())

def main():
    p=argparse.ArgumentParser()
    p.add_argument('mode',choices=['visible','scorer'])
    p.add_argument('out',type=Path)
    args=p.parse_args()
    if args.mode=='scorer':
        # The referee is gated on an existing prediction receipt, not its values.
        # Prediction process never imports this extractor and has no raw argument.
        assert (args.out/'predictions.json').is_file()
    extract(args.out,args.mode)
if __name__=='__main__':main()
