"""CF1x extraction stages.

blind opens numeric values of CF13 calibration and older held prefixes only;
candidates opens only the two spatial candidate fingerprints after commit;
truth opens only the held independent target/age after commit.
"""
import argparse
from hashlib import sha256
import math
from pathlib import Path
import numpy as np
from common import ARMS,CAL,HOLD,PAIRS,ROOT,digest,export,load
from wire import features,scalar,tensor

S=load(ROOT/'source.json')
RAW=ROOT/'raw'
M=S['record_bytes']; W=S['window_records']; NW=S['windows']
K=np.concatenate([np.arange(a,a+128) for a in (-384,-256,-128,1,129,257)])%1024

def radio(f,need_snr):
    cube=tensor(f,'csi',tuple(S['tensors_shape']),'<f4',1)
    quality=tensor(f,'snr',(21,),'<f4',1) if need_snr else None
    out={}
    for a in ARMS:
        ants=np.array(PAIRS[a])
        x=cube[ants[:,None],K[None,:]].astype(np.float64)
        z=x[:,:,0]+1j*x[:,:,1]
        if not np.isfinite(z).all():
            raise ValueError('nonfinite CSI')
        den=abs(z[0])**2+abs(z[1])**2
        s=np.divide(2*z[0]*z[1].conj(),den,out=np.zeros_like(z[0]),where=den>0.)
        ss=s.reshape(6,128).mean(axis=1)
        item={'h':np.column_stack((ss.real,ss.imag)).ravel().tolist()}
        if need_snr:
            q=quality[ants].astype(np.float64)
            if not np.isfinite(q).all():
                raise ValueError('nonfinite SNR')
            item['snr_reported']=math.fsum(q.tolist())/2
        out[a]=item
    return out

def i_truth(f):
    t=tensor(f,'pos-tachy',(3,),'<f8',2)
    age=scalar(f,'gt-interp-age-tachy')
    return {'x':float(t[0]) if np.isfinite(t).all() else None,
            'age':float(age) if math.isfinite(age) else None}

def extract(mode,out):
    manifest=load(ROOT/'range_manifest.json')
    if {(r['parent'],r['window']) for r in manifest}!={(n,j) for n in S['parents'] for j in range(NW)} or len(manifest)!=len(S['parents'])*NW:
        raise ValueError('malformed locked range manifest')
    result={'windows':[],'episodes':[]}
    seen={}
    for r in manifest:
        parent,j=r['parent'],r['window']
        if mode!='blind' and parent==CAL: continue
        addr=(2*j+1)*S['parents'][parent]['point_count']//(2*NW)
        assert r['first_record']==addr and (r['byte_start'],r['byte_end'])==(addr*M,(addr+W)*M-1)
        data=(RAW/f'{parent}-{j}.bin').read_bytes()
        assert len(data)==M*W and sha256(data).hexdigest()==r['sha256']
        rec=[]
        for i in range(W):
            payload,f=features(data[i*M:(i+1)*M])
            t=scalar(f,'time')
            times=seen.setdefault(parent,set())
            if not math.isfinite(t) or t in times: raise ValueError('nonunique/nonfinite timestamp')
            times.add(t)
            rec.append((t,addr+i,sha256(payload).hexdigest(),f))
        rev=sum(a[0]>=b[0] for a,b in zip(rec,rec[1:]))
        rec.sort(key=lambda x:x[0])
        result['windows'].append({'parent':parent,'window':j,'first_time':rec[0][0],
                                  'last_time':rec[-1][0],'file_nonincreasing_steps':rev})
        for p in range(0,W,4):
            block=rec[p:p+4]
            ts=[x[0] for x in block]
            if not 0. < ts[-1]-ts[-2]:
                raise ValueError('invalid receipt timing gap')
            uid={'parent':parent,'window':j,'episode':p//4,'ordinals':[x[1] for x in block],
                 'times':ts,'packet_sha256':[x[2] for x in block]}
            obj={'id':uid}
            if mode=='blind':
                obj['old']=[radio(x[3],True) for x in block[:3]]
                if parent==CAL:
                    obj['new']=radio(block[-1][3],False)
                    obj['truth']=[i_truth(x[3]) for x in block]
            elif mode=='candidates':
                obj['new']=radio(block[-1][3],False)
            else:
                obj['truth']=i_truth(block[-1][3])
            result['episodes'].append(obj)
    for n in seen:
        windows=sorted((w for w in result['windows'] if w['parent']==n),key=lambda w:w['first_time'])
        assert all(a['last_time']<b['first_time'] for a,b in zip(windows,windows[1:]))
    if mode=='blind':
        w=result['windows']
        assert max(x['last_time'] for x in w if x['parent']==CAL)<min(x['first_time'] for x in w if x['parent'] in HOLD)
    out.mkdir(parents=True,exist_ok=True)
    h=export(out/f'{mode}.json',result)
    print(mode,len(result['episodes']),h)

def validate_commit(out,commit):
    if not commit or len(commit)!=64 or digest(out/'forecasts.json')!=commit:
        raise ValueError('unseal requires existing committed forecast SHA-256')
    f=load(out/'forecasts.json')
    if f['blind_sha256']!=digest(out/'blind.json') or f['book_sha256']!=digest(out/'book.json'):
        raise ValueError('book or original blind view no longer matches its commitment')

def main():
    p=argparse.ArgumentParser()
    p.add_argument('mode',choices=['blind','candidates','truth'])
    p.add_argument('out',type=Path)
    p.add_argument('--commit')
    a=p.parse_args()
    if a.mode!='blind':
        validate_commit(a.out,a.commit)
    extract(a.mode,a.out)

if __name__=='__main__':
    main()
