"""Reproduce the cf12 held-array experiment; Python >=3.10, NumPy."""
import pathlib, struct, json, csv, hashlib
import numpy as np
from fetch import D, NW, STRIDE, W, N
ARRAYS=[[4,1,11,13,20,3,5,9],[16,10,22,15,18],[2,0,7,8,23,21],[6,19,14,17,12]]
assert sorted(sum(ARRAYS,[]))==list(range(24))
def var(b,i):
    x=0
    for s in range(0,70,7):
        v=b[i]; i+=1; x|=(v&127)<<s
        if v<128: return x,i
    raise ValueError('bad varint')
def fields(b):
    i=0
    while i<len(b):
        t,i=var(b,i); k,w=t>>3,t&7
        if w==0: v,i=var(b,i)
        elif w==2:
            n,i=var(b,i); v=b[i:i+n]; i+=n
            assert len(v)==n
        elif w in (1,5):
            n={1:8,5:4}[w]; v=b[i:i+n]; i+=n
        else: raise ValueError(w)
        yield k,v
def field(b,k):
    v=[x for kk,x in fields(b) if kk==k]
    assert len(v)==1,(k,len(v))
    return v[0]
TAB=[]
for i in range(256):
    a=i
    for _ in range(8): a=(a>>1)^(0x82F63B78 if a&1 else 0)
    TAB.append(a)
def masked(b):
    x=0xffffffff
    for c in b: x=(x>>8)^TAB[(x^c)&255]
    x^=0xffffffff
    return (((x>>15)|(x<<17))+0xa282ead8)&0xffffffff
def decode(frame):
    n,headcrc=struct.unpack_from('<QI',frame)
    assert n+16==len(frame) and masked(frame[:8])==headcrc and masked(frame[12:-4])==struct.unpack_from('<I',frame,len(frame)-4)[0]
    feats={}
    for k,m in fields(field(frame[12:-4],1)):
        assert k==1
        feats[field(m,1).decode()]=field(m,2)
    tensor=field(field(feats['csi'],1),1)
    assert field(tensor,1)==1
    assert [field(dim,1) for k,dim in fields(field(tensor,2)) if k==2]==[24,1024,2]
    csi=np.frombuffer(field(tensor,4),dtype='<f4').reshape(24,1024,2).astype(np.float64)
    t=struct.unpack('<f',field(field(feats['time'],2),1))[0]
    power=(csi*csi).sum(axis=2)
    vals=[float(10*np.log10(power[a].mean())) for a in ARRAYS]
    assert np.isfinite([t]+vals).all()
    return [t]+vals
def metrics(x):
    return {'mse':float(np.mean(x*x)),'rmse':float(np.sqrt(np.mean(x*x))), 'per_window_mse':np.mean(x*x,axis=1).tolist(),'local_centered_mse':float(np.mean((x-x.mean(axis=1,keepdims=True))**2))}
def main():
    raws=[]; ranges=json.loads((D/'ranges.json').read_text())
    for j in range(NW):
        row=ranges[j]; b=(D/'raw'/f'w{j:02}.bin').read_bytes()
        assert hashlib.sha256(b).hexdigest()==row['sha256']
        assert row['first_record']==(2*j+1)*N//(2*NW)
        vv=[decode(b[i:i+STRIDE]) for i in range(0,len(b),STRIDE)]
        assert len(vv)==W
        raws.append(vv)
    d=np.array(raws)
    with (D/'windows.csv').open('w',newline='') as f:
        wt=csv.writer(f,lineterminator='\n'); wt.writerow(['window','record','time_s','A_rel_dB','B_rel_dB','C_rel_dB','D_rel_dB'])
        for j,arr in enumerate(d):
            for k,obs in enumerate(arr): wt.writerow([j,ranges[j]['first_record']+k]+obs.tolist())
    X,Y=d[:,:,1:4],d[:,:,4]
    n=NW//2; ts=d[:,:,0]
    def split(its,ivs):
        tr,yt=X[its].reshape(-1,3),Y[its].reshape(-1)
        te,y=X[ivs],Y[ivs]; mu,s=tr.mean(0),tr.std(0)
        z=(tr-mu)/s
        w=np.linalg.solve(z.T@z+len(yt)*np.eye(3),z.T@(yt-yt.mean()))
        def predict(x):return yt.mean()+((x-mu)/s)@w
        rev=np.empty_like(te)
        for j,v in enumerate(ts[ivs]):
            order=np.argsort(v,kind='stable'); rev[j,order]=te[j,order[::-1]]
        preds={'mean':np.full_like(y,yt.mean()),'offset':te.mean(2)+(yt.mean()-tr.mean()),'ridge':predict(te),'ridge_next_window':predict(np.roll(te,-1,axis=0)),'ridge_file_reverse':predict(te[:,::-1,:]),'ridge_time_reverse':predict(rev)}
        return {'training_windows':its.tolist(),'test_windows':ivs.tolist(),'n_train':len(yt),'n_test':y.size,'ridge_slopes_on_standardized_inputs':w.tolist(),'train_target_mean':yt.mean(),'metrics':{k:metrics(a-y) for k,a in preds.items()}}
    order=np.argsort(ts.mean(1)); assert np.array_equal(order,np.arange(NW-1,-1,-1))
    assert np.all(ts[order[:-1]].max(1)<ts[order[1:]].min(1))
    res={'timestamps_strictly_increasing_in_each_file_window':bool(np.all(np.diff(ts,axis=1)>0)),'timestamp_min_max_by_window':np.stack([ts.min(1),ts.max(1)],1).tolist(),'chronological_order_of_file_windows':order.tolist(),'unique_record_timestamps':len(np.unique(ts)),'file_first_to_file_last':split(np.arange(n),np.arange(n,NW)),'chronologically_forward':split(np.arange(n,NW),np.arange(n))}
    print(json.dumps(res,indent=2))
    (D/'results.json').write_text(json.dumps(res,indent=2)+'\n')
if __name__=='__main__': main()
