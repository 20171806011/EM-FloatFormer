from collections import Counter
from datetime import datetime
import hashlib
import json
import sys
import zipfile
from pathlib import Path
import numpy as np

path = Path(sys.argv[1])
assert hashlib.sha256(path.read_bytes()).hexdigest() == '78eba432bbc6750a5549a0ef8cedd7128a749b5af46229f5e7e77146e0cd7d99'
raw = {}
with zipfile.ZipFile(path) as z:
    for f in sorted(z.namelist()):
        if '/stationary/' in f and f.endswith('.json'):
            name = Path(f).stem
            data = json.loads(z.read(f))
            block = []
            for time, row in sorted(data.items()):
                values = {}
                for rss, _, _, receiver in row['rx_data']:
                    if np.isfinite(rss) and not receiver.startswith('bus-'):
                        assert receiver not in values
                        values[receiver] = rss
                block.append((datetime.fromisoformat(time), values))
            assert len(block) >= 10
            raw[name] = block
names = sorted(set.intersection(*(set(v) for rows in raw.values() for _, v in rows)))
assert len(raw) == 13 and len(names) >= 3
episodes = {}
for k, rows in sorted(raw.items()):
    x = np.array([[v[n] for n in names] for _, v in rows])
    wire = np.rint(100*x[:8].mean(axis=0))
    assert np.max(np.abs(wire)) <= 32767
    wire = wire.astype('<i2').tobytes()
    means = np.frombuffer(wire, dtype='<i2')/100.
    z = x-means
    dt = np.array([(rows[j][0]-rows[j-1][0]).total_seconds() for j in range(9,len(rows))])
    episodes[k] = (z[9:],z[8:-1],dt,rows[0][0].strftime('%Y-%m-%d'))
dates = sorted({item[3] for item in episodes.values()})
m = len(names)
eye = np.eye(m, dtype=bool)

def fit(train, idx):
    sq = np.mean([np.mean(episodes[k][idx]**2, axis=0) for k in train],axis=0)[:,None]
    cov = np.mean([episodes[k][idx].T @ episodes[k][0] / len(episodes[k][0]) for k in train],axis=0)
    a = np.clip(np.divide(cov, sq, out=np.zeros_like(cov), where=sq>0),-1,1)
    score = a*a*sq-2*a*cov
    score[eye] = np.inf
    pick = np.argmin(score,axis=0)
    return a,pick

def eval_one(train, k):
    a,pick = fit(train,0)
    b,lagpick = fit(train,1)
    y,lag,_,_ = episodes[k]
    j = np.arange(m)
    def loss(yhat):
        return ((y-yhat)**2).mean(axis=0)
    draws = (y[:,None,:]-y[:,:,None]*a[None,:,:])**2
    draws[:,eye] = 0
    return {
        'loss': np.stack([loss(0),loss(y[:,pick]*a[pick,j]),loss(lag[:,pick]*a[pick,j]),
            loss(lag[:,lagpick]*b[lagpick,j]),draws.mean(axis=0).sum(axis=0)/(m-1)]),
        'source': [names[i] for i in pick], 'lag_source': [names[i] for i in lagpick]}

methods = ['cache_only','aligned','lag_same_fit','lag_refit','uniform_aligned']
def experiment(label, splits):
    out = [(k,eval_one(train,k)) for k,train in splits]
    all_losses = np.stack([e['loss'] for _,e in out])
    counts = np.array([len(episodes[k][0]) for k,_ in out])
    dts = np.concatenate([episodes[k][2] for k,_ in out])
    vals = all_losses.mean(axis=(0,2))
    per_method = dict(zip(methods,vals.tolist()))
    per_run = all_losses.mean(axis=2)
    return {
        'label':label, 'episode_count':len(out), 'record_count':int(counts.sum()),
        'target_forecasts':int(counts.sum())*m,
        'lag_seconds':dict(zip(['min','median','max'],np.quantile(dts,[0,.5,1]).tolist())),
        'episode_equal_mse':per_method,
        'record_equal_mse':dict(zip(methods,np.average(per_run,axis=0,weights=counts).tolist())),
        'mse_by_target':{name:dict(zip(methods,all_losses.mean(axis=0)[:,j].tolist())) for j,name in enumerate(names)},
        'aligned_better_episode_count':int((per_run[:,1]<per_run[:,0]).sum()),
        'aligned_pct_change_vs_cache':100*(vals[1]/vals[0]-1),
        'frozen_success':bool(vals[1]<min(vals[0],vals[2],vals[3]) and (per_run[:,1]<per_run[:,0]).sum()>len(out)/2),
        'episodes':[{ 'id':k,'date':episodes[k][3],'n':int(counts[i]),
            'mse':dict(zip(methods,per_run[i].tolist())),'source':e['source'],'lag_source':e['lag_source']} for i,(k,e) in enumerate(out)]}

assert dates == ['2022-04-25','2022-11-23']
ap,nov = [[k for k,e in episodes.items() if e[3]==d] for d in dates]
assert len(ap)==3 and len(nov)==10
report = {'receiver_ids':names,'bytes':2*m, 'experiments':[
    experiment('April to November',[(k,ap) for k in nov]),
    experiment('November to April',[(k,nov) for k in ap]),
    experiment('November leave episode out',[(k,[i for i in nov if i!=k]) for k in nov])]}
print(json.dumps(report,indent=2,sort_keys=True))
