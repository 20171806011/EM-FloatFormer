import hashlib
import json
from collections import Counter
from datetime import datetime
from pathlib import Path
import sys
import zipfile
import numpy as np

archive = Path(sys.argv[1])
assert hashlib.sha256(archive.read_bytes()).hexdigest() == '78eba432bbc6750a5549a0ef8cedd7128a749b5af46229f5e7e77146e0cd7d99'
classes = ((('TXA','walking',1),), (('TXA','walking',1),('TXB','driving',1)))
rows = []
campaign = {}
with zipfile.ZipFile(archive) as z:
    for name in ('no_tx','single_tx','two_tx'):
        d = json.loads(z.read(f'separated_data/all_data/{name}.json'))
        campaign[name] = dict(sorted(Counter(t[:10] for t in d).items()))
        if name == 'no_tx':
            continue
        for t,o in d.items():
            if not t.startswith('2022-04-25 14:'):
                continue
            fields = tuple(sorted((m.get('radio'),m.get('transport'),m.get('power')) for m in o['metadata']))
            if fields not in classes:
                continue
            target = classes.index(fields)
            ts = datetime.fromisoformat(t)
            fixed = {r:rss for rss,_,_,r in o['rx_data'] if not r.startswith('bus-') and np.isfinite(rss)}
            rows.append((ts.minute*60+ts.second,target,len(o['rx_data']),fixed))
rows.sort()
n = len(rows)
t = np.array([a for a,_,_,_ in rows])
y = np.array([a for _,a,_,_ in rows])
names = sorted(set.intersection(*(set(d) for *_,d in rows)))
assert len(set(t)) == n == 539 and len(names) == 8 and sum(y)==346
x = np.array([[d[r] for r in names] for *_,d in rows])
roster = np.array([[k,len(d)] for _,_,k,d in rows])
features = {'count_only':roster, 'max_rss':x.max(axis=1,keepdims=True), 'absolute_rss':x, 'relative_rss':x-x.mean(axis=1,keepdims=True)}
methods = [*features,'clock_only']
block = t//360
run = np.cumsum(np.r_[True,y[1:]!=y[:-1]])

def predict(train,test,F):
    A,B = F[train],F[test]
    sd = A.std(axis=0)
    mu = A.mean(axis=0)
    sd = np.where(sd>1e-12,sd,1)
    A = np.column_stack([np.ones(len(A)),(A-mu)/sd])
    B = np.column_stack([np.ones(len(B)),(B-mu)/sd])
    yt = y[train]
    weights = .5/np.bincount(yt)[yt]
    D = .1*np.eye(A.shape[1])
    D[0,0] = 0
    coeff = np.linalg.solve(A.T @ (A*weights[:,None])+D,A.T @ (weights*yt))
    return (B @ coeff >= .5).astype(int)

def metrics(p,test):
    cm = [[int(np.sum((y[test]==a)&(p[test]==b))) for b in (0,1)] for a in (0,1)]
    recalls = [c[i]/sum(c) if sum(c) else None for i,c in enumerate(cm)]
    recalls_available = [r for r in recalls if r is not None]
    return {'n':len(test),'confusion':cm,'recall':recalls,'accuracy':float(np.mean(p[test]==y[test])),
        'balanced_accuracy':sum(recalls_available)/2 if len(recalls_available)==2 else None}

def experiment(splits):
    preds = {m:np.full(n,-1) for m in methods}
    for train,test in splits:
        assert not np.intersect1d(train,test).size and np.all(np.bincount(y[train],minlength=2)>0)
        assert np.all(preds['clock_only'][test]==-1)
        preds['clock_only'][test] = y[train[np.abs(t[test,None]-t[train]).argmin(axis=1)]]
        for m,F in features.items():
            preds[m][test]=predict(train,test,F)
    assert all(np.all(p>=0) for p in preds.values())
    return {m:{**metrics(p,np.arange(n)),
        'block':[{'minute':int(b)*6, **metrics(p,np.where(block==b)[0])} for b in sorted(set(block))],
        'run_equal_recall':[float(np.mean([np.mean(p[run==i]==a) for i in set(run[y==a])])) for a in (0,1)]
        } for m,p in preds.items()}

rng = np.random.default_rng(20261208)
fold = np.full(n,-1)
for a in (0,1):
    q = rng.permutation(np.where(y==a)[0])
    fold[q] = np.arange(len(q))%5
random = experiment([(np.where(fold!=i)[0],np.where(fold==i)[0]) for i in range(5)])
blocked = experiment([(np.where((t < b*360-60) | (t >= (b+1)*360+60))[0],np.where(block==b)[0]) for b in sorted(set(block))])
prim = blocked['absolute_rss']['balanced_accuracy']
summary = dict(archive_counts=campaign,fixed_receiver_ids=names,label_counts=np.bincount(y).tolist(),random=random,blocked=blocked,
    frozen_positive=prim >= .70 and prim >= .05+max(blocked[m]['balanced_accuracy'] for m in ('count_only','clock_only')))
print(json.dumps(summary,indent=2,sort_keys=True))
