"""Pinned two-run classical replay of Wadhia et al.; Python 3.10+, numpy. No GPU.
python replay.py [--cache LOCAL_INPUT_DIRECTORY]
Fetches ~2.7 MB on first use. Data not redistributed. Uses only published labels.
"""
import argparse, hashlib, io, json, pathlib, urllib.parse, urllib.request
import numpy as np

COMMIT = '3738ca280fff50a8e3a1d02cea26d3e143f234a7'
BASE = 'https://raw.githubusercontent.com/aspects-quantum/equilibrium-clock-public/' + COMMIT + '/data/0%20bias/'
BLOBS = {
    "5197/B-V-K3/M.npy": "9c1163695cbd42a788a67d7177f2a87f211ea802",
    "5197/B-V-K3/lr_t.npy": "df4be36db7edfab4001a122b1fd51daf5b030b6f",
    "5197/B-V-K3/rl_t.npy": "e1b71b040f3b1ca66592977716fd7a9dd003b5c9",
    "5197/B-V-K3/time.npy": "3b12c7f71bdb04392f781149eb07733e887c7bf2",
    "5198/B-V-K3/lr_t.npy": "15ecfdc26f4703cf72462091d9854648025a91ab",
    "5198/B-V-K3/rl_t.npy": "6b4f7e2b0d8d64955d72e364b43c76b37ba4abf5",
    "5198/B-V-K3/states.npy": "871f70a703271b873068e73f996d09f6edb6c05f",
    "5198/B-V-K3/time.npy": "af8243ad450c051ea56138ecb1ef255679c4d1d0",
    "5197/PCA--K3/M.npy": "874c93607b2aaeb7184f38caf18710a51248af56"
}
p = argparse.ArgumentParser()
p.add_argument('--cache', type=pathlib.Path)
args = p.parse_args()
def get(key):
    dest = args.cache / key if args.cache is not None else None
    if dest is not None and dest.exists():
        data = dest.read_bytes()
    else:
        with urllib.request.urlopen(BASE + urllib.parse.quote(key), timeout=30) as res:
            data = res.read(1000001)
        assert len(data) <= 1000000
        if dest is not None:
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(data)
    oid = hashlib.sha1(b'blob '+str(len(data)).encode('ascii')+b'\0'+data).hexdigest()
    assert oid == BLOBS[key], (key,oid)
    return np.load(io.BytesIO(data), allow_pickle=False)
def read_file(idx, name, ch='B-V-K3'): return get(f'{idx}/{ch}/{name}.npy')
def primary_weights(ch): return -1/np.diag(read_file(5197,'M',ch))
w1, w2 = primary_weights('B-V-K3'), primary_weights('PCA--K3')
train_time = read_file(5197,'time')
training_N = len(read_file(5197,'lr_t')) - len(read_file(5197,'rl_t'))
nu = training_N / (train_time[-1]-train_time[0])
state,t = read_file(5198,'states'), read_file(5198,'time')
lr,rl = read_file(5198,'lr_t'), read_file(5198,'rl_t')
assert set(state)=={0,1,2} and len(state)==len(t) and np.all(np.diff(t)>0)
dt = t[1]-t[0] # acquisition cadence, not a fitted exit rate
def block(a,b):
    i,j = np.searchsorted(t,[a,b],side='left')
    samples = state[i:j]
    visit = samples[np.r_[True,samples[1:] != samples[:-1]]]
    # streaming counter only retains current label and three growing integers
    c = [0,0,0]; prev = None
    for z in samples:
        if z != prev: c[z] += 1
        prev = z
    ne = int(np.count_nonzero((a<=lr)&(lr<b))-np.count_nonzero((a<=rl)&(rl<b)))
    weights = (w1,w2,w1+dt)
    pred = [float(np.dot(c,w)) for w in weights]
    delta = max(abs(float(sum(float(w[z]) for z in visit))-v) for v,w in zip(pred,weights))
    return dict(a=a,b=b,n=c,eq=pred[0],alt=pred[1],emp=pred[2],net=ne,netT=float(ne/nu),err=delta)
def main():
    blocks = [block(a,a+60) for a in range(0,int(t[-1]//60)*60,60)]
    metrics={}
    for name in ['eq','emp','alt','netT']:
        estimate = np.array([z[name] for z in blocks])
        metrics[name] = dict(mean=float(estimate.mean()),mae=float(np.abs(estimate-60).mean()),rmse=float(np.sqrt(np.mean((estimate-60)**2))))
    # First lexicographic net collision across 30- and 60-s windows in a fixed alternating partition
    alt = [r for a in range(0,int(t[-1]//90)*90,90) for r in (block(a,a+30),block(a+30,a+90))]
    first = next(([x,y] for i,x in enumerate(alt) for y in alt[i+1:] if x['b']-x['a']!=y['b']-y['a'] and x['net']==y['net']),None)
    out = dict(w=w1.tolist(),w2=w2.tolist(),dt=float(dt),nTrain=training_N,trainDur=float(train_time[-1]-train_time[0]),nu=float(nu),testDur=float(t[-1]-t[0]),signedTestNet=len(lr)-len(rl),blocks=len(blocks),maxErr=max(z['err'] for z in blocks),netZero=sum(z['net']==0 for z in blocks),metrics=metrics,pair=first)
    same = next(([x,y] for i,x in enumerate(blocks) for y in blocks[i+1:] if x['net']==y['net']),None)
    out['sameDurationPair'] = same
    out['test_samples'] = len(t)
    out['train_dt'] = float(train_time[1]-train_time[0])
    out['heldout_unused_tail'] = float(t[-1]-60*len(blocks))
    assert same[0]['n']==[189,117,99] and same[1]['n']==[216,146,91] and same[0]['net']==0
    assert len(blocks)==31 and out['maxErr']<2e-12 and training_N==-14
    assert first[0]['n']==[92,59,52] and first[1]['n']==[170,115,86]
    assert abs(metrics['emp']['mae']-12.294037217347983)<1e-8
    print(json.dumps(out, indent=2, sort_keys=True))
if __name__=='__main__': main()

