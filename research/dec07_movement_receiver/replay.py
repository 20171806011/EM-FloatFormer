"""Cross-environment one-follow-up receiver replay. Emits aggregates only."""
import hashlib
from fractions import Fraction
import json
from pathlib import Path
import sys
from zipfile import ZipFile
import numpy as np

DIGEST = "c657ee8635275145b11c9e4ed3b4647b876f8acb638e61e7b1a6a18f27e0472a"
PROTO = "ad32d799504904a34a16330fa118bb7c0fc705d0f37bc4dd6fa1df4517dee3c1"
ROUTES = [(i, j) for i in range(4) for j in range(4)]
PRIMARY = [ROUTES.index((0,j)) for j in (1,2,3)]
def load(path):
    assert hashlib.sha256(Path(path).read_bytes()).hexdigest() == DIGEST
    with ZipFile(path) as z:
        def array(name):
            with z.open(name) as f:
                return np.loadtxt(f, delimiter=",")
        labels = dict(array("dataset/MovementAAL_target.csv").astype(int))
        groups = dict(array("groups/MovementAAL_DatasetGroup.csv").astype(int))
        assert labels.keys() == groups.keys() and len(labels) == 314
        assert set(labels.values()) == {-1,1} and set(groups.values()) == {1,2,3}
        records = [(array(f"dataset/MovementAAL_RSS_{i}.csv"),labels[i],groups[i])
                   for i in sorted(labels)]
    assert sum(len(z) for z,_,_ in records) == 13197
    return records

def features(block):
    h = block.shape[1]//2
    return np.stack([block.mean(axis=1),block.std(axis=1),
                     block[:,:h].mean(axis=1),block[:,h:].mean(axis=1),
                     block[:,-1]-block[:,0]],axis=-1)

def fit(x,y):
    mu = x.mean(axis=0)
    sd = np.maximum(x.std(axis=0),1e-6)
    xt = (x-mu)/sd
    intercept = y.mean(axis=0)
    coeff = np.linalg.solve(xt.T@xt+4*np.eye(x.shape[1]),xt.T@(y-intercept))
    return lambda z: (z-mu)/sd@coeff+intercept

def replay(records):
    packed = [(a[:24],y,g) for a,y,g in records if len(a)>=24]
    x = np.stack([a for a,_,_ in packed])
    y = np.array([y for _,y,_ in packed])
    g = np.array([g for _,_,g in packed])
    old, new = features(x[:,:16,:]), features(x[:,16:,:])
    pairs = [np.concatenate([old[:,i],new[:,j]],axis=1) for i,j in ROUTES]
    def correct(train,test):
        pred = np.stack([fit(p[train],y[train])(p[test]) for p in pairs],axis=1)
        return (pred>0)==(y[test,None]>0)
    def frac(a,b):
        return str(Fraction(int(a),int(b)))
    out = []
    for hold in sorted(set(g)):
        train = g!=hold
        test = ~train
        oof = np.zeros((len(y),len(ROUTES)),dtype=bool)
        for inner in sorted(set(g[train])):
            oof[g==inner] = correct(train&(g!=inner),g==inner)
        seen = oof[train]
        primary = seen[:,PRIMARY].sum(axis=0)
        fixed = int(primary.argmax())
        broad = int(seen.sum(axis=0).argmax())
        choose = fit(old[train,0],seen[:,PRIMARY].astype(float))
        action = choose(old[test,0]).argmax(axis=1)
        hits_full = correct(train,test)
        hits = hits_full[:,PRIMARY]
        n = int(test.sum())
        chosen = hits[np.arange(n),action]
        comparator = hits[:,fixed]
        h_count = hits.sum(axis=0)
        route_count = np.bincount(action,minlength=3)
        out.append(dict(environment=int(hold),eligible=n,excluded=sum(b==hold for _,_,b in records)-n,
                        test_positive=int((y[test]>0).sum()),
                        fixed_primary_receiver=fixed+2, fixed_primary=int(comparator.sum()),
                        first_only=int(((fit(old[train,0],y[train])(old[test,0])>0)==(y[test]>0)).sum()),
                        adaptive=int(chosen.sum()), routing_counts=route_count.tolist(),
                        uniform_expected=frac(h_count.sum(),3),
                        shuffled_same_counts_expected=frac(h_count@route_count,n),
                        adaptive_help=int((chosen & ~comparator).sum()),
                        adaptive_harm=int((~chosen & comparator).sum()),
                        fixed_candidates=h_count.tolist(),
                        broad_training_selected_pair=[v+1 for v in ROUTES[broad]],
                        broad_training_selected_correct=int(hits_full[:,broad].sum()),
                        broad_all_pairs_correct=hits_full.sum(axis=0).reshape(4,4).tolist(),
                        hindsight_candidate_oracle=int(hits.any(axis=1).sum())))
    return out

if __name__ == "__main__":
    print(json.dumps(dict(archive_sha256=DIGEST, protocol_sha256=PROTO,
                          environments=replay(load(sys.argv[1]))), indent=2, default=int))
