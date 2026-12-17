"""CPU replay of pre-query shared routing. See ROUTING_PROTOCOL.md."""
import argparse
import hashlib
import itertools
import json
import os
from pathlib import Path

for name in ("OMP_NUM_THREADS", "MKL_NUM_THREADS", "OPENBLAS_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[name] = "1"
import numpy as np

from routing_data import cttc, ofdm, pluto


TABLES = np.array(list(itertools.product([0, 1], repeat=3)), dtype=int)


def features(z):
    cols = [z.real, z.imag, np.abs(z)]
    for i, j in itertools.combinations(range(z.shape[1]), 2):
        pair = (z[:, i] * z[:, j].conj())[:, None]
        cols.extend([pair.real, pair.imag])
    return np.column_stack(cols)


def fit(train, test, delta):
    x, y = features(train), features(test)
    scale = x.std(axis=0)
    scale[scale == 0] = 1
    mean = x.mean(axis=0)
    x = (x-mean)/scale
    y = (y-mean)/scale
    beta = np.linalg.solve(x.T@x + len(x)/10 * np.eye(x.shape[1]), x.T@(delta-delta.mean(axis=0)))
    return x@beta + delta.mean(axis=0), y@beta + delta.mean(axis=0)


def choose_book(train_score, bits):
    scores = train_score @ TABLES.T
    ids = max(itertools.combinations(range(8), 1 << bits),
              key=lambda book: float(scores[:, book].max(axis=1).mean()))
    return TABLES[list(ids)]


def encode(scores, book):
    return np.argmax(scores @ book.T, axis=1)


def audit(p, reward):
    d = reward[:,1].astype(int) - reward[:,0].astype(int)
    p = np.asarray(p, dtype=int)
    pd = p*d
    D, P = d.mean(), p.mean()
    baseline = reward[:,0].mean() + max(0,D)
    gain = pd.mean() - max(0,D)
    cov = pd.mean() - P*D
    bias = max(0,D) - P*D
    assert abs(gain-(cov-bias)) < 1e-12
    plus, minus = p[d == 1], p[d == -1]
    pair = dict(n_pos=len(plus), n_neg=len(minus), cartesian_pairs=len(plus)*len(minus),
                aligned=None, reversed=None, switched=None, net=None)
    if len(plus) and len(minus):
        c = plus.mean() * (1-minus.mean())
        w = (1-plus.mean()) * minus.mean()
        pair.update(aligned=c, reversed=w, switched=c+w, net=(c-w)/2)
        assert abs(pair["net"] - (plus.mean()-minus.mean())/2) < 1e-12
    return dict(n=len(p), accuracy=baseline+gain, best_fixed=baseline, mean_action_plus=P,
                mean_delta=D, net=gain, covariance=cov, fixed_bias=bias, opposite=pair,
                counts=[[int(np.sum((d==v)&(p==a))) for a in (0,1)] for v in (-1,0,1)])


def evaluate(fold, splits, public, hidden):
    (old, utilities, _), (held, payoff, truth) = splits
    diff = utilities[:,:,1].astype(int) - utilities[:,:,0].astype(int)
    realized = payoff[:,:,1].astype(int) - payoff[:,:,0].astype(int)
    tr, te = fit(old, held, diff)
    _, no_ref = fit(old[:,:3], held[:,:3], diff)
    books, messages = {}, {}
    decisions = {"no_reference_full_fit": (no_ref>0).astype(int)}
    for bits in (0,1,2):
        b = choose_book(tr, bits)
        msg = encode(te, b)
        decisions[str(bits)+"bit"] = b[msg]
        books[str(bits)] = b.tolist()
        messages[bits] = msg
    decisions["full_old_fit"] = (te>0).astype(int)
    decisions["future_utility_oracle_upper_bound"] = (realized>0).astype(int)
    decisions["best_fixed_test_descriptive"] = np.broadcast_to(realized.mean(axis=0)>0, realized.shape)
    selected = np.linspace(0,len(te)-1,min(32,len(te)),dtype=int)
    public["codebooks"][fold] = {s:books[s] for s in ("1","2")}
    for i in selected:
        rid = hashlib.sha256(f"stage9-routing/{fold}/{i}".encode()).hexdigest()[:16]
        public["rows"].append(dict(id=rid,fold=fold,cache1=int(messages[1][i]),cache2=int(messages[2][i])))
        hidden["rows"].append(dict(id=rid, target_positive_I=truth[i].astype(int).tolist(),
                                   correct=payoff[i].astype(int).tolist()))
    arms = {}
    for name, p in decisions.items():
        q = [audit(p[:,i],payoff[:,i,:]) for i in range(3)]
        arms[name] = {"queries":q, **{k:np.mean([r[k] for r in q]) for k in
                     ("accuracy","best_fixed","net","covariance","fixed_bias")}}
    return dict(n_train=len(old),n_test=len(held),codebooks=books,arms=arms)


def write(path, obj):
    path.write_text(json.dumps(obj,sort_keys=True,indent=2,allow_nan=False)+"\n",encoding="utf-8",newline="\n")


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--data-cache", type=Path, required=True)
    ap.add_argument("--output", type=Path, default=Path("."))
    args=ap.parse_args()
    args.output.mkdir(exist_ok=True,parents=True)
    public={"query_ids":[0,1,2],"codebooks":{},"rows":[]}
    hidden={"window_order":["minus","plus"],"rows":[]}
    results={}
    for loader in (ofdm,cttc,pluto):
        for fold,splits in loader(args.data_cache):
            print("Evaluating",fold,flush=True)
            results[fold] = evaluate(fold,splits,public,hidden)
            del splits
    summary={}
    for device, names in {"pluto":["pluto"],"ofdm":["ofdm"],"cttc":[n for n in results if n.startswith("f")]}.items():
        summary[device] = {arm:{k:np.mean([results[n]["arms"][arm][k] for n in names]) for k in
                           ("accuracy","net","covariance","fixed_bias")} for arm in results[names[0]]["arms"]}
    write(args.output/"routing_results.json",dict(folds=results,device_equal_fold_means=summary))
    write(args.output/"routing_host.json",public)
    write(args.output/"routing_truth.json",hidden)


if __name__ == "__main__":
    main()
