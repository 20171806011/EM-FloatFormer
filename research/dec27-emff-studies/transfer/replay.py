"""Read-only CPU audit. Run with the Qwen3.5-4B-EM 1f47913 dependencies and local NPZ files.
python -B replay.py [path-to-Qwen3.5-4B-EM] [--replay]
The optional flag rebuilds the v3 sample stream. It never trains or loads LLM weights.
"""
import os,sys
from pathlib import Path
args=[a for a in sys.argv[1:] if a!='--replay']
repo=Path(args[0]).resolve() if args else Path.cwd()
os.chdir(repo)
sys.path.insert(0,str(repo.resolve()) if repo.is_absolute() else str(Path.cwd()))
os.environ.update(HF_HUB_OFFLINE="1",OMP_NUM_THREADS="1",MKL_NUM_THREADS="1",OPENBLAS_NUM_THREADS="1")
import numpy as np,glob,json,collections,hashlib
rec={};win={};a={}
for v in [3,4]:
 f=f"v{v}0_native_artifacts/wild_disjoint_bundle"+("_v40" if v==4 else "")+".npz"
 a[v]=np.load(f,allow_pickle=False)
 m=json.loads(a[v]["meta_json"].tobytes());r=m["records"]
 for g,rows in r.items():
  R={x['capture_id']:x for x in rows}
  rec[v,g]=R
  arr=[a[v][g+'_'+ch] for ch in ('re','im')]
  win[v,g]={hashlib.sha256(b''.join(t[x['row_idx']].tobytes() for t in arr)).hexdigest():x['capture_id'] for x in rows}

for g in ('train','test_seen','test_unseen_ood'):
 for old in ('train','test_seen','test_unseen_ood'):
  print('v3',old,'-> v4',g,'same IDs / windows',len(set(rec[3,old])&set(rec[4,g])),len(set(win[3,old])&set(win[4,g])))
from collections import Counter,defaultdict
for v in (3,4):
 train=rec[v,"train"]; test=rec[v,"test_seen"]
 for field in ["hardware","sample_rate_hz"]:
  c=defaultdict(Counter); hist=Counter()
  for x in train.values():
   c[x[field]][x['protocol']]+=1
   hist[x['protocol']]+=1
  groups=[set(test),set(test)-set(rec[3,"train"]), set(test)-set(rec[3,"train"])-set(rec[3,"test_seen"])]
  for group in groups:
   hit=0
   for cid in group:
    r=test[cid]
    counts=c[r[field]] or hist
    pred=min(counts, key=lambda t: (-counts[t],t))
    hit+=int(pred==r['protocol'])
   print(v,field,len(group),hit)
 print('num classes if cleaned',len(set(test[i]['protocol'] for i in groups[1])),len(set(test[i]['protocol'] for i in groups[2])))
 print('across versions removed', [p for p in set(x['protocol'] for x in test.values()) if not any(test[i]['protocol']==p for i in groups[1])])

if '--replay' not in sys.argv: sys.exit(0)
import os,collections
os.environ.update(HF_HUB_OFFLINE="1",OMP_NUM_THREADS="1",MKL_NUM_THREADS="1",OPENBLAS_NUM_THREADS="1")
import torch
torch.set_num_threads(1)
from qwen35_em.wild_rf_datasets import load_wild_split_bundle_npz
from qwen35_em import dataset_builder_v30_native as d
v3=load_wild_split_bundle_npz('v30_native_artifacts/wild_disjoint_bundle.npz')
v4=load_wild_split_bundle_npz('v40_native_artifacts/wild_disjoint_bundle_v40.npz')
ids={r['capture_id'] for r in v4['test_seen']}
import numpy as np
def key(iq):
 return np.pad(iq,(0,max(0,d.PAGE_SAMPLES-len(iq)))).tobytes()
windows={key(r['iq']):r['capture_id'] for r in v4['test_seen']}
orig=d._augment_wild_iq_symmetry
hits=collections.Counter()
def trace(iq,rng):
 if key(iq) in windows:hits[key(iq)]+=1
 return orig(iq,rng)
d._augment_wild_iq_symmetry=trace
print("loaded",flush=True)
samples=d.build_v30_native_dataset(n_samples=5760,seed=29002,wild_train_pool=v3['train'])
caps=collections.Counter(s.meta["capture_id"] for s in samples if s.family=="v30_wild_rf")
print(len(samples),sum(caps.values()),len(caps),len(ids & caps.keys()),sum(caps[i] for i in ids),len(hits),sum(hits.values()),flush=True)
