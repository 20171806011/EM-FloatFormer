#!/usr/bin/env python3
"""Synthetic only; stdlib; no actual waveform panels, checkpoints, or training."""
from itertools import permutations,product
from collections import Counter
from random import Random
import math,json
L=24;B=6;TAU=1/16
ARMS=('raw','gain','gain_blocks','gain_blocks_phase')
REGIMES={
 'clean':(False,False,False,False),
 'gain_only':(True,False,False,False),
 'blocks_only':(False,True,False,False),
 'phase_only':(False,False,True,False),
 'joint':(True,True,True,False),
 'joint_weak_edits':(True,True,True,True),
}
def code(seed):
 rng=Random(seed)
 return tuple((1,1j,-1,-1j)[rng.randrange(4)] for _ in range(L))
def rmsnorm(x):
 d=math.sqrt(sum(abs(z)**2 for z in x)/len(x))
 return tuple(z/d for z in x)
def make(content,acq,flags,seed):
 gain,blocks,phase,weak=flags
 rg=Random(seed*100+acq)
 amp=(2.5,1.8,.72)[acq] if gain else 1
 rot=(1j,-1,1)[acq] if phase else 1
 x=tuple(amp*rot*((.32 if weak and i in (3,20) else 1)*z+complex(rg.uniform(-.003,.003),rg.uniform(-.003,.003))) for i,z in enumerate(content))
 order=(2,0,3,1) if blocks and acq==2 else (0,1,2,3)
 return tuple((k,x[k*B:(k+1)*B]) for k in order)
def flatten(frames,sort):
 return tuple(z for _,row in (sorted(frames) if sort else frames) for z in row)
def comparison(h,r,arm):
 k=ARMS.index(arm)
 x,y=flatten(h,k>=2),flatten(r,k>=2)
 if k>=1:x,y=rmsnorm(x),rmsnorm(y)
 if k>=3:
  c=sum(u.conjugate()*v for u,v in zip(x,y))
  p=c/abs(c) if c else 1
  x=tuple(p*u for u in x)
 v=tuple(abs(u-w)**2 for u,w in zip(x,y))
 return sum(v)/L,max(v)
def fixture(root,flags):
 base=code(root)
 variants=[]
 for t in range(3):
  variants.append(tuple(z*(1j**t) if i in (3,20) else z for i,z in enumerate(base)))
 assert all(sum(x!=y for x,y in zip(variants[i],variants[j]))==2 for i,j in permutations(range(3),2))
 iid=code(root+27000)
 assert all(sum(x!=y for x,y in zip(iid,v))>2 for v in variants)
 h={(i,j):tuple(make(variants[a],slot,flags,root) for slot,a in enumerate((i,j))) for i,j in permutations(range(3),2)}
 r={i:make(q,2,flags,root) for i,q in enumerate([*variants,iid])}
 return [(history,j,signal,r[j],history.index(j) if j in history else 2)
         for history,signal in h.items() for j in range(4)]
def score(ledger,arm):
 tally=Counter();okroots=0;near_peak=[];near_mean=[]
 for root, rows in ledger.items():
  core=True
  for hist,j,pair,r,target in rows:
   v=[comparison(h,r,arm) for h in pair];d=[x[0] for x in v]
   pred=2 if min(d)>=TAU else d.index(min(d)) if d[0]!=d[1] else -1
   tag='IID' if j==3 else 'near' if target==2 else 'P' if target==0 else 'Q'
   tally[tag+'_n']+=1;tally[tag+'_correct']+=pred==target
   if j!=3:core &= pred==target
   if tag=='near':
    q=min(v);near_mean.append(q[0]);near_peak.append(q[1])
  okroots+=core
 return dict(strict_core=okroots,root_n=len(ledger), counts=tally,
   nearest_foil_mean_range=[min(near_mean),max(near_mean)],nearest_foil_peak_range=[min(near_peak),max(near_peak)])
def run():
 ret={}
 for scenario,flags in REGIMES.items():
  led={i:fixture(i,flags) for i in (121,294,709,1031)}
  ret[scenario]={arm:score(led,arm) for arm in ARMS}
 for name in ('gain_only','blocks_only','phase_only'):
  preceding,intervention={'gain_only':('raw','gain'),'blocks_only':('gain','gain_blocks'),'phase_only':('gain_blocks','gain_blocks_phase')}[name]
  assert ret[name][preceding]['strict_core']==0
  assert ret[name][intervention]['strict_core']==4
 assert ret['joint']['gain_blocks_phase']['strict_core']==4
 weak=ret['joint_weak_edits']['gain_blocks_phase']['counts']
 assert weak['near_correct']==0 and weak['IID_correct']==24 and weak['P_correct']==24 and weak['Q_correct']==24
 return ret
if __name__=='__main__': print(json.dumps(run(),indent=2,sort_keys=True))
