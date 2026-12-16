"""Integer certificate for V44 slot-locality at exact rational 10% power padding.
No energy-selector monotonicity assumption: use conservative roundoff slack.
Uses only frozen raw capture, evaluator grouping and independent scalar arithmetic.
"""
from pathlib import Path
import os,sys,hashlib,math,json,itertools
from collections import defaultdict,Counter
import numpy as np
N=8192;D=768;W=128;SH=36
if hasattr(os,'sched_getaffinity'):os.sched_setaffinity(0,{max(os.sched_getaffinity(0))})
def require(x):
    if not x:raise ValueError('certificate input or premise mismatch')
def h(path):
    with path.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def integer_powers(x):
    # Every nonnegative finite binary32 number is an integer multiple of 2^-149.
    p=x.real*x.real+x.imag*x.imag
    require(p.dtype==np.dtype('<f4') and np.all(np.isfinite(p)) and np.all(p>=0))
    words=p.view('<u4').tolist()
    return [(q&0x7fffff) if q<0x800000 else (0x800000+(q&0x7fffff))<<((q>>23)-1) for q in words]
def interval_winners(lo,hi,slot):
    # Arguments are integer prefix sums with unit 2^-149 / 10.
    # Half-width G = total upper energy * 2^-36 around each exact sum.
    S=hi[-1]
    lower=[((lo[i+D]-lo[i])<<SH)-S for i in range(0,N-D+1,W)]
    upper=[((hi[i+D]-hi[i])<<SH)+S for i in range(0,N-D+1,W)]
    best=max(lower);pairs=set()
    for i,top in enumerate(upper):
        if top<best:continue
        elig=[j for j in range(len(lower)) if abs(i-j)>=6]
        next_best=max(lower[j] for j in elig)
        pairs.update(tuple(sorted([i,j])) for j in elig if upper[j]>=next_best)
    return {k[slot] for k in pairs},len(pairs)
def arm(x,y,slot,b):
    end=b+D
    require(x[:b].tobytes()==y[:b].tobytes() and x[end:].tobytes()==y[end:].tobytes())
    p=integer_powers(x);q=integer_powers(y)
    lo=[10*k for k in p];hi=lo.copy()
    lo[b:end]=[9*min(v,w) for v,w in zip(p[b:end],q[b:end])]
    hi[b:end]=[11*max(v,w) for v,w in zip(p[b:end],q[b:end])]
    L=list(itertools.accumulate(lo,initial=0));H=list(itertools.accumulate(hi,initial=0))
    choices,pairs=interval_winners(L,H,slot)
    if len(choices)!=1:return 'coarse',None
    j=next(iter(choices));a=max(0,W*j-144);z=min(N-D,W*j+144)
    apart=lambda i,k:k<=b or i>=end
    if not apart(a,z+D):return 'onset_support',None
    rank=sorted(((L[k+D]-L[k],k) for k in range(a,z+1)),reverse=True)
    gap=rank[0][0]-rank[1][0];center=rank[0][1]
    # Uncontaminated exact window energies. Both computed differences are
    # within one G of exact; a gap > 2G fixes the winner, including any ties.
    if (gap<<SH)<=2*H[-1]:return 'prefix_roundoff',None
    if not apart(max(0,center-336),min(N,center+D+336)):return 'local_support',None
    clearance=max(b-(center+D+336),center-336-end)
    return 'certified',dict(coarse_pairs=pairs,clearance=clearance,guaranteed_factor=(gap<<SH)//(2*H[-1]),
                             exact_gap_in_quantum=gap,upper_in_quantum=H[-1])
def main(panel,out):
    with np.load(panel/'raw.npz',allow_pickle=False) as z:
        ids=z['uid'];data=z['main']
    truth=[json.loads(t) for t in (panel/'evaluator/truth.jsonl').read_text().splitlines()]
    require(list(ids)==[r['uid'] for r in truth])
    px=defaultdict(dict)
    for i,y in enumerate(truth):
        for t in (0,1):
            s=sorted(y['at']).index(y['at'][t])
            k=y['root'],y['layout'],t,y['world'][t],s
            v=y['world'][1-t]
            if v in px[k]:require(data[i].tobytes()==data[px[k][v]].tobytes())
            px[k][v]=i
    require(len(px)==576 and all(set(x)=={0,1} for x in px.values()))
    counts=Counter();roots=defaultdict(list);good=[]
    for key,idx in px.items():
        i,j=idx[0],idx[1];remote=truth[i]['at'][1-key[2]]
        require(truth[i]['at']==truth[j]['at'])
        result,stats=arm(data[i],data[j],key[-1],remote);counts[result]+=1
        roots[key[0]].append(result=='certified')
        if stats:good.append(stats)
    require(len(roots)==72 and all(len(v)==8 for v in roots.values()))
    report=dict(scope='Local noise frontend only; prescribed empirical power boxes; no prediction guarantee.',
                arithmetic='Integer multiples of 2^-149 / 10. FP64 absolute guard G=S_upper * 2^-36.',
                envelope='On remote 768 only, [9*min(power0,power1)/10,11*max(power0,power1)/10] inclusive',
                counts=counts,full_roots=sum(all(x) for x in roots.values()),
                min_floor_gap_over_2G=min(z['guaranteed_factor'] for z in good),
                min_exact_gap_in_quantum=str(min(z['exact_gap_in_quantum'] for z in good)),
                max_total_upper_in_quantum=str(max(z['upper_in_quantum'] for z in good)),
                max_coarse_pairs=max(z['coarse_pairs'] for z in good),
                min_clearance_samples=min(z['clearance'] for z in good))
    with out.open('x') as f:json.dump(report,f,sort_keys=True,indent=2,allow_nan=False);f.write('\n')
    print(json.dumps(report,sort_keys=True))
if __name__=='__main__':main(Path(sys.argv[1]),Path(sys.argv[2]))

