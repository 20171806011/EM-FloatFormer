"""CPU certificate for compact support C5 twins, not a trained checkpoint test.
Optional --source PATH checks the upstream template table via its AST, without
importing/running repository code. Python 3 + NumPy, no Torch/GPU required.
"""
import argparse, ast, json
from pathlib import Path
import itertools
import numpy as np

SCALES = (64, 256, 1024)
N = 8192
BASE = Path(__file__).resolve().parent
FIX = json.loads((BASE / 'templates.json').read_text())


def pulse(n, a, b, heldout=False):
    idx = np.arange(n)
    if not heldout:
        rel = (idx - (a+b)/2.)/(b-a) + .5
        return np.where((rel>=0) & (rel<=1), .5-.5*np.cos(2*np.pi*rel), 0)
    out = np.zeros(n)
    out[a:b] = 1
    rise = min(128, (b-a)//4)
    taper = .5-.5*np.cos(np.pi*(np.arange(rise)+.5)/rise)
    out[a:a+rise] = taper
    out[b-rise:b] = taper[::-1]
    return out


def primitive(x):
    # Stronger than pooled/clipped targets: all conjugate products and powers
    # at every time/frequency bin before masking, normalization or reduction.
    yield np.abs(x)**2
    for w in SCALES:
        frames = np.lib.stride_tricks.sliding_window_view(x,w)[::w//4]
        hann = .5-.5*np.cos(2*np.pi*np.arange(w)/w) # periodic window, center=False
        z = np.fft.fftshift(np.fft.fft(frames*hann,axis=-1),axes=-1)
        yield z.real**2+z.imag**2
        yield z[1:]*z[:-1].conj()
        yield z[:,1:]*z[:,:-1].conj()


def comparisons(x,y):
    errors = []
    scalars = 0
    for a,b in zip(primitive(x),primitive(y)):
        errors.append(float(np.max(np.abs(a-b))))
        scalars += a.size
    return max(errors),scalars


def source_check(repo):
    tree = ast.parse((Path(repo)/'research/stage14_open_signal/phase2_eval.py').read_text())
    fn = next(f for f in tree.body if isinstance(f,ast.FunctionDef) and f.name=='_build_phase2_c5_templates')
    def const(n):
        if isinstance(n,ast.Constant) and type(n.value) is int:
            return n.value
        assert isinstance(n,ast.BinOp) and isinstance(n.op,ast.Add)
        return const(n.left)+const(n.right)
    got=[]
    for f in fn.body:
        if isinstance(f,ast.If):
            tbl=f.body[0]
            assert isinstance(tbl,ast.Return)
            got.append([[const(x) for x in arr.elts] for arr in tbl.value.elts])
    assert got == [FIX[k] for k in ['proxy_and_probe_train','promotion','heldout']]


def run():
    rng=np.random.default_rng(271828)
    stats={}
    max_diff=0.
    scalars=0
    probes=0
    t=np.arange(N)
    for group,templates in FIX.items():
        gaps=[]
        for a,b,c,d in templates:
            first,second=sorted(((a,b),(c,d)))
            gaps.append(second[0]-first[1])
            assert gaps[-1]>=max(w+w//4 for w in SCALES)
            amp, f, phase, delta = rng.uniform(.1,3),rng.uniform(-.36,.36),rng.uniform(-np.pi,np.pi),rng.uniform(-np.pi,np.pi)
            carr=amp*np.exp(1j*(2*np.pi*f*t+phase))
            left=pulse(N,a,b,group=='heldout')*carr
            right=pulse(N,c,d,group=='heldout')*carr*np.exp(1j*delta)
            x=(left+right).astype('complex64')
            y=(left-right).astype('complex64')
            err,count=comparisons(x,y)
            assert err==0.
            max_diff=max(err,max_diff)
            scalars+=count
            # A concrete coherent read; known synthetic carrier or calibrated
            # reference. Compare actual measured cross-phase, not member id.
            lo=np.exp(-2j*np.pi*f*t)
            qx=np.sum(x[c:d]*lo[c:d])*np.sum(x[a:b]*lo[a:b]).conj()
            qy=np.sum(y[c:d]*lo[c:d])*np.sum(y[a:b]*lo[a:b]).conj()
            assert abs(qx)>0 and abs(qy/qx+1)<1e-12
            probes+=1
        stats[group]={'templates':len(templates),'min_zero_gap_samples':min(gaps),'max_zero_gap_samples':max(gaps)}
    # Positive control: close, distinct impulses share a frame. The comparison
    # really detects sign flips when the separated-support hypothesis fails.
    near=np.zeros(N,dtype='complex64'); near[4010]=1; near[4040]=1
    altered=near.copy();altered[4040]*=-1
    near_err,_=comparisons(near,altered)
    assert near_err>1
    # Eight equal-likelihood states: two bits (amplitude, useful or irrelevant
    # relative sign). All 16 deterministic code readers included.
    worlds=list(itertools.product((0,1),repeat=3))
    def accuracy(good):
        codes=[2*a+(s if good else u) for a,s,u in worlds]
        return max(sum(d[c]==s for c,(_,s,_) in zip(codes,worlds))
                   for d in itertools.product((0,1),repeat=4))
    assert [accuracy(True),accuracy(False)]==[8,4]
    return {'pinned_commit':'eff5d5f08f3f39185478efd8acab157f76599fcd',
            'sample_count':N,'fft_scales':list(SCALES),'widest_time_product_footprint':1280,
            'templates':stats,'raw_scalar_or_complex_entries_compared':scalars,
            'max_unnormalized_primitive_difference':max_diff,'opposite_coherent_probe_observations':probes,
            'short_gap_positive_control_detected':bool(near_err>1),
            'optimal_cache_only_hits_out_of_8':{'keep':accuracy(True),'drop':accuracy(False)}}


if __name__ == '__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--source',help='optional checkout of the pinned repo')
    args=ap.parse_args()
    if args.source: source_check(args.source)
    print(json.dumps(run(),indent=2,sort_keys=True))
