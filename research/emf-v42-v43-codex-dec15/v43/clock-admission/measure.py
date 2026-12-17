"""One locked, small, deterministic synthetic control panel. No raw wave output."""
import argparse,hashlib,json,os,resource,signal,sys,time
from pathlib import Path
P=Path(__file__).resolve().parent
NAMESPACE='V43-COGRID-ADMISSION-EXACT-FIRST-20261215'
def H(f):
    with f.open('rb') as p:return hashlib.file_digest(p,'sha256').hexdigest()
def load(name):return json.loads((P/name).read_text())
def exclusive(name,obj):
    with (P/name).open('x') as f:
        json.dump(obj,f,sort_keys=True,indent=2,allow_nan=False)
        f.write('\n');f.flush();os.fsync(f.fileno())
def compute():
    import numpy as np
    from score import detector,T,pilot,EPS
    def rng(k,s):
        v=hashlib.sha256(f'{NAMESPACE}/{k}/{s}'.encode()).digest()
        return np.random.Generator(np.random.PCG64(int.from_bytes(v,'big')))
    def fixture(k,bounded=False,gross=None,edit=None):
        source=rng(k,'source').integers(0,4,32)
        r=rng(k,'osc');slope=int(r.integers(0,24));phase=float(r.uniform(-np.pi,np.pi))
        h=rng(k,'mod')
        # Mix of deterministic bounded shape and independently sampled perturbation.
        beta=h.uniform(-1,1)
        alpha=h.uniform(0,np.pi*2)
        eta=np.zeros(768)
        if bounded:
            eta=EPS*(.35*np.sin(.041*T+alpha)+.35*h.uniform(-1,1,768)
                      +.25*beta*(T-383.5)/383.5)
            assert np.max(np.abs(eta))<=EPS
        if gross is not None:
            if gross==0:eta[77]+=.41
            else:eta[317]+=+.55;eta[533]+=-.43
        def f(p):
            sy=np.repeat(source,24//p)
            if edit is not None:
                j=4*(24//p)+edit%(24//p)
                sy[j]=(sy[j]+1)%4
            a=pilot(p)+np.pi*sy[T//p]/2 + 2*np.pi*((slope*T)%24)/24 + phase+eta
            return np.exp(1j*a)
        style=dict(modulation_bound=float(np.max(np.abs(eta))),true_slope_index=slope)
        return f,style
    rows=[]
    def append(k,p,y,truth,style,pair=None):
        record=detector(y)
        if pair is not None:
            assert np.array_equal(y,pair)
            style['clock8_clock12_wave_digest_equal']=True
        h=hashlib.sha256(y.astype('<c16',copy=False).tobytes()).hexdigest()
        b=record['decision']==truth
        rows.append(dict(case=k,clock=p,expected=truth,passed=b,observation_digest=h,
              perturbed_magnitude_max=float(np.max(np.abs(np.abs(y)-1))),
              fixture_style=style,**record))
    for j in range(8):
        k=f'paired_{j}'
        render,sty=fixture(k,bounded=j>=3)
        append(k,'8=12',render(8),'EQUAL_8_12_EXCLUDES_6',sty,pair=render(12))
    for j in range(4):
        k=f'p6_{j}';rend,sty=fixture(k,bounded=j>=2)
        append(k,6,rend(6),'P6_SUPPORTED',sty)
    for p in (6,8,12):
        for j in range(2):
            k=f'noncommon_{p}_{j}'
            rend,sty=fixture(k,bounded=j==1,edit=j)
            append(k,p,rend(p),'NOT_COMMON',sty)
    for j in range(2):
        k=f'outside_{j}';rend,sty=fixture(k,gross=j)
        append(k,8,rend(8),'UNRESOLVED',sty)
    assert len({r['observation_digest'] for r in rows})==len(rows)==20
    s=[r for r in rows if r['clock']=='8=12']
    p6=[r for r in rows if r['case'].startswith('p6_')]
    near=[r for r in rows if r['expected']=='NOT_COMMON']
    errors=[r for r in rows if not r['passed']]
    import math
    # Prospective analytic limiting sanity values. No AWGN observation generated.
    analytic=[{'delta_over_sigma':z,'tv_bound':z/math.sqrt(2),
               'expected_map_bound':(.5+z/(2*math.sqrt(2)))} for z in (0.0,.25,1.)]
    summary=dict(n_records=len(rows),named_failures=[r['case'] for r in errors],
              exact_paired_main_reconstructions=len(s),
              shared_max_paired_8_12_abs_gap=max(abs(r['shared_gap_8_minus_12']) for r in s),
              iid_expected_clean_gap_32_ln4=32*math.log(4),
              iid_measured_paired_12_minus_8_range=[min(r['iid_gap_12_minus_8'] for r in s),
                                                   max(r['iid_gap_12_minus_8'] for r in s)],
              p6_shared_likelihood_finite_all=all(math.isfinite(r['fits']['shared']['6']['log_evidence']) for r in rows),
              p6_shared_adequacy_hits=sum(r['shared_adequate']==[6] for r in p6),
              noncommon_has_exact_iid_clock=sum(r['iid_adequate']==[r['clock']] for r in near),
              analytic_awgn_only=analytic)
    return dict(summary=summary,rows=rows,namespaces=[NAMESPACE])
def main():
    os.umask(0o077)
    os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
    for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','BLIS_NUM_THREADS','NUMEXPR_NUM_THREADS'):os.environ[k]='1'
    signal.alarm(75);resource.setrlimit(resource.RLIMIT_CPU,(75,75))
    ap=argparse.ArgumentParser()
    ap.add_argument('command',choices=['measure','verify']);arg=ap.parse_args()
    l=load('LOCK.json');assert l['namespace']==NAMESPACE
    assert all(H(P/k)==v for k,v in l['files'].items())
    stem=arg.command=='measure'
    if stem:
        assert not any((P/x).exists() for x in ('STARTED.json','RESULT.json','RESOURCE.json'))
        exclusive('STARTED.json',{'lock':H(P/'LOCK.json'),'clock_ns':time.time_ns()})
    t=time.monotonic();cpu=time.process_time()
    x=compute()
    if stem:
        exclusive('RESULT.json',x)
        import numpy as np
        exclusive('RESOURCE.json',dict(wall_s=time.monotonic()-t,cpu_s=time.process_time()-cpu,threads=len(os.sched_getaffinity(0)),
            max_rss_bytes=1024*resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,numpy=np.__version__,python=sys.version.split()[0]))
    else:
        assert H(P/'LOCK.json')==load('STARTED.json')['lock']
        assert load('RESULT.json')==x
    print(json.dumps(x['summary'],indent=2,sort_keys=True))
if __name__=='__main__':main()
