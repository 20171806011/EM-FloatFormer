"""No board access; replay only the original two public MobileNetV2 clock-policy runs."""
import argparse,csv,hashlib,json,re,urllib.request
from decimal import Decimal,localcontext
from fractions import Fraction as F
from pathlib import Path

REV='a6f8b5238fd773f6311ee6e9aee61020eed7bb0b'
REPO='vdavid21/edge-inference-benchmark-lab'
root=Path(__file__).resolve().parent
ap=argparse.ArgumentParser()
ap.add_argument('cache',type=Path)
ap.add_argument('--fetch',action='store_true')
arg=ap.parse_args()
manifest=json.loads((root/'sources.json').read_text())
assert len(manifest)==9 and len({str(Path(k).parent) for k in manifest if k.startswith('results/energy/')})==2
for key,v in manifest.items():
    p=arg.cache/key
    if arg.fetch and not p.exists():
        with urllib.request.urlopen(f'https://raw.githubusercontent.com/{REPO}/{REV}/{key}',timeout=60) as resp:
            b=resp.read(v['bytes']+1)
        assert len(b)==v['bytes'] and hashlib.sha256(b).hexdigest()==v['sha256']
        p.parent.mkdir(parents=True,exist_ok=True); p.write_bytes(b)
    b=p.read_bytes(); assert len(b)==v['bytes'] and hashlib.sha256(b).hexdigest()==v['sha256']

def integrate(p):
    with p.open(newline='') as f:
        points=[(F(r['t_rel_s']),int(r['vdd_in_mw'])) for r in csv.DictReader(f)]
    assert all(v>0 for t,v in points) and points[0][0]==0
    n=len(points); dur=points[-1][0]-points[0][0]; L=R=0
    for (a,u),(b,v) in zip(points,points[1:]):
        assert b>a
        L+=(b-a)*u; R+=(b-a)*v  # mW s = mJ
    return n,dur,{'left':L,'trapezoid':(L+R)/2,'right':R}
def fmt(q):
    q=F(q)
    with localcontext() as ctx:
        ctx.prec=40
        return f'{Decimal(q.numerator)/Decimal(q.denominator):.9f}'

eval_log=(arg.cache/'results/run/20260920T102737Z_bff3273/eval_trt_fp16.log').read_text()
assert 'engine sha  0ebf47890331aa59' in eval_log and 'eval n=9000  fingerprint ecdf27521cf9967e' in eval_log
assert '9000  top1 58.59%  top5 81.04%' in eval_log
runs={};scores={}
for folder in sorted({str(Path(k).parent) for k in manifest if k.startswith('results/energy/')}):
    base=arg.cache/folder;obj=json.loads((base/'result.json').read_text())
    bench=(base/'bench.log').read_text()
    assert '&&&& PASSED TensorRT.trtexec' in bench and 'Using random values for input input' in bench
    assert '--shapes=input:1x3x224x224 --warmUp=2000 --duration=120 --useCudaGraph' in bench
    mt=re.findall(r'Timing trace has (\d+) queries over ([0-9.]+) s',bench);assert len(mt)==1
    n=int(mt[0][0]);assert n==obj['trtexec']['n_inferences']==obj['energy']['n_inferences']
    assert obj['cuda_graph'] and obj['env']['power_mode']['name']=='25W'
    assert obj['engine_sha256_16']=='0ebf47890331aa59' and obj['env']['git']['sha']=='e3e0867e26c92d61f721d910be65437605d28420'
    mode='pinned' if obj['env']['clocks']['gpu_pinned'] else 'dvfs'
    a,T,ener=integrate(base/'telemetry.csv');z,I,ien=integrate(base/'idle_telemetry.csv')
    assert a==obj['telemetry']['n_samples'] and z==obj['idle']['n_samples']
    assert mode not in runs; scores[mode]={}
    for meth,E in ener.items():
        P=ien[meth]/I;G=E/n;u=T/n
        scores[mode][meth]=(G,u,P)
    G,u,P=scores[mode]['trapezoid']
    runs[mode]={'timed_calls':n,'timed_s':mt[0][1],'work_sample_count':a,'idle_sample_count':z,
      'capture_s':fmt(T),'idle_capture_s':fmt(I),'capture_us_per_timed_call':fmt(1000000*u),
      'work_board_J':fmt(ener['trapezoid']/1000),'idle_board_J':fmt(ien['trapezoid']/1000),
      'idle_W':fmt(P/1000),'gross_mJ_per_timed_call':fmt(G),'above_own_idle_mJ_per_timed_call':fmt(G-u*P),
      'upstream_gross_mJ_per_timed_call':str(obj['energy']['mj_per_inference']),
      'upstream_above_own_idle_mJ_per_timed_call':str(obj['energy']['mj_per_inference_marginal'])}
checks={}
for method in ['left','trapezoid','right']:
    gd,td,pd=scores['dvfs'][method]
    gp,tp,pp=scores['pinned'][method]
    dg=gp-gd; dm=(gp-tp*pp)-(gd-td*pd)
    common=dg+pd*(td-tp);alpha=common/((pp-pd)*tp)
    period=-dm/(pp-pd); minh=max(tp,td)
    assert dg>0 and td>tp and pp>pd and dm<0 and 0<alpha<1 and period<minh
    checks[method]={'pinned_minus_dvfs_gross_mJ':fmt(dg),'gross_percent_change':fmt(100*dg/gd),
                    'pinned_minus_dvfs_own_idle_marginal_mJ':fmt(dm),
                    'pinned_minus_dvfs_common_DVFS_idle_marginal_mJ':fmt(common),
                    'fraction_excess_pinned_baseline_at_tie':fmt(alpha),
                    'common_period_equality_us':fmt(1000000*period),'shortest_jointly_feasible_period_us':fmt(1000000*minh),
                    'fixed_cycle_pinned_minus_dvfs_at_shortest_period_mJ':fmt(dm+(pp-pd)*minh)}
print(json.dumps({'upstream':REPO,'commit':REV,'raw_bytes':sum(x['bytes'] for x in manifest.values()),'separate_accuracy_receipt':{'eval_n':9000,'top1_percent':58.59,'top5_percent':81.04,'engine_sha256_prefix':'0ebf47890331aa59','not_a_per_mode_accuracy_test':True},'runs':runs,'sensitivity':checks},indent=2))
