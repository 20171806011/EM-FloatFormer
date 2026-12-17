"""Evaluate matched station choices without making changes to frozen routing."""
from pathlib import Path
import csv, json
from collections import Counter,defaultdict
import numpy as np
from parent_wav import wav
from geometry import braid

def power(x,pps,rate,bc,t):
    center=np.rint(np.interp(t,pps[:,1],pps[:,0])).astype(int)
    w=round(rate*.25)
    ix=center[:,None]+np.arange(w)-w//2
    assert ix.min()>=0 and ix.max()<len(x)
    f=np.fft.rfftfreq(4096,1/rate)
    mask=(abs(f-bc)>=8)&(abs(f-bc)<=100)
    return abs(np.fft.rfft(x[ix]*np.hanning(w),n=4096,axis=1)[:,mask])**2

def calc(m,times):
    p=Path('wav')/m['wav_name']
    with p.open('rb') as f:
        tx,rx,tag,_,station=braid(f.read(2048))
    assert (tag,station)==('BEDOUR',m['location_code'])
    x,pps,rate,bc,h=wav(p)
    b,e=pps[0,1],pps[-1,1]
    base=np.arange(b+250000,b+29750001,125000)
    med=np.maximum(1,np.median(power(x,pps,rate,bc,base),axis=0))
    out={}
    for t in sorted(set(times)):
        xx=t+np.array([0,-8,8])[:,None]*1_000_000 + np.arange(-4,5)*125000
        if xx.min()-250000<base[-1] or xx.max()+250000>e:
            continue
        rel=power(x,pps,rate,bc,xx.ravel())/med
        z=10*np.log10(np.maximum(1e-12,np.partition(rel,-4,axis=1)[:,-4:].mean(1)))
        out[t]=z.reshape(3,9).max(1)
    return out,dict(sha256=h,station=station,tx=tx,rx=rx)

def stat(a,b):
    d=np.asarray(a)-np.asarray(b)
    return dict(n=len(d),median_delta_db=round(float(np.median(d)),6) if len(d) else None,
                mean_delta_db=round(float(np.mean(d)),6) if len(d) else None,
                wins=int(sum(d>1e-9)),ties=int(sum(abs(d)<=1e-9)),losses=int(sum(d<-1e-9)))

def contrast(z):
    return z[0]-(z[1]+z[2])/2

def main():
    offers=json.loads(Path('routes-local.json').read_text())
    manifests=json.loads(Path('manifest.json').read_text())
    elig=[e for e in offers if e['robust']]
    candidate=[e for e in elig if {e['robust'],'BEHUMA'}<=e['files'].keys()]
    times=defaultdict(list)
    for e in candidate:
        for f in e['files'].values(): times[f].append(e['us'])
    trace={}
    computed={}
    for m in manifests:
        computed[m['wav_name']],trace[m['wav_name']]=calc(m,times[m['wav_name']])
    records=[]
    invalid=[]
    for e in candidate:
        z={s:computed[f].get(e['us']) for s,f in e['files'].items()}
        if z[e['robust']] is None or z['BEHUMA'] is None:
            invalid.append(e['id']); continue
        v=z[e['robust']]; w=z['BEHUMA']; q=z.get(e['nominal'])
        records.append(dict(id=e['id'],us=e['us'],robust=e['robust'],nominal=e['nominal'],
                            fixed_eligible='BEHUMA' in set(e['api'])&set(e['hdr']),
                            robust_target=float(v[0]),fixed_target=float(w[0]),
                            robust_contrast=float(contrast(v)),fixed_contrast=float(contrast(w)),
                            nominal_target=None if q is None else float(q[0]),
                            nominal_contrast=None if q is None else float(contrast(q))))
    diff=[r for r in records if r['robust']!='BEHUMA']
    diff_elig=[r for r in diff if r['fixed_eligible']]
    diff_excl=[r for r in diff if not r['fixed_eligible']]
    ds=[r for r in records if r['nominal']!=r['robust'] and r['nominal_target'] is not None]
    result=dict(offered=len(offers),no_api=sum(not e['api'] for e in offers),robust_eligible=len(elig),
                chosen_counts=Counter(e['robust'] or 'abstain' for e in offers),in_file_both=len(candidate),
                after_clock_skip=len(records),clock_skips=invalid,
                api_header_conflict_offered=sum(e['api']!=e['hdr'] for e in offers),
                nominal_robust_route_disagreement_offered=sum(e['nominal']!=e['robust'] for e in offers),
                same_fixed_count=len(records)-len(diff),
                distinct_fixed_count=len(diff),files=len(trace),
                nominal_vs_robust_when_different=stat([r['nominal_contrast'] for r in ds],[r['robust_contrast'] for r in ds]))
    for tag,cohort in [('all',records),('changed',diff),('changed_both_eligible',diff_elig),('changed_fixed_not_certified',diff_excl)]:
        result[tag]={m:stat([r['robust_'+m] for r in cohort],[r['fixed_'+m] for r in cohort]) for m in ['target','contrast']}
    with Path('scores.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,records[0].keys(),lineterminator='\n')
        w.writeheader()
        for r in records:
            w.writerow({k:(round(v,6) if isinstance(v,float) else v) for k,v in r.items()})
    Path('trace.json').write_text(json.dumps(trace,indent=2)+'\n')
    print(json.dumps(result,indent=2))
if __name__=='__main__':main()
