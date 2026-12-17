#!/usr/bin/env python3
"""Repeat a held-coupon first-tier S21 readout, Python standard library only."""
import argparse, cmath, hashlib, itertools, json, math, re, statistics, urllib.request
from datetime import datetime
from pathlib import Path

PIN = 'fb73c1c563bec2c82749ad005df73cfd7c5ff29e'
UPSTREAM = 'https://raw.githubusercontent.com/ZiadHatab/multiline-trl-calibration/' + PIN + '/'
LINES = (200, 450, 900, 1800, 3500, 5250)
REF, DEV, HELD = 200, (200, 1800, 5250), (450, 900, 3500)
HASHLIST = '''edd0a4c4b13ea08b69b75c63f37cf22087ecb865e1a6152717aac9f7498a2879
3445beef0e58879be727e17646f0d536f2e9916f0ced8d570e992ee1cc591f4a
d93ee7d486533988b8c086ebe5cab47d7e226ba6f3b491694a81a5472d96b4a1
53235ca481f10434dae4faf5bebec8b94baf0ab2757714d0ff0442e825db0dce
4ec13885e85da872f3876722fadb4c6539e8d5e61324ce8e490c151160bd211b
4c48c7e668aa752ffd0db97c36c18312b7eeea435f907a9037a106a7ed26d00a'''.splitlines()
names = {L: f'Cascade_line_{L:04d}u.s2p' for L in LINES}
hashes = {names[L]:v for L,v in zip(LINES, HASHLIST)}
hashes['example_1.py'] = '7cda1764fd9fc67c849c7a87c5acdf7006c333a8132b1e4c8b9aa1a4e901a952'
avg = statistics.mean
twopi = 2*math.pi

def source(cache, fetch):
    if fetch: cache.mkdir(parents=True, exist_ok=True)
    for name, digest in hashes.items():
        path=cache/name
        if fetch and not path.exists():
            data = urllib.request.urlopen(UPSTREAM + (('s2p_example_1/' if name.endswith('.s2p') else '') + name),timeout=60).read()
            if hashlib.sha256(data).hexdigest()!=digest: raise ValueError('bad download '+name)
            path.write_bytes(data)
        if hashlib.sha256(path.read_bytes()).hexdigest()!=digest: raise ValueError('bad cache '+name)

def parse(path):
    text=path.read_text()
    assert '# Hz S RI R 50' in text and 'S-Parameters (CALIBRATED_DATA)' in text
    # Standard 2-port Touchstone 1.x RI layout: f S11 S21 S12 S22
    rows=[list(map(float,ln.split())) for ln in text.splitlines() if ln and ln[0] not in '!#']
    assert all(len(r)==9 and all(math.isfinite(v) for v in r) for r in rows)
    return ([r[0]/1e9 for r in rows], [complex(r[3],r[4]) for r in rows],
            re.search(r'! VAR NAME=(.*)', text)[1].strip(), re.search(r'! VAR MeasDate=(.*)',text)[1].strip())

def unwrap(a):
    return list(itertools.accumulate((math.remainder(q-p,twopi) for p,q in zip(a,a[1:])), initial=a[0]))
def slope(x,y):
    mx,my=avg(x),avg(y)
    return math.fsum((a-mx)*(b-my) for a,b in zip(x,y))/math.fsum((a-mx)**2 for a in x)
def devscale(y):
    return math.fsum((L-REF)*y[L] for L in DEV)/sum((L-REF)**2 for L in DEV)
def predict_vector(xs):
    beta=[devscale({L:xs[L][j] for L in DEV}) for j in range(len(xs[REF]))]
    return {L:REF+math.fsum(a*b for a,b in zip(beta,xs[L]))/math.fsum(a*a for a in beta) for L in HELD}
def score(pred):
    vals=[pred[L] for L in HELD]
    return dict(held_nominal_length_predictions_um=vals,
                abs_errors_um=[abs(L-v) for L,v in zip(HELD,vals)],
                mae_um=avg(abs(L-v) for L,v in zip(HELD,vals)),
                strict_order_correct_of_3=sum(pred[i]<pred[j] for i,j in itertools.combinations(HELD,2)),
                tied_of_3=sum(pred[i]==pred[j] for i,j in itertools.combinations(HELD,2)))
def overlaps(x,y,nuisance):
    d=[a-b for a,b in zip(x,y)]
    shift=-(min(d)+max(d))/2 if nuisance else 0.
    eta=(max(d)-min(d))/4 if nuisance else max(map(abs,d))/2
    mid=[(a+shift+b)/2 for a,b in zip(x,y)]
    residual_x=max(abs(m-(a+shift)) for m,a in zip(mid,x))
    residual_y=max(abs(m-b) for m,b in zip(mid,y))
    assert abs(residual_x-eta)<1.e-10 and abs(residual_y-eta)<1.e-10
    return dict(min_symmetric_radius_db=eta, shift_applied_to_first_trace_db=shift,
                witness_max_residual_first_db=residual_x,witness_max_residual_second_db=residual_y)
def rounded(v):
    if isinstance(v,float): return round(v,9)
    if isinstance(v,dict): return {k:rounded(x) for k,x in v.items()}
    if isinstance(v,(list,tuple)): return [rounded(x) for x in v]
    return v

def replay(cache):
    data={L:parse(cache/names[L]) for L in LINES}
    f=data[REF][0]
    assert len(f)==750 and all(data[L][0]==f for L in LINES) and min(f)==0.2 and max(f)==150.
    inds=[j for j,v in enumerate(f) if 10<=v<=100]
    assert len(inds)==451
    freq=[f[j] for j in inds]
    ratios={L:[z/r for z,r in zip(data[L][1],data[REF][1])] for L in LINES}
    power={L:[20*math.log10(abs(v[j])) for j in inds] for L,v in ratios.items()}
    centers={L:avg(v) for L,v in power.items()}
    shape={L:[x-centers[L] for x in v] for L,v in power.items()}
    # Broadband uses band only. A linear-phase fit has a free intercept, independent of the starting wrap.
    gdelay={L:1000/twopi*slope(freq,unwrap([-cmath.phase(r[j]) for j in inds])) for L,r in ratios.items()}
    kdelay=devscale(gdelay)
    result=dict(source_commit=PIN, development_lengths_um=DEV, reference_length_um=REF, held_lengths_um=HELD,
        measured_freq_count=len(f), tested_freq_count=len(freq), tested_band_ghz=[10,100],
        dev_delay_coefficient_ps_per_um=kdelay, measured_band_linear_phase_delay_relative_to_ref_ps=[gdelay[L] for L in HELD],
        predictions={})
    p=result['predictions']
    p['power_full']=score(predict_vector(power))
    p['power_shape']=score(predict_vector(shape))
    p['phase_slope']=score({L:REF+gdelay[L]/kdelay for L in HELD})
    for anchor in (10,60):
        j=f.index(anchor)
        # Only development traces obtain a phase branch from their broadband response, starting at 0.2 GHz.
        kd=devscale({L:unwrap([-cmath.phase(v) for v in ratios[L][:j+1]])[-1] for L in DEV})
        principal={L:-cmath.phase(ratios[L][j]) for L in HELD}
        p[f'principal_single_phase_{anchor}ghz']=dict(**score({L:REF+principal[L]/kd for L in HELD}),
            held_principal_rad=[principal[L] for L in HELD], dev_phase_rad_per_um=kd, model_period_um=twopi/abs(kd))
    p['no_content_dev_mean']=score({L:avg(DEV) for L in HELD})
    p['leaking_header_only']=score({L:float(re.fullmatch(r'\d+ps_(\d+)u',data[L][2])[1]) for L in HELD})
    times={L:datetime.strptime(data[L][3], '%d-%b-%y %H:%M:%S') for L in LINES}
    assert len({t.date() for t in times.values()})==1
    sec={L:(times[L]-min(times.values())).total_seconds() for L in LINES}
    signed=slope([sec[L] for L in DEV],DEV)
    result['acquisition_order_control']=dict(common_date=next(iter(times.values())).date().isoformat(),
        hh_mm_ss_in_order_of_increasing_nominal_length=[times[L].strftime('%H:%M:%S') for L in LINES],
        learned_sign=1 if signed>0 else -1,
        strict_order_correct_of_3=sum(signed*(sec[j]-sec[i])>0 for i,j in itertools.combinations(HELD,2)))
    result['symmetric_db_overlap']=[dict(held_um=[i,j], half_length_separation_um=(j-i)/2,
        level_calibrated=overlaps(power[i],power[j],False), free_relative_level=overlaps(power[i],power[j],True))
        for i,j in itertools.combinations(HELD,2)]
    return rounded(result)
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--cache',type=Path,default=Path('raw'))
    ap.add_argument('--fetch',action='store_true')
    args=ap.parse_args(); source(args.cache,args.fetch)
    print(json.dumps(replay(args.cache),indent=2,ensure_ascii=False,allow_nan=False))
