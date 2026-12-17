"""Reads exactly blind.json; locks both scalar candidate risks and both routes."""
import argparse
from pathlib import Path
import struct
from common import ARMS,CAL,HOLD,GAP_MAX,average,choose_max,choose_min,digest,export,fitmean,load,truth_y

def f32(x):
    return struct.unpack('<f',struct.pack('<f',x))[0]

def mean_h(row,a):
    return [average(v[a]['h'][i] for v in row['old']) for i in range(12)]

def lock(path):
    blind=load(path/'blind.json')
    calib=[r for r in blind['episodes'] if r['id']['parent']==CAL]
    target=[r for r in blind['episodes'] if r['id']['parent'] in HOLD]
    if len(calib)!=12 or len(target)!=24 or len(blind['episodes'])!=36:
        raise ValueError('unexpected episode coverage')
    if any(set(r)!= {'id','old'} for r in target):
        raise ValueError('unexpected held fields before decision')
    refs={a:[] for a in ARMS}
    risk={a:[] for a in ARMS}
    seen=[]
    for r in calib:
        vals=r['old']+[r['new']]
        for ordinal,t,value in zip(r['id']['ordinals'],r['truth'],vals):
            y=truth_y(t)
            if y is None: continue
            for a in ARMS:
                refs[a].append((value[a]['h'],ordinal,y,r['id']['window']))
    for r in calib:
        y=truth_y(r['truth'][-1])
        if y is None or (r['id']['times'][-1]-r['id']['times'][-2])>GAP_MAX: continue
        window=r['id']['window']
        rec={'id':r['id'],'ref_x':y,'leave_window_out':{}}
        for a in ARMS:
            p=fitmean(r['new'][a]['h'],[v[:3] for v in refs[a] if v[3]!=window])
            err=(p-y)**2
            risk[a].append((mean_h(r,a),r['id']['ordinals'][-1],err))
            rec['leave_window_out'][a]={'prediction_x':p,'sq_error':err}
        seen.append(rec)
    avg={a:average(r[2] for r in risk[a]) for a in ARMS}
    fixed=choose_min(avg)
    book={'dev_only':CAL,'dev_eligible_outcomes':seen,'dev_rmse_sq':avg,'fixed':fixed,
          'arm_answer_reference':{a:[r[:3] for r in refs[a]] for a in ARMS},
          'risk_calibration':risk}
    book_sha=export(path/'book.json',book)
    entries=[]
    for r in target:
        est={a:f32(fitmean(mean_h(r,a),risk[a])) for a in ARMS}
        snr={a:f32(average(v[a]['snr_reported'] for v in r['old'])) for a in ARMS}
        entries.append({'id':r['id'],'future_risks_m2':est,'old_quality':snr,
                        'arms':{'risk':choose_min(est),'old_quality':choose_max(snr),'dev_fixed':fixed}})
    ans={'blind_sha256':digest(path/'blind.json'),'book_sha256':book_sha,
         'fixed':fixed,'episode_cache_bytes':16,'episodes':entries}
    print(export(path/'forecasts.json',ans))

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('out',type=Path)
    lock(p.parse_args().out)
