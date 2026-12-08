"""Fixed single-station exploratory contrast, no threshold tuning."""
import sys, json
from pathlib import Path
import numpy as np
from parent_wav import wav
from geometry import braid, ecef, event_rows, reflection

STEP=125000
OFFSETS=np.array([0,-8,-12,8,12])*8
WINDOW=np.arange(-4,5)

def db_grid(x,pps,rate,bc):
    b,e=pps[0,1],pps[-1,1]
    t=np.arange((b//STEP+2)*STEP,e-STEP,STEP,dtype=np.int64)
    pos=np.rint(np.interp(t,pps[:,1],pps[:,0])).astype(int)
    w=round(rate*.25)
    ix=pos[:,None]+np.arange(w)-w//2
    assert ix.min()>=0 and ix.max()<len(x)
    f=np.fft.rfftfreq(4096,1/rate)
    mask=(abs(f-bc)>=8)&(abs(f-bc)<=100)
    taper=np.hanning(w)
    power=np.concatenate([abs(np.fft.rfft(x[ii]*taper,n=4096,axis=1)[:,mask])**2
                          for ii in np.array_split(ix,(len(ix)+255)//256)])
    rel=power/np.maximum(np.median(power,axis=0),1)
    db=10*np.log10(np.maximum(1e-12,np.partition(rel,-4,axis=1)[:,-4:].mean(axis=1)))
    return t,db

def run(events,root,coords,catalog):
    station='BEHUMA'
    selected=[e for e in events if all(station in e[x] for x in ('api','bra1'))]
    pending={e['id']:e for e in selected}
    files={}
    rows=[]
    sensitivity={}
    optical={id:(a,b,d) for id,_,_,a,b,d in event_rows(catalog)}
    for m in json.loads((root/'manifest.json').read_text()):
        p=root/m['wav_name']
        b,e=m['precise_start'],m['precise_end']
        nearby=[z for z in pending.values() if b-1_000_000<z['begin']<e+1_000_000]
        with p.open('rb') as f:
            tcoord,rcoord,*_=braid(f.read(2048))
        assert tcoord==coords[station]['tx'],p
        r=ecef(*rcoord)
        tpos=ecef(*tcoord)
        motion=float(np.linalg.norm(r-ecef(*coords[station]['rx'])))
        sensitivity[p.name]=round(motion,6)
        if not nearby: continue
        x,pps,rate,bc,h=wav(p)
        t,db=db_grid(x,pps,rate,bc)
        assert abs(int(t[0])-b)<2e6 and abs(int(t[-1])-e)<2e6
        files[p.name]=h
        for z in nearby:
            g=z['bra1'][station]['time']
            i=int(np.rint((g-int(t[0]))/STEP))
            j=int(np.rint((z['begin']-int(t[0]))/STEP))
            ix=i+OFFSETS[:,None]+WINDOW
            oj=j+WINDOW
            if min(ix.min(),oj.min())<0 or max(ix.max(),oj.max())>=len(t): continue
            scores=db[ix].max(1)
            a,c,d=optical[z['id']]
            clipgeo=reflection(a,c,tpos,r)
            clip_offset=round((clipgeo[0]-z['bra1'][station]['u'])*d*1000,6) if clipgeo is not None else None
            rows.append(dict(clip_position_time_change_ms=clip_offset,id=z['id'],clip=p.name,score=[round(float(q),6) for q in scores],
                             optical_begin=round(float(np.max(db[oj])),6),delta_ms=(g-z['begin'])/1e3))
            del pending[z['id']]
    x=np.array([z['score'] for z in rows])
    y=np.array([z['optical_begin'] for z in rows])
    delta=x[:,0]-np.median(x[:,1:],axis=1)
    return dict(eligible=len(selected),scored=len(rows),missing=sorted(pending),
                median_db=dict(zip(('geometry','minus8','minus12','plus8','plus12'),np.median(x,axis=0).round(6))),
                geometry_minus_sham_median_db=round(float(np.median(delta)),6),
                geometry_beat_sham_median=int(sum(delta>0)),
                geometry_strict_top=int(sum(x[:,0]>x[:,1:].max(1))),
                geometry_strict_bottom=int(sum(x[:,0]<x[:,1:].min(1))),
                geometry_beat_optical_begin=int(sum(x[:,0]>y)),
                same_score_as_optical_begin=int(sum(x[:,0]==y)),
                geometry_minus_optical_median_db=round(float(np.median(x[:,0]-y)),6),
                geo_ineligible_after_clip_pos=int(sum(z['clip_position_time_change_ms'] is None for z in rows)),
                clip_position_max_time_change_ms=max(abs(z['clip_position_time_change_ms']) for z in rows if z['clip_position_time_change_ms'] is not None),
                clips_position_disagreement_m=sensitivity,
                files=files,rows=rows)

if __name__=='__main__':
    events,root,coords,catalog=map(Path,sys.argv[1:])
    print(json.dumps(run(json.loads(events.read_text()),root,json.loads(coords.read_text()),catalog),indent=2))
