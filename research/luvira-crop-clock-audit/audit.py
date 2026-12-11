#!/usr/bin/env python3
"""Audit only published measurement-log frame metadata; never reads any RF values."""
import argparse,csv,hashlib,json,re,sys
from pathlib import Path
from datetime import datetime,timezone
from decimal import Decimal
from collections import Counter
COLUMNS=['name','unix_s','motion_start','motion_end','crop_start','crop_end']
EXPECTED='6c6839d8a6100f3688f14830aeb6ae55293c4f581682069b6cbaee50fc20c1a6'
def project(rows):
    # Authors' measurement log: A=name B=Unix time C=formatted timestamp D/E=motion F/G=crop.
    out=[]
    for r in rows:
        if len(r)<7: continue
        name=r[0].strip().lower()
        if not re.fullmatch(r'grid\d+|random_\w+',name): continue
        out.append([name,round(Decimal(r[1].strip()))]+[int(r[i].strip()) for i in [3,4,5,6]])
    if len(out)!=90 or len({r[0] for r in out})!=90:
        raise ValueError('unexpected count or duplicate; inspect independently')
    return ','.join(COLUMNS)+'\n'+''.join(','.join(map(str,r))+'\n' for r in sorted(out,key=lambda r:r[1]))
def audit(rows):
    by_day={}
    exceptions=[]
    for r in rows:
        name=r['name']
        if name=='grid120': continue # official exclusion for RF sync loss, independent of result
        stamp,on,off,begin,end=(int(r[k]) for k in COLUMNS[1:])
        if not begin<=on<=off<=end: raise ValueError(r)
        day=datetime.fromtimestamp(stamp,tz=timezone.utc).date().isoformat()
        n=end-begin+1 # inclusive logged frames, NOT a verified CSI array size
        pred=(100,n-1-100) # learned parameters: none; 100 Hz, +/-1 s publisher criterion
        real=(on-begin,off-begin)
        out=by_day.setdefault(day,Counter())
        diff=tuple(abs(p-y) for p,y in zip(pred,real))
        out.update(dict(rows=1,onset_exact=int(diff[0]==0),stop_exact=int(diff[1]==0),
                        both_exact=int(diff==(0,0)),both_within_20=int(max(diff)<=20)))
        if max(diff)>0: exceptions.append(dict(name=name,absolute_error_frames=diff))
    return {'by_day':dict(sorted(by_day.items())),'primary':sum(by_day.values(),Counter()),'exceptions':exceptions}
def main():
    p=argparse.ArgumentParser();p.add_argument('--source-export',type=Path,help='Optional CSV export of the first official Measurement_log sheet, not the projection')
    args=p.parse_args(); default=Path(__file__).with_name('frame_columns.csv')
    if args.source_export:
        with args.source_export.open(encoding='utf-8-sig',newline='') as f: data=project(csv.reader(f))
    else: data=default.read_bytes().decode('utf-8')
    digest=hashlib.sha256(data.encode()).hexdigest()
    if digest!=EXPECTED: raise ValueError('source projection changed; do not combine')
    rows=list(csv.DictReader(data.splitlines())); report=audit(rows)
    assert report['primary']['rows']==89 and report['primary']['both_exact']==88
    assert report['primary']['stop_exact']==89 and report['exceptions']==[{'name':'random_rect1','absolute_error_frames':(20,0)}]
    print(json.dumps({'source_projection_sha256':digest,**report},indent=2,sort_keys=True))
if __name__=='__main__': main()
