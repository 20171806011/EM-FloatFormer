"""Geometry-only BRAMS compatibility of GMN measured intervals."""
import argparse, struct, json, hashlib
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path
import numpy as np

STATIONS = ('BEGENT','BEHASS','BEHUMA','BELEUV','BELIEG','BEOUDS')
TX = 'BEDOUR'
ROOT=Path(__file__).resolve().parent

def ecef(lat, lon, height_m):
    a,f=6378137,1/298.257223563
    l,g=np.radians([lat,lon])
    e=f*(2-f)
    n=a/np.sqrt(1-e*np.sin(l)**2)
    return np.array([(n+height_m)*np.cos(l)*np.cos(g),
                     (n+height_m)*np.cos(l)*np.sin(g),
                     (n*(1-e)+height_m)*np.sin(l)])

def braid(b):
    assert b[:4]==b'RIFF' and b[8:12]==b'WAVE'
    i=12
    while i+8<=len(b):
        k,n=struct.unpack_from('<4sI',b,i)
        i+=8
        if k==b'BRA1':
            assert n==626
            a=struct.unpack_from('<H2d2Q5d2H5d6s6s6s',b,i)
            return list(a[5:8]), list(a[12:15]), *(x.decode() for x in a[17:20])
        i+=n+(n%2)
    raise ValueError('Missing BRA1')

def metadata(prefix):
    dat={}
    for s in STATIONS:
        b=(prefix/(s+'_SYS001.hdr')).read_bytes()
        t,r,k,_,z=braid(b)
        assert (k,z)==(TX,s),(k,z)
        dat[s]={'tx':t,'rx':r,'sha256_first_2048':hashlib.sha256(b).hexdigest()}
    for s in (TX,*STATIONS):
        row=json.loads((prefix/(s+'.json')).read_bytes())
        assert row["location_code"]==s
        point=[row[k] for k in ('latitude','longitude','altitude')]
        point[2]*=1000
        dat.setdefault(s,{})['api']=point
    return dat

def event_rows(path):
    for line in path.read_text().splitlines():
        if not line.strip() or line.startswith('#'):
            continue
        row=[x.strip() for x in line.split(';')]
        assert len(row)==86
        dt=datetime.fromisoformat(row[2]).replace(tzinfo=timezone.utc)
        if dt.date().isoformat()!='2026-08-12' or dt.hour not in (1,2):
            continue
        if not any(x.startswith('BE') for x in row[85].split(',')):
            continue
        a,b=(ecef(float(row[i]),float(row[i+2]),1000*float(row[i+4]))
             for i in (63,69))
        yield row[0],round(dt.timestamp()*1e6),row[4],a,b,float(row[75])

def reflection(a,b,t,r):
    v=b-a
    if not np.isfinite(np.r_[a,b,t,r]).all() or np.linalg.norm(v)==0:
        return None
    unit=v/np.linalg.norm(v)
    def derivative(u):
        p=a+u*v
        return sum(np.dot(p-q,unit)/np.linalg.norm(p-q) for q in (t,r))
    lo,hi=0.,1.
    if not derivative(lo)<0<derivative(hi):
        return None
    for _ in range(42):
        u=(lo+hi)/2
        if derivative(u)<0:
            lo=u
        else:
            hi=u
    u=(lo+hi)/2
    assert abs(derivative(u))<1e-9
    p=a+u*v
    return (float(u),float(sum(np.linalg.norm(p-q) for q in (t,r))))

def main(catalog, md):
    sha=hashlib.sha256(catalog.read_bytes()).hexdigest()
    assert sha=='ffe1c0af4241a6cbcfeb424d44a0e6cfb7f82541611596594cd8089c0913429c'
    variants={
        'api':{s:(ecef(*md[TX]['api']),ecef(*md[s]['api'])) for s in STATIONS},
        'bra1':{s:(ecef(*md[s]['tx']),ecef(*md[s]['rx'])) for s in STATIONS},
        'header_rx_only':{s:(ecef(*md[TX]['api']),ecef(*md[s]['rx'])) for s in STATIONS},
        'header_tx_only':{s:(ecef(*md[s]['tx']),ecef(*md[s]['api'])) for s in STATIONS},
    }
    events=[]
    for id,us,shower,a,b,d in event_rows(catalog):
        assert d>0 and np.linalg.norm(a-b)>0 and np.isfinite(np.r_[a,b]).all()
        e=dict(id=id,begin=us,shower=shower,duration=d)
        for variant,links in variants.items():
            e[variant]={}
            for s,(t,r) in links.items():
                hit=reflection(a,b,t,r)
                if hit is not None:
                    u,length=hit
                    e[variant][s]=dict(time=us+round(d*u*1e6),u=u,path_m=length)
        events.append(e)
    out={'n':len(events),'perseids':sum(e['shower']=='PER' for e in events)}
    for v in variants:
        out[v]=dict(by_station={s:sum(s in e[v] for e in events) for s in STATIONS},
                    link_count=dict(sorted(Counter(len(e[v]) for e in events).items())))
    def route(e,v,offer=STATIONS):
        eligible={s:z['path_m'] for s,z in e[v].items() if s in offer}
        return min(eligible,key=eligible.get) if eligible else None
    matched=[abs(e['api'][s]['time']-e['bra1'][s]['time'])/1000
             for e in events for s in e['api'].keys()&e['bra1'].keys()]
    out.update(different_eligible_sets=sum(set(e['api'])!=set(e['bra1']) for e in events),
               different_selected_radio=sum(route(e,'api')!=route(e,'bra1') for e in events),
               no_geometry_in_either=sum(not (e['api'] or e['bra1']) for e in events),
               any_common_station=sum(bool(e['api'].keys()&e['bra1'].keys()) for e in events),
               intersect_humain=sum('BEHUMA' in e['api'] and 'BEHUMA' in e['bra1'] for e in events),
               common_links=len(matched), common_time_abs_diff_ms=np.quantile(matched,[.5,.95,1]).tolist())
    out['different_set_vs_api_by_swap']={v:sum(set(e['api'])!=set(e[v]) for e in events)
                                         for v in ('header_rx_only','header_tx_only')}
    out['tx_offset_m']={s:round(float(np.linalg.norm(variants['api'][s][0]-variants['bra1'][s][0])),3)
                        for s in STATIONS}
    out['rx_offset_m']={s:round(float(np.linalg.norm(variants['api'][s][1]-variants['bra1'][s][1])),3)
                        for s in STATIONS}
    out['eligible_set_ambiguity_by_station']={s:sum((s in e['api'])!=(s in e['bra1']) for e in events)
                                              for s in STATIONS}
    return out,events

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('catalog',type=Path)
    parser.add_argument('--metadata-source',type=Path,help='Directory of original public API JSON and WAV header prefixes')
    parser.add_argument('--events',type=Path,help='Optional local per-trajectory result, not required for geometry report')
    a=parser.parse_args()
    md=metadata(a.metadata_source) if a.metadata_source else json.loads((ROOT/'coordinates.json').read_text())
    if a.metadata_source: (ROOT/'coordinates.json').write_text(json.dumps(md,indent=2)+'\n')
    out,e=main(a.catalog,md)
    print(json.dumps(out,indent=2))
    if a.events: a.events.write_text(json.dumps(e))
