"""Make all route choices before waveform inspection."""
from pathlib import Path
import json, sys
import collections
from datetime import datetime,timezone
from geometry import STATIONS, TX, ecef, reflection
from unpack import load_metadata

def choose(cat,meta,coords):
    assert __import__('hashlib').sha256(cat.read_bytes()).hexdigest()=='ffe1c0af4241a6cbcfeb424d44a0e6cfb7f82541611596594cd8089c0913429c'
    menu={s:[m for m in meta if m['location_code']==s] for s in STATIONS}
    api={s:(ecef(*coords[TX]['api']),ecef(*coords[s]['api'])) for s in STATIONS}
    hdr={s:(ecef(*coords[s]['tx']),ecef(*coords[s]['rx'])) for s in STATIONS}
    events=[]
    files={}
    for l in cat.read_text().splitlines():
        if not l.strip() or l.startswith('#'): continue
        r=[s.strip() for s in l.split(';')]
        if not r[2].startswith(('2026-08-13 00:','2026-08-13 01:')) or not any(s.startswith('BE') for s in r[85].split(',')): continue
        t=round(datetime.fromisoformat(r[2]).replace(tzinfo=timezone.utc).timestamp()*1e6)
        a,b=(ecef(*[float(r[i]),float(r[i+2]),float(r[i+4])*1000]) for i in (63,69))
        links={key:{s:reflection(a,b,*p) for s,p in m.items()} for key,m in [('api',api),('hdr',hdr)]}
        for key in links: links[key]={s:z[1] for s,z in links[key].items() if z is not None}
        n=min(links['api'],key=links['api'].get) if links['api'] else None
        ss=links['api'].keys() & links['hdr'].keys()
        y=min(ss,key=links['api'].get) if ss else None
        e=dict(id=r[0],us=t,nominal=n,robust=y,api=sorted(links['api']),hdr=sorted(links['hdr']))
        e['files']={}
        if y:
            for s in sorted(set([y,'BEHUMA',n])):
                found=[m for m in menu[s] if m['precise_start']+40_000_000<=t<=m['precise_end']-12_000_000]
                assert len(found)<=1
                if found:
                    m=found[0]; e['files'][s]=m['wav_name']
                    files[m['wav_name']]=m
        events.append(e)
    paired=[e for e in events if e['robust'] and {e['robust'],'BEHUMA'} <= e['files'].keys()]
    out={e['files'][s] for e in paired for s in e['files']}
    return events,[files[k] for k in sorted(out)]
if __name__=='__main__':
    p=Path(sys.argv[1])
    e,m=choose(p,load_metadata(),json.loads(Path('coordinates.json').read_text()))
    Path('routes-local.json').write_text(json.dumps(e))
    Path('manifest.json').write_text(json.dumps(m,indent=2)+'\n')
    print(len(e),collections.Counter(x['robust'] for x in e),len(m))
