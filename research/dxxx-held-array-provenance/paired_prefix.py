"""Two pinned short raw prefixes. Compare common timestamps only after independent geometry check."""
from replay import fields,one,masked,feature_map,sha
from pathlib import Path
from array import array
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json,struct,sys,math,time,urllib.request
from cmath import phase
FILES={"complete":(148788,3516436638,8929,48),"reduced":(166001,3432807044,8902,47)}
N=8
def extract(tag,cache):
    fid,length,n,k=FILES[tag];stride=length//n;assert length==n*stride
    size=N*stride
    path=cache/(tag+'.bin')
    if not path.exists():
        def part(j):
            lo=j*stride; hi=lo+stride-1
            for attempt in range(3):
                try:
                    req=urllib.request.Request(f'https://darus.uni-stuttgart.de/api/access/datafile/{fid}?prefix_row={j}&try_n={attempt}',
                              headers={'Range':f'bytes={lo}-{hi}','Accept-Encoding':'identity'})
                    with urllib.request.urlopen(req,timeout=30) as r:
                        assert r.status==206 and r.headers.get('Content-Range')==f'bytes {lo}-{hi}/{length}'
                        z=r.read(stride+1);assert len(z)==stride
                    return z
                except Exception:
                    if attempt==2: raise
                    time.sleep(1+attempt)
        with ThreadPoolExecutor(2) as pool: b=b''.join(pool.map(part,range(N)))
        path.write_bytes(b)
    b=path.read_bytes();assert len(b)==size
    def tensor(m,key):
        return fields(one(fields(one(m[key],1)),1))
    ts={}
    for j in range(N):
        rec=b[j*stride:(j+1)*stride]; nn,hh=struct.unpack_from('<QI',rec); payload=rec[12:-4]
        assert nn==len(payload) and hh==masked(rec[:8]) and masked(payload)==struct.unpack('<I',rec[-4:])[0]
        m=feature_map(payload); u=one(fields(one(m['time'],2)),1); t=struct.unpack('<f',u)[0]
        assert t not in ts
        p=tensor(m,'pos-tachy'); assert one(p,1)==2
        pos=one(p,4);assert len(pos)==24
        v=tensor(m,'csi');assert one(v,1)==1 and [one(fields(z),1) for z in fields(one(v,2))[2]]==[k,1024,2]
        csi=one(v,4)
        assert len(csi)==k*8192
        ts[t]=(j,pos,csi)
    return tag,(ts,sha(b))
def stats(cache):
    cache.mkdir(exist_ok=True,parents=True)
    with ThreadPoolExecutor(2) as pool: xx=dict(pool.map(lambda t:extract(t,cache),FILES))
    (x,xh),(y,yh)=xx['complete'],xx['reduced']
    matches=[]
    for t in sorted(x.keys() & y.keys()):
        a,p,h=x[t];b,q,g=y[t]
        # Physical antenna slot correspondence: remove complete 45; 46/47 become reduced 45/46.
        h=h[:45*8192]+h[46*8192:]
        assert len(h)==len(g)==47*8192
        pairs=list(zip(struct.iter_unpack('<ff',h),struct.iter_unpack('<ff',g)))
        p1=math.fsum(a*a+b*b for (a,b),_ in pairs);p2=math.fsum(c*c+d*d for _,(c,d) in pairs)
        z=complex(math.fsum(a*c+b*d for (a,b),(c,d) in pairs),math.fsum(a*d-b*c for (a,b),(c,d) in pairs))
        matches.append({'time_s':t,'complete_row':a,'reduced_row':b,'same_position_bytes':p==q,
            'retained_CSI_byte_identical':h==g,'all_bin_abs_complex_corr':round(abs(z)/math.sqrt(p1*p2),9),
            'overall_power_ratio_dB':round(10*math.log10(p2/p1),9)})
    return {'file':'d006','rows_each':N,'prefix_sha256':{'complete':xh,'reduced':yh},
        'complete_time_range_s':[min(x),max(x)],'reduced_time_range_s':[min(y),max(y)],'matches_by_exact_time':matches}
if __name__=='__main__':print(json.dumps(stats(Path(sys.argv[1])),indent=2))
