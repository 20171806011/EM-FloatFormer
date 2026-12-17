"""NPL OnMicro 22658069: readouts from genuine repeated on-wafer landings."""
import argparse, hashlib, io, itertools, json, re, urllib.request, zipfile
from pathlib import Path
import numpy as np

URI='https://zenodo.org/records/22658069/files/data.zip?download=1'
SHA='cc60416c8c9f69e49783a8c6d669ccbc6bbeacde9644163f0f6b743a48d7d4cf'
SYSTEMS=('Broadband Single-Sweep','Coaxial','W-Band','D-Band','G-Band')
BROAD=SYSTEMS[0]; LABELS=(3,6,10)
def load(path):
    blob=path.read_bytes(); assert hashlib.sha256(blob).hexdigest()==SHA
    holds={s:{} for s in SYSTEMS}; atts={s:{} for s in SYSTEMS}; ids={}; grids={}; fs=set(); counts={}
    with zipfile.ZipFile(io.BytesIO(blob)) as z:
        for n in z.namelist():
            if not n.endswith('.S2P'):continue
            _,cat,s,name=n.split('/')
            counts[cat]=counts.get(cat,0)+1
            if name.startswith('Loads_'):continue
            buf=z.read(n); assert buf not in fs;fs.add(buf)
            ln=buf.splitlines(); assert ln[1].strip()==b'# Hz S RI R 50.0' and b'ReS11 ImS11 ReS21 ImS21' in ln[2]
            a=np.loadtxt(io.BytesIO(buf),comments=('!','#')); f=a[:,0]
            x=20*np.log10(np.hypot(a[:,3],a[:,4]))
            assert np.isfinite(x).all() and np.all(np.diff(f)>0)
            if s in grids:assert np.array_equal(grids[s],f)
            else:grids[s]=f
            if cat=='Main Results':
                mat=re.fullmatch(r'(\d+)dB_Attenuator_(\d+)__CORR.S2P',name);L=int(mat[1])
                assert L not in atts[s]; atts[s][L]=x
                ids.setdefault(s,{})[str(L)+'dB']=mat[2]
            else:
                assert cat=='Repeatability Assessment'
                mat=re.fullmatch(r'Thru_(\d+)_P([12])_RA_(\d+)__CORR.S2P',name)
                k=(int(mat[2]),int(mat[3])); assert k not in holds[s]
                holds[s][k]=x
                prev=ids.setdefault(s,{}).setdefault('thru',mat[1]);assert mat[1]==prev
    return holds,atts,ids,grids,counts

def distances(a,b):
    x=a-b; c=x.mean()
    return {'signed_level':float(c),'abs_level':float(abs(c)),'shape_rms':float(np.sqrt(np.mean((x-c)**2))),
            'full_rms':float(np.sqrt(np.mean(x*x))),'max_abs':float(np.max(np.abs(x))),'minimax_shape':float(np.ptp(x)/2)}
def stats(block):
    return {k:{q:op([r[k] for r in block]) for q,op in [('min',min),('median',lambda x:float(np.median(x))),('max',max)]} for k in block[0]}
def rounded(x):
    if isinstance(x,dict):return {k:rounded(v) for k,v in x.items()}
    if isinstance(x,(tuple,list)):return [rounded(v) for v in x]
    if isinstance(x,float):return round(x,9)
    return x
def run(path):
    reps,att,ids,f,counts=load(path)
    out=dict(source_sha256=SHA,archive_file_counts=counts,systems={})
    for s in SYSTEMS:
        def port(p):return sorted([(i,x) for (side,i),x in reps[s].items() if side==p])
        p1,p2=port(1),port(2)
        assert [i for i,_ in p1]==list(range(1,len(p1)+1)) and [i for i,_ in p2]==list(range(1,len(p2)+1))
        assert set(att[s])==set(LABELS)
        x1=np.stack([x for _,x in p1]);x2=np.stack([x for _,x in p2]);ref=x1.mean(axis=0)
        fixed=[distances(x,ref) for x in x2]
        within=[distances(x,np.delete(x2,k,axis=0).mean(axis=0)) for k,x in enumerate(x2)]
        pairs={f'{i}-{j}':distances(att[s][i],att[s][j]) for i,j in itertools.combinations(LABELS,2)}
        F,W,B=stats(fixed),stats(within),stats(list(pairs.values()))
        out['systems'][s]=group=dict(device_ids=ids[s],p1_count=len(p1),p2_count=len(p2),freq_bins=len(f[s]),
            native_freq_GHz=[float(f[s][0]/1e9),float(f[s][-1]/1e9)],held_p2_minus_p1=F,
            held_p2_rows=[dict(reland_id=k,**row) for (k,_),row in zip(p2,fixed)],within_p2_leave_one_out=W,between_attenuators=pairs,
            held_thru_max_below_comparator_min={k:F[k]['max']<B[k]['min'] for k in ('full_rms','shape_rms')})
        if s==BROAD:continue
        good=(f[s]>=f[BROAD][0])&(f[s]<=f[BROAD][-1]); x=f[s][good]
        templates={l:np.interp(x,f[BROAD],att[BROAD][l]) for l in LABELS}
        group['broadband_template_matches']=dict(n_test_bins=len(x),n_exact_grid_points=int(np.isin(x,f[BROAD]).sum()),rows={})
        for y in LABELS:
            ds={l:distances(att[s][y][good],templates[l]) for l in LABELS}
            group['broadband_template_matches']['rows'][str(y)]={typ:{'labels_at_min':[l for l in LABELS if ds[l][typ]==min(v[typ] for v in ds.values())],
                'distances_in_label_order':[ds[l][typ] for l in LABELS]} for typ in ('full_rms','shape_rms')}
    return rounded(out)
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--zip',type=Path,default=Path('data.zip'));ap.add_argument('--fetch',action='store_true')
    args=ap.parse_args()
    if args.fetch and not args.zip.exists():
        blob=urllib.request.urlopen(URI,timeout=120).read()
        if hashlib.sha256(blob).hexdigest()!=SHA:raise ValueError('Source hash differs')
        args.zip.write_bytes(blob)
    print(json.dumps(run(args.zip),indent=2,allow_nan=False))
