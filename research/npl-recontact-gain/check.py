"""Independent pure-Python verification and W P1-ID sensitivity, stdlib only."""
import argparse, bisect, hashlib, itertools, json, math, statistics as st, zipfile
from pathlib import Path

p=argparse.ArgumentParser();p.add_argument('--zip',type=Path,default=Path('data.zip'));p.add_argument('--results',type=Path,default=Path(__file__).with_name('results.json'))
arg=p.parse_args();r=json.loads(arg.results.read_text());assert hashlib.sha256(arg.zip.read_bytes()).hexdigest()==r['source_sha256']
av=st.mean
def metrics(x,y):
    dif=[a-b for a,b in zip(x,y,strict=True)]; c=av(dif)
    return dict(full_rms=math.sqrt(av(u*u for u in dif)),signed_level=c,abs_level=abs(c),
        shape_rms=math.sqrt(av((u-c)**2 for u in dif)),minimax_shape=(max(dif)-min(dif))/2,max_abs=max(map(abs,dif)))
def ck(x,y):assert abs(x-y)<2e-8,(x,y)
with zipfile.ZipFile(arg.zip) as z:
    def read(name):
        rows=[list(map(float,s.split())) for s in z.read(name).decode().splitlines() if s[:1] not in '#!']
        return [row[0] for row in rows],[20*math.log10(abs(complex(row[3],row[4]))) for row in rows]
    def att(sys,lab):
        pat=f'data/Main Results/{sys}/{lab}dB_'
        return read(next(i for i in z.namelist() if i.startswith(pat)))
    n_stats=0;n_pred=0;n_w=0;ex=None
    for s,g in r['systems'].items():
        thru=g['device_ids']['thru']
        byside=[]
        for side in [1,2]:
            n=g['p'+str(side)+'_count']
            byside.append([read(f'data/Repeatability Assessment/{s}/Thru_{thru}_P{side}_RA_{j}__CORR.S2P')[1] for j in range(1,n+1)])
        x1,x2=byside; refs=[av(cl) for cl in zip(*x1,strict=True)]
        for mode,rows in [('held_p2_minus_p1',[metrics(x,refs) for x in x2]),('within_p2_leave_one_out',[metrics(x,[av(cl) for cl in zip(*(x2[:i]+x2[i+1:]),strict=True)]) for i,x in enumerate(x2)])]:
            for key,val in g[mode].items():
                d=[m[key] for m in rows]
                for nm,op in [('min',min),('max',max),('median',st.median)]:ck(op(d),val[nm]);n_stats+=1
        for pair,val in g['between_attenuators'].items():
            i,j=map(int,pair.split('-'))
            v=metrics(att(s,i)[1],att(s,j)[1])
            for key in v:ck(v[key],val[key]);n_stats+=1
        if s=='W-Band':
            def describe(a):
                ref=[av(cl) for cl in zip(*a,strict=True)]
                ds=[metrics(x,ref) for x in x2]
                return {k:st.median(y[k] for y in ds) for k in ['abs_level','shape_rms','full_rms']}
            ex={'full':describe(x1),'exclude_unexplained_p1_id_11':describe(x1[:-1]),
                'omit_any_one_p1':{}}
            drops=[describe(x1[:i]+x1[i+1:]) for i in range(len(x1))]
            for k in drops[0]:
                ex['omit_any_one_p1'][k]=[min(d[k] for d in drops),max(d[k] for d in drops)]
        if 'broadband_template_matches' not in g:continue
        for l,outs in g['broadband_template_matches']['rows'].items():
            fs,x=att(s,int(l))
            d={}
            for tmpl in [3,6,10]:
                fb,v=att('Broadband Single-Sweep',tmpl)
                ft=dict(zip(fb,v));assert all(f in ft for f in fs)
                d[tmpl]=metrics(x,[ft[f] for f in fs])
            for k,o in outs.items():
                vals=[d[i][k] for i in [3,6,10]];preds=[i for i in d if d[i][k]==min(vals)]
                assert preds==o['labels_at_min']
                for a,b in zip(vals,o['distances_in_label_order'],strict=True):ck(a,b);n_pred+=1
    print(json.dumps(dict(verified_summary_statistics=n_stats,verified_template_distances=n_pred,W_P1_reference_sensitivity=ex),indent=2))
