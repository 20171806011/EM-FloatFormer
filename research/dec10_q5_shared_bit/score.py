"""The scorer uses frozen buffers and labels, never the raw WAV or matched projections."""
import argparse
from collections import defaultdict
import json
from pathlib import Path
import numpy as np
from source import CODECS,digest,read_json

def unpack(h,k):
    raw=bytes.fromhex(h)
    if len(raw)!=(k+7)//8:raise ValueError('incorrect stored width')
    mu=np.unpackbits(np.frombuffer(raw,dtype=np.uint8),bitorder='little')
    if len(mu)<k or np.any(mu[k:]):raise ValueError('unexpected padding')
    return mu[:k].tolist()

def code_solutions(c,n,j):
    codes={}
    for k in CODECS:
        w={'shared':1,'short_only':1,'long_only':1,'both_two_bit':2,'zero':0}[k]
        if c['bits_per_trial'][k]!=w:raise ValueError('retained bit width mismatch')
        h=c['caches_packed'][k]
        v=unpack(h,n*w)
        if k=='shared': codes[k]=[(e,e) for e in v]
        elif k=='short_only': codes[k]=[(e,1) for e in v]
        elif k=='long_only': codes[k]=[(1,e) for e in v]
        elif k=='both_two_bit': codes[k]=list(zip(v[::2],v[1::2]))
        else: codes[k]=[(1,1)]*n
    return {k:v[j] for k,v in codes.items()} if j is not None else codes

def tally(rs):
    result={}
    for k in CODECS:
        n=len(rs); a=sum(r['correct'][k][0] for r in rs); b=sum(r['correct'][k][1] for r in rs)
        c=sum(all(r['correct'][k]) for r in rs)
        result[k]={'S':a,'R':b,'both':c,'trials':n,'average_correct':(a+b)/(2*n)}
    return result

def gap(x):
    return x['shared']['average_correct']-max(x[k]['average_correct'] for k in ('short_only','long_only'))

def stat(xs):
    return [min(xs),float(np.median(xs)),max(xs)]

def main(p,seal):
    if digest(p/'commit.json')!=seal:raise ValueError('wrong forecast identity')
    c=read_json(p/'commit.json');t=read_json(p/'truth.json')
    if seal!=t['commit_sha256'] or set(c['tokens'])!=set(t['rows']) or len(c['tokens'])!=len(t['rows']):
        raise ValueError('ID mismatch across commitment and truth')
    choices=code_solutions(c,len(c['tokens']),None)
    out=[]; nights=defaultdict(list);parents=defaultdict(list);modes=defaultdict(list);rrms=[[],[],[]]
    for j,u in enumerate(c['tokens']):
        r=t['rows'][u]
        s,l=int(r['s']>0),int(r['r']>0)
        b={k:choices[k][j] for k in CODECS}
        hit={k:[v[0]==s,v[1]==l] for k,v in b.items()}
        e=r|{'correct':hit,'id':u}
        nights[r['day']].append(e);parents[(r['day'],r['station'])].append(e);modes[r['mode']].append(e)
        out.append(e)
        for i,ratio in enumerate(r['rms_ratios_short_early_late']):
            rrms[i].append(ratio)
    night={n:tally(v) for n,v in nights.items()}
    full=tally(out)
    assert all(len(y)==16 for y in parents.values()) and sorted(nights)==[10,11,14,15]
    assert all(len(y)==96 for y in nights.values()) and len(out)==384
    assert full['zero']['S']==full['zero']['R']==192 and full['zero']['both']==96
    assert all(full[k]['both']<=len(out)//2 for k in ('shared','short_only','long_only'))
    res={'commit_sha256':seal,'truth_sha256':digest(p/'truth.json'),
         'blind_sha256':c['blind_sha256'],
         'max_amplitude_recomputation_deviation':t['max_amplitude_recomputation_deviation'],
         'gate':'FINITE_GO' if gap(full)>0 and all(gap(r)>0 for r in night.values()) else 'FINITE_NO_GO',
         'group_gap':{'pooled':gap(full),**{str(n):gap(v) for n,v in night.items()}},
         'pooled':full,'by_day':night,'by_mode':{m:tally(y) for m,y in modes.items()},
         'by_parent':{f'{n}-{s}':tally(y) for (n,s),y in parents.items()},
         'injected_over_raw_rms_short_early_late':list(map(stat,rrms)),
         'short_injected_over_raw_rms_below_one':sum(x<1 for x in rrms[0]),
         'both_query_receipts':out}
    print(json.dumps(res,separators=(',',':'),sort_keys=True,allow_nan=False))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('out',type=Path);p.add_argument('--seal',required=True)
    a=p.parse_args();main(a.out,a.seal)
