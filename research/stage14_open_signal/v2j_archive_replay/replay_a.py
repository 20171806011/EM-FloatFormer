#!/usr/bin/env python3
"""V2-I historical role replay. Python 3.9+. Pass results_phase2_v2 directory as argv[1]."""
import hashlib, json, math, sys
from collections import Counter
from pathlib import Path

folder = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent.parent / 'results_phase2_v2'
seeds = (2241900,2242900,2243900,2244900,2245900)
arms = {'C25':'v2f_ext_c_g025','S3':'v2i_s3'}
prec = ('fp32','bf16')

def check(ok, msg):
    if not ok:
        raise ValueError(msg)

def load(tag, sha):
    data = (folder / f"phase2_v2i_{tag}_cpu_audit.json").read_bytes()
    lf = data.replace(b'\r\n',b'\n')
    check(hashlib.sha256(lf).hexdigest()==sha, tag)
    print(tag, "LF bytes",len(lf),"LF SHA256",sha)
    x = json.loads(lf)
    check(x['status']=='COMPLETE' and x['classification']=='DIAGNOSTIC_HISTORY_ONLY'
          and x['selected_arm'] is None and not x['phase3a_admitted'] and x['gpu_spend_usd']==0, tag)
    return x

def ids(bits):
    check(len(bits)==512 and set(bits)<={0,1}, "bad parent vector")
    return {i for i,v in enumerate(bits) if v}

def direction(ep, row, target, sign):
    outputs = row['outputs']
    check(len(outputs)==len(target)==1024, 'member length')
    if ep=='AMP':
        ok = [(y[0]>=0)==(sign*t==1) for y,t in zip(outputs,target)]
    else:
        angle = (math.atan2(y[1],y[0])-sign*t for y,t in zip(outputs,target))
        ok = [abs(math.remainder(x,math.tau)) <= math.pi/4 for x in angle]
    result = {i for i in range(512) if ok[i] and ok[i+512]}
    check(result==ids(row['pair_pass']) and sum(ok)==row['member_count'],'member decode')
    return result

def w(r,ep,target):
    result = direction(ep,r['fwd'],target,1) & direction(ep,r['rev'],target,-1)
    check(result==ids(r['worst_orientation_bits']) and len(result)==r['worst_orientation_both_correct'], "W")
    return result

print("Source revision 1619bded35762e98aa66f8712908e0dc6be211cf | DIAGNOSTIC_HISTORY_ONLY")
a = load('5seed_confirm','44155c05ea3b26ec5fdb4dee61ac702c6051d281f37f5f06fc20a9d1824a6090')
screen = load('s3_s4_screen',a['screen_sha256'])
check(a['head']==screen['head'] and a['W_ARM']==screen['screen_winner']==arms['S3'], 'source')
gates = a['v2i_go_nogo_summary']
print("Run HEAD", a['head'], "seeds", *seeds, "| N=512 per cell")
print("Historical S3 failed cells",dict(Counter(k.split('/')[0] for k in gates['failed_cells'])))
print("Rows: cell arm worst_FP worst_BF B_FP B_BF L floor(461). Comparisons: C25 vs S3.")
for ep,epkey in [('AMP','amplitude_ordering'),('C5','continuous_c5_phase')]:
    e = a['endpoints'][epkey]
    old = screen['endpoints'][epkey]
    check(e['reused_screen']==[f"full116_qr_plus_v2i_s3_s{s}" for s in seeds[:2]],ep)
    check(all(e['full116'][tag]==old['full116'][tag] for tag in e['reused_screen']), 'screen reuse')
    for split,key in [('P','phase2_promotion'),('H','phase2_heldout_tpl')]:
        panel = gates['role'][epkey+'/'+key]
        comp = panel['comparisons'][arms['C25']]
        check(comp['matched_seeds']==list(seeds) and comp['protocol']=='S_absorb','seed protocol')
        sets, scores, events = {}, {}, []
        for arm, name in arms.items():
            raw = [e['full116'][f'full116_qr_plus_{name}_s{s}']['scores'][key] for s in seeds]
            target = e['slices'][key]['targets']
            pairs = [tuple(w(row[q],ep,target) for q in prec) for row in raw]
            sets[arm] = pairs
            fp,bf = zip(*pairs)
            lo,lb = min(map(len,fp)), min(map(len,bf))
            bfp,b = set.intersection(*fp), set.intersection(*bf)
            loss = set.union(*(x-y for x,y in pairs))
            saved = e['five_seed'][name][key]
            pair = saved['paired']['worst']
            check(saved['worst_seed_W']=={'fp32':lo,'bf16':lb},'min W')
            check((b,loss)==(ids(pair['intersection_bits']),ids(pair['one_way_loss_bits'])),'B,L bits')
            check((len(bfp),len(b),len(loss))==(pair['B_fp32'],saved['B_5seed'],saved['L_5seed']),'B,L counts')
            scores[arm] = (lo,lb,b,loss)
            print(ep,split,arm,lo,lb,len(bfp),len(b),len(loss),min(lo,lb,len(b))>=461)
            for seed,(x,y),row in zip(seeds,pairs,raw):
                for i in sorted(x-y):
                    direction_lost = [k for k in ('fwd','rev') if not row['bf16'][k]['pair_pass'][i]]
                    events.append(f"  L {arm} {direction_lost} {seed} parent_index_0based={i} {e['slices'][key]['strata'][i]} {e['slices'][key]['templates'][i]}")
                    if ep=='C5' and 'fwd' in direction_lost:
                        for m in (i,i+512):
                            angle = [math.atan2(*reversed(row[q]['fwd']['outputs'][m])) for q in prec]
                            err = [math.degrees(abs(math.remainder(t-target[m],math.tau))) for t in angle]
                            events.append(f"    member {m} FP32/BF16 abs error (degrees) {err}, limit 45")
        for seed,c,s in zip(seeds,sets['C25'],sets['S3']):
            if c!=s:
                for q,x,y in zip(prec,c,s):
                    print(f"  {seed} {q} W {len(x)}/{len(y)} C25_only/S3_only={len(x-y)}/{len(y-x)} delta={len(x)-len(y):+}")
        for event in events:
            print(event)
        c,d = scores['C25'],scores['S3']
        for j,axis in enumerate(('B','L'),2):
            x,y = c[j],d[j]
            check((len(x-y),len(y-x))==(comp[axis]['lost'],comp[axis]['won']), 'paired counts')
            print(f"  {axis} C25_only/S3_only={len(x-y)}/{len(y-x)}")
        labels = ('W_FP32','W_BF16','B','L')
        fails = [k for k,x,y in zip(labels,(*c[:2],len(c[2]),-len(c[3])),(*d[:2],len(d[2]),-len(d[3]))) if x<y]
        print("  V2-I S3 role passed",panel['passed'],"| hypothetical reverse C25 deficits",fails)
print("Verified 4 reused screen fits, 163840 member decisions, 160 direction vectors, 80 W vectors, 8 five-seed summaries. No V2-J decision.")
