#!/usr/bin/env python3
"""Read only the pinned, public synthetic output ledgers. No model imports,
network, checkpoint, simulation, archive script execution, or holdout changes.
Usage: python3 -B code/archive_audit.py PATH_TO_REPOSITORY_AT_00c7d0ce
"""
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
import io,json,re,string,tarfile,zipfile
from pathlib import Path

PIN='00c7d0cefd079d0273605ebf3b72db4c67e6a3d8'
ZIP='native_iq_0p5b_verified/rounds-v07-v21/'
FILES={
'v17':(ZIP+'emf-native-iq-v17.zip','a944830dedc2acd838fb02159b631474949f31a2c59394abcf8a43fd91921824'),
'v20':(ZIP+'emf-native-iq-v20.zip','8184d9084fd015a722748ab6e194420e22bb932db8a5bb7a6e7da787e8d25922'),
'v38b':('v38-domain-gate-dec15/v38-base-execution.tar.xz','81b8bde2ff2af4c72cf096c5cda38b0caf8cfbdeacd1006d82976522b6aa31e7'),
'v38r':('v38-domain-gate-dec15/v38-sole-repair-execution.tar.xz','5d11684e06b47e491994ddf7c3f63803658dffa6dc02a6e48a4f245edadfd448'),
'v39r':('v39-clock-soft-host-dec15/v39-representation-execution.tar.xz','3f4b490fde6f72469bcdccf94679962bafd11ed1dd4bf5f66aace6767ef6d229'),
'v39h':('v39-clock-soft-host-dec15/v39-host-execution.tar.xz','2f86a69aef806b7adf3b1c330abe3f64c3dcba80a54a60b9a21150b78589bae3'),
'v40':('v40-text-measurability-dec15/v40-execution.tar.xz','2d0ff37f51924d1a09052510b7432302e8877e3c2294ea98cd2febb5ab17ddfa'),
'v41':('v41-orthogonal-text-dec15/v41-execution.tar.xz','a9f5e11dcc451dbc157537f8e01849856779e9d917f10249e9bc953679abdeea')}
def raw_archive(root,k):
    path,digest=FILES[k]
    base=Path(root)/'research/stage14_open_signal'
    b=(b''.join((base/(path+f'.part{i:02d}')).read_bytes() for i in range(3))
       if k=='v39r' else (base/path).read_bytes())
    if sha256(b).hexdigest()!=digest:raise ValueError('digest mismatch '+path)
    return b

def take(root,k,*files):
    buf=io.BytesIO(raw_archive(root,k))
    def decode(name,raw):
        if name.endswith('.jsonl'):return [json.loads(t) for t in raw.splitlines()]
        return json.loads(raw)
    if k in ('v17','v20'):
        with zipfile.ZipFile(buf) as z:return [decode(p,z.read(p)) for p in files]
    with tarfile.open(fileobj=buf,mode='r:xz') as t:
        return [decode(p,t.extractfile(p).read()) for p in files]

def old(root):
    a,b=Counter(),Counter()
    for m in (8,9):
        loc,r=take(root,'v17',f'roles-v17/M{m}_ROUTES.json',f'roles-v17/M{m}_SCORES.json')
        for row in loc['rows']:
            for k,v in row['read'].items():a[k]+=v['start']==row['expected']
        for s in range(2):
            c=[q for q in r['cells'] if q['s']==s]
            assert sorted(v['r'] for v in c)==[0,1]
            hits=[v['decoded']==(' first',' second')[v['truth']] for v in c]
            b['native']+=sum(hits);b['AB_both']+=all(hits)
            b['forced']+=sum(v['forced']==v['truth'] for v in c)
    assert a['prequestion_V']==8 and (b['native'],b['AB_both'])==(2,0)
    groups,scores,run=take(root,'v20','roles-v20/AUX_GATE.json','roles-v20/AUX_PRETRAIN.json','roles-v20/RESULT.json')
    c=Counter()
    for g in scores:
        probs={v['r']:v['prob'] for v in g['score']}
        peak=lambda j:probs[j].index(max(probs[j]))
        hits=[v for v in groups['pre']['by_cell'] if (v['m'],v['s'])==(g['m'],g['s'])]
        assert len(hits)==2 and all(peak(v['r'])==v['peak'] for v in hits)
        c['same_AB_peak']+=peak(0)==peak(1)
        c['same_ABC_peak']+=peak(0)==peak(1)==peak(3)
        c['absent_rejected']+=max(probs[3])<0.45
        c['matched']+=sum(v['success'] for v in hits)
        c['AB_both']+=all(v['success'] for v in hits)
    assert len(scores)==8 and c['same_AB_peak']==c['matched']==8 and c['AB_both']==0
    assert run['result']=='AUX_NO_GO_HOST_NOT_LOADED'
    return {'V17':dict(known_mothers=2,branches=8,external_exact=a,outcomes=b),
            'V20':dict(mothers=4,layouts=8,outcomes=c,status=run['result'])}

def overlap(iv,start):
    return iv is not None and min(iv[1],start+768)-max(iv[0],start)>=96

def signal(root,k,d):
    rows,truth=take(root,k,d+'/scores.jsonl',d+'/truth.jsonl')
    tab=defaultdict(lambda:defaultdict(Counter))
    aux=defaultdict(Counter); lows=defaultdict(list)
    for r,t in zip(rows,truth,strict=True):
        c,m=r['condition'],r['mother']
        assert (c,m)==(t['condition'],t['mother'])
        for arm,layouts in r['arms'].items():
            cnt=tab[c][arm];cnt['mothers']+=1
            classes=tr=neg=bad=0
            for l,(v,gt) in enumerate(zip(layouts,t['truth'],strict=True)):
                assert v['store_before']==v['store_after']
                cnt['bytes']=v['bytes']
                order=sorted((0,1),key=lambda j:gt['at'][j])
                for z,j in zip(v['classes'],order,strict=True):
                    classes+=bool(z['class']==gt['k'][j] and overlap(z['interval'],gt['at'][j]))
                for j,z in enumerate(v['refs']):
                    if j<2:
                        tr+=bool(z['decision']=='admit' and overlap(z['interval'],gt['at'][j]))
                        cnt['rejected_true']+=z['decision']=='reject'
                    else:
                        neg+=z['decision']=='reject'
                        bad+=z['decision']=='admit'
                    if k=='v39r' and c=='flat0':
                        lows[arm].append((z['score'],m,l,j))
                    if k=='v39r' and arm in ('RAW_MATCHED','HARD_MAP'):
                        other=r['arms']['R_CLOCKMIX'][l]['refs'][j]
                        aux[c][arm+'_decision_or_interval_diff']+=(z['decision'],z['interval'])!=(other['decision'],other['interval'])
                if k=='v39r' and arm in ('RAW_MATCHED','HARD_MAP'):
                    for j,item in enumerate(v['classes']):
                        other=r['arms']['R_CLOCKMIX'][l]['classes'][j]
                        aux[c][arm+'_class_or_interval_diff']+=(item['class'],item['interval'])!=(other['class'],other['interval'])
            stationary=all(layouts[0]['refs'][i]['interval']==layouts[i+2]['refs'][i]['interval'] for i in range(2))
            cnt.update(dict(true_hits=tr,class_hits=classes,rejected_absent=neg,
                  false_admissions=bad,mothers_with_false=int(bool(bad)),
                  strict=int((classes,tr,neg)==(8,8,32) and stationary)))
    out=dict(by_cell=tab)
    if k=='v39r':
        for c in tab:
            assert all(v['mothers']==64 for v in tab[c].values())
            if c!='flat0':
                assert not any(aux[c].values())
                assert tab[c]['R_CLOCKMIX']['strict']==64
        out['paired_difference']=aux
        result={}
        for arm,records in lows.items():
            pos=[u for u in records if u[3]<2 and u[0] is not None]
            neg=[u for u in records if u[3]>=2 and u[0] is not None]
            assert len(records)==2560
            pmax,nmax=max(pos),max(neg)
            details=dict(true_with_numeric_score=len(pos),neg_with_numeric_score=len(neg),
                   max_true_score_mother_layout_reference=pmax,
                   max_foil_score_mother_layout_reference=nmax,
                   distinct_foil_mothers_at_or_above_max_true=len({m for v,m,l,j in neg if v>=pmax[0]}),
                   true_above_all_foils=sum(s>nmax[0] for s,*_ in pos))
            for index,fam in enumerate(('iid','edit2','edit5','burst8'),1):
                candidates={(m,l,j%2):s for s,m,l,j in neg if j//2==index}
                wins=Counter()
                for s,m,l,j in pos:
                    if (m,l,j) not in candidates:continue
                    wins['comparisons']+=1;wins['true_higher']+=s>candidates[m,l,j]
                    wins['ties']+=s==candidates[m,l,j]
                details[fam]=wins
            result[arm]=details
        assert result['R_CLOCKMIX']['true_above_all_foils']==0
        assert result['B38']['edit2']['true_higher']==508
        assert tab['flat0']['B38']['true_hits']==416 and tab['flat0']['B38']['false_admissions']==12
        out['flat0_exploratory']=result
    return out

def host(root):
    rows,truth=take(root,'v39h','v39-host/run/pred.jsonl','v39-host/run/truth.json')
    reg=string.ascii_uppercase+string.ascii_lowercase+string.digits+'+/'
    cnt=Counter(); by=defaultdict(Counter); changes=Counter()
    def inside(t,a):return t in reg and len(t)==1 and overlap((reg.index(t)*128,reg.index(t)*128+128),a)
    for r,g in zip(rows,truth,strict=True):
        assert (r['condition'],r['m'])==(g['condition'],g['m']) and r['kv_B']==49152
        target=r['m']%2;good=0; n=0
        for l,(u,t) in enumerate(zip(r['outputs'],g['truth'],strict=True)):
            order=sorted(range(2),key=t['at'].__getitem__)
            for role,z in u.items():
                tkn=z['token'];kind=role[0]
                ok=((tkn in (' B',' Q')) if kind=='c' else
                    (len(tkn)==1 and tkn in reg) or (tkn=='-' and kind in 'rv'))
                assert bool(ok)==z['valid']
                cnt['invalid']+=not ok;cnt['space']+=tkn==' '
                if kind=='c':hit=tkn==(' B',' Q')[t['k'][order[int(role[1])]]];cat='class'
                elif kind=='e':hit=inside(tkn,t['at'][order[int(role[1])]]);cat='region'
                elif role[:2]=='rn':
                    hit=tkn=='-';cat='absent';cnt['false_admissions']+=ok and not hit
                elif kind=='v':
                    hit=u['rn:0']['token']=='-' and inside(tkn,t['at'][target]);cat='revision'
                else:
                    i=target if role[:2]=='rt' else int(role[1])
                    hit=inside(tkn,t['at'][i]);cat='true_other_wording' if role[:2]=='rt' else 'true_primary'
                by[cat]['n']+=1;by[cat]['hit']+=hit;good+=hit;n+=1
            if l<2:
                changes['positive_reference_changed_token']+=u['r0:0']['id']!=u['r1:0']['id']
                changes['true_vs_foil_changed_token_wording0']+=u[f'r{target}:0']['id']!=u['rn:0']['id']
                changes['true_vs_foil_changed_token_wording1']+=u['rt:1']['id']!=u['rn:1']['id']
                changes['paired_rows_per_contrast']+=1
        assert n==24
        cnt.update(dict(n=n,correct=good,strict=int(n==good)))
    assert (cnt['n'],cnt['invalid'],cnt['correct'],cnt['false_admissions'])==(1728,1702,2,4)
    return dict(roots=len(rows),counts=cnt,by_task=by,exploratory_token_changes=changes)

def text40(root):
    rows,truth=take(root,'v40','v40-execution/a-run/pred.jsonl','v40-execution/a-run/truth.jsonl')
    c=Counter()
    for r,t in zip(rows,truth,strict=True):
        assert r['id']==t['id']
        for li,lay in enumerate(r['layouts']):
            assert lay['parent_before']==lay['parent_after']
            ev=t['events']
            bins=[z['bins'][li] for z in ev];order=sorted((0,1),key=bins.__getitem__)
            for f in lay['forks']:
                a=f['raw'].strip().removesuffix('.'); k=f['kind'];j=f['ref_index']
                assert a==f['parsed'] and f['valid']
                c['native']+=1
                if k.startswith('class'):c[k]+=a==ev[order[int(k[-1])]]['class']
                if k.startswith('region'):c[k]+=a==f'R{sorted(bins)[int(k[-1])]:02d}'
                if k=='reference':
                    if j==2:
                        c['false_admissions']+=a!='absent'
                        c['false_listed']+=a in [f'R{b:02d}'for b in bins]
                    else:c['true_hits']+=a==f'R{bins[j]:02d}'
                if k=='revision':
                    h=a==f'R{bins[0]:02d}'
                    c['revision_endpoint']+=h
                    c['revision_joint']+=h and f['revision_prior']['raw'].strip()=='absent'
    assert len(rows)==64 and c['native']==4096 and c['false_admissions']==512
    assert c['true_hits']==1024 and c['revision_endpoint']==497
    return dict(roots=len(rows),counts=c)

def text41(root):
    out={}
    for split in ('a-dev','a-repair-dev','a-run'):
        d='v41-execution/'+split
        rows,truth=take(root,'v41',d+'/pred.jsonl',d+'/truth.jsonl')
        c,extras=Counter(),Counter(); signs=Counter(); sites=defaultdict(Counter)
        for r,t in zip(rows,truth,strict=True):
            assert r['id']==t['id']
            delta=0
            for lay in r['layouts']:
                assert lay['parent_before']==lay['parent_after']
                for f in lay['forks']:
                    mode=f['mode'];j=f['ref_index'];w=f['wording']
                    a=f['raw'].strip().removesuffix('.')
                    c['native']+=1
                    if mode=='A1':
                        c['true_yes' if j<2 else 'false_yes']+=a=='YES'
                        c['A1_valid']+=a in ('YES','NO')
                    elif mode=='A2':
                        correct_format=(a=='ABSENT NONE' or re.fullmatch(r'PRESENT R(?:[0-5][0-9]|6[0-3])',a) is not None)
                        assert correct_format==f['valid']
                        c['A2_invalid']+=not correct_format
                        starts_yes=f['first_token']['raw']==' YES'
                        extras[f'wording{w}_'+('true' if j<2 else 'foil')+'_firstYES']+=starts_yes
                        if w==0:
                            delta+=int(starts_yes)*(1 if j<2 else -1)
                            site=t['foils'][j%2]['mutated_index']+1
                            sites[site]['true' if j<2 else 'foil']+=starts_yes
                            sites[site]['paired_rows']+=j<2
                    elif mode=='A3':
                        earlier=f['revision_prior']['raw'].strip().removesuffix('.')
                        c['A3_eligible']+=earlier=='NO';c['A3_endpoint']+=a=='YES'
                        c['A3_joint']+=earlier=='NO' and a=='YES'
                    else:raise ValueError("Unknown mode")
            signs['positive' if delta>0 else 'negative' if delta<0 else 'tied']+=1
        out[split]=dict(roots=len(rows),counts=c,A2_exploratory=extras,root_delta_sign_wording0=signs,mutation_position_1based_exploratory=sites)
    assert len(rows)==64 and (c['native'],c['false_yes'],c['A2_invalid'],c['A3_joint'])==(5120,1024,2048,0)
    assert (signs['positive'],signs['negative'],signs['tied'])==(39,5,20)
    return out

def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('root',type=Path)
    root=parser.parse_args().root
    result=dict(ref=PIN, input_sha256={k:v[1]for k,v in FILES.items()},**old(root),
        V38_base=signal(root,'v38b','v38-base/held'),
        V38_repair=signal(root,'v38r','v38-repair/repair_held'),
        V39_rep=signal(root,'v39r','v39-execution/held'),V39_host=host(root),
        V40=text40(root),V41=text41(root))
    print(json.dumps(result,sort_keys=True,indent=2,allow_nan=False))
if __name__=='__main__':
    if not __debug__:raise RuntimeError("Assertions must be enabled")
    main()
