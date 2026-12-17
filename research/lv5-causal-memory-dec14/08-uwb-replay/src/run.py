"""Offline two-pass runner. No archive code is imported. Python 3.11+, no dependencies."""
import csv,hashlib,io,json,sys,zipfile
from collections import Counter,defaultdict
from decimal import Decimal as D, getcontext
from pathlib import Path
from score import challenge, score, digest, PREF, HERE, Q
getcontext().prec=60
ZIP='95dc02e6075eecc766be78fa9af63158b81f6072cbdc007d23127848dc8d84b6'
MD5='ca12084d867626d072161694704f9d83'
ROOT='dataset-v1.0/'
PAIR=('A1','A5')
TAGS=('T1','T2','T3')
eps=D('1e-9')
K=D('4.6917639786159e-3')
def dump(obj):
    return json.dumps(obj,sort_keys=True,ensure_ascii=True,indent=2)+'\n'
def check_file(f):
    assert f.stat().st_size==225601455
    with f.open('rb') as io1,f.open('rb') as io2:
        assert hashlib.file_digest(io1,'sha256').hexdigest()==ZIP
        assert hashlib.file_digest(io2,'md5').hexdigest()==MD5
def read(z,f):
    with z.open(ROOT+f) as stream:
        with io.TextIOWrapper(stream,encoding='utf-8-sig',newline='') as csv_in:
            obj=csv.DictReader(csv_in)
            assert len(set(obj.fieldnames))==len(obj.fieldnames)
            for r in obj:
                assert None not in r and None not in r.values()
                yield r
def manifest(z):
    assert len(z.namelist())==len(set(z.namelist()))
    inventory={}
    for row in read(z,'file-inventory.csv'):
        name=row['relative_path']
        assert name not in inventory
        inventory[name]=(int(row['bytes']),row['sha256'])
    files=['CITATION.cff','LICENSE','README.md','data-reuse.md',
           'data-dictionary/static-columns.csv','dataset-v1.0-manifest.csv']
    recordings={}
    for item in read(z,files[-1]):
        if item['recording_type']!='static':continue
        sid=item['recording_id']
        assert item['include_v1']=='yes' and item['reference_type']=='surveyed_static_antenna_xyz'
        assert sid not in recordings and item['path']=='static/'+sid and '/' not in sid
        recordings[sid]=item
        files+=[item['path']+'/'+suffix for suffix in ('cycles.csv','ranges.csv')]
    assert len(recordings)==18
    assert set(ROOT+r['path']+'/ranges.csv' for r in recordings.values())=={
        s for s in z.namelist() if s.startswith(ROOT+'static/') and
        s.count('/')==3 and s.endswith('/ranges.csv')}
    for f in files:
        with z.open(ROOT+f) as stream:
            assert (z.getinfo(ROOT+f).file_size,hashlib.file_digest(stream,'sha256').hexdigest())==inventory[f]
    assert b'CC-BY-4.0' in z.read(ROOT+'LICENSE')
    return sorted(recordings.items()),len(files)

def key(r,sid):
    assert r['sessionId']==sid and r['tagId'] in TAGS and r['bootId']
    return (r['tagId'],r['bootId'],int(r['cycleSeqNum']))

def flags(r):
    return tuple(int(r[k]) for k in ('receivedAnchorCount','finiteRangeCount','receivedAnchorMask'))

def first_pass(z,recordings,*,fixed_fields):
    components=Counter()
    # The table contains references. This path never reads their values into the experiment.
    # The policy receives none of the join keys or the reported corrected ranges.
    blocks=[];session=[];n=Counter();residual=Counter();selected=[]
    elig=[];audit=[]
    for index,(sid,rec) in enumerate(recordings,1):
        s='S%02d'%index
        cycles={};rows=defaultdict(dict)
        for r in read(z,rec['path']+'/cycles.csv'):
            kk=key(r,sid)
            assert kk not in cycles
            cycles[kk]=flags(r)
        assert len(cycles)==int(rec['cycle_rows'])
        n['cycles']+=len(cycles)
        count=0
        for r in read(z,rec['path']+'/ranges.csv'):
            kk=key(r,sid)
            assert kk in cycles and cycles[kk]==flags(r)
            a=r['anchorId']
            assert a in ('A1','A2','A3','A4','A5') and a not in rows[kk]
            assert r['rangeAvailable'] in ('True','False')
            value=r['rangeAvailable']=='True'
            count+=1
            n['responses']+=1
            if not value:
                assert r['estimatedRange'].lower() in ('','nan','null')
                rows[kk][a]=None
                n['unavailable']+=1
                continue
            n['available']+=1
            x,c,y=map(D,(r['rangeWithoutClockCorrection'],r['clockCorrectionMeters'],r['estimatedRange']))
            assert x.is_finite() and c.is_finite() and y.is_finite()
            # A 1 nm check on x+c vs the published firmware estimate is NOT
            # asserted by the descriptor. Preserve its first failed application
            # for review. The independent receiver uses the two fields as printed.
            if not fixed_fields: assert abs(x+c-y)<=eps,("STRICT_V1_FIRST_STOP",s,count,str(x+c-y))
            components['decomposition_gt_1nm']+=int(abs(x+c-y)>eps)
            components['different_rounded_total_mm']+=int(round(1000*(x+c))!=round(1000*y))
            wire_error=abs(round(1000*x)+round(1000*c)-y*1000)
            assert wire_error<=1
            residual['per_field_rounded_sum_against_estimate']=max(
                residual['per_field_rounded_sum_against_estimate'],wire_error/1000)
            residual['sum']=max(residual['sum'],abs(x+c-y))
            rr=int(r['roundTripTicks']);d=int(r['replyDelayTicks'])
            for b,e,v in [('tagPollTxTicks','tagResponseRxTicks',rr),
                          ('anchorPollRxTicks','anchorResponseTxTicks',d)]:
                assert (int(r[e])-int(r[b]))%(1<<40)==v
            pp=D(r['ClockOffsetPPM'])
            # The two stored fields, not these decimal reconstructions, feed the policy.
            residual['base_ticks']=max(residual['base_ticks'],abs(K*(rr-d)/2-x))
            residual['delay_ppm']=max(residual['delay_ppm'],abs(K*d*pp*D('1e-6')/2-c))
            rows[kk][a]=(x,c)
        assert count==int(rec['range_rows'])
        by_boot=defaultdict(list)
        for (tag,boot,seq),ff in cycles.items():
            response=rows[tag,boot,seq]
            assert ff==(len(response),sum(v is not None for v in response.values()),
                       sum(1<<(int(a[1:])-1) for a in response))
            if all(response.get(a) is not None for a in PAIR):
                by_boot[tag,boot].append(seq)
        for tag in TAGS:
            boot=min((b for t,b in by_boot if t==tag),key=lambda b:(-len(by_boot[tag,b]),b))
            ordered=sorted(by_boot[tag,boot])
            assert len(ordered)>=128,(s,tag,len(ordered))
            elig.append(len(ordered))
            record=[]
            for seq in ordered[:128]:
                chosen=rows[tag,boot,seq]
                selected.append([sid,tag,boot,seq])
                record.append(tuple(tuple(Q(chosen[a][term])*1000 for a in PAIR) for term in (0,1)))
            blocks.append(record)
            session.append(s)
        audit.append([s,sid,rec['qc_status'],rec['warnings'],elig[-3:]])
    assert n==Counter(cycles=35994,responses=175023,unavailable=4,available=175019)
    assert len(blocks)==54 and len(selected)==6912
    return blocks,session,dict(n),dict(components),residual,dict(selection_manifest_sha256=digest(dump(selected).encode()),
                                min_complete=min(elig),max_complete=max(elig),recordings=audit)

def reference_pass(z,recordings,residual):
    geom=[]
    for sid,rec in recordings:
        ref={};hi={};lo={}
        for r in read(z,rec['path']+'/ranges.csv'):
            tag,boot,seq=key(r,sid)
            a=r['anchorId']
            y=D(r['trueRange'])
            d=sum((D(r['trueTag'+axis])-D(r['trueAnchor'+axis]))**2 for axis in 'XYZ').sqrt()
            residual['survey_xyz']=max(residual['survey_xyz'],abs(y-d))
            assert y.is_finite() and y>0 and abs(y-d)<=eps
            if r['rangeAvailable']=='True':
                delta=abs(y-D(r['estimatedRange'])-D(r['rangeError']))
                assert delta<=eps
                residual['signed_error']=max(residual['signed_error'],delta)
            else:
                assert r['rangeError'].lower() in ('','nan','null')
            pair=tag,a
            ref.setdefault(pair,y)
            hi[pair]=max(hi.get(pair,y),y)
            lo[pair]=min(lo.get(pair,y),y)
            assert round(y*1000)==round(ref[pair]*1000)
        assert len(ref)==15
        spread=max(hi[k]-lo[k] for k in ref)
        assert spread<=D('1e-6')
        residual['within_link_survey_spread']=max(residual['within_link_survey_spread'],spread)
        geom.extend(tuple(Q(ref[tag,a])*1000 for a in PAIR) for tag in TAGS)
    return geom

def main(src,dest,*,fixed_fields):
    check_file(src)
    with zipfile.ZipFile(src) as z:
        recordings,members=manifest(z)
        blocks,sessions,counts,components,resid,selection=first_pass(z,recordings,fixed_fields=fixed_fields)
        sealed,rec=challenge(blocks)
        rec.update({'study':'UWB-CROSS-64','prereg_sha256':PREF,'source_archive_sha256':ZIP,
                'selection_manifest_sha256':selection['selection_manifest_sha256'],
                'source_sha256':{f.name:digest(f.read_bytes()) for f in
                (HERE/'reader.py',HERE/'score.py',HERE/'run.py')}})
        dest.mkdir(parents=True,exist_ok=True)
        out=dest/'commitment.json'
        if out.exists():assert out.read_text()==dump(rec)
        else:out.write_text(dump(rec))
        # All decoder outputs fixed above. Verify the survey and join only now.
        geom=reference_pass(z,recordings,resid)
    value=score(blocks,sealed,geom,sessions,real=True)
    report={'study':'UWB-CROSS-64','source':'DOI:10.5281/zenodo.24408981',
          'diagnostic_only':'FIXED_FIELDS_AFTER_STRICT_CHECK_STOP','component_audit':components,
          'archive_verified_members':members,'static_ledger':counts,
          'selection':selection,'commitment_sha256':digest(out.read_bytes()),
          'max_decimal_residuals_m':{k:str(v) for k,v in resid.items()},'outcome':value}
    out=dest/'report.json'
    if out.exists():assert out.read_text()==dump(report)
    else:out.write_text(dump(report))
    print('Official archive retrospective paired replay; no new measurements, model training or neural inference.')
    print(value['primary'],'robust:',value['robust'])
    for j in PAIR:
        r=value[j]
        print(j,r['means_mm'],r['positive_sessions'],r['robust_positive_sessions'],r['near_correct'])
    print('report_sha256',digest(out.read_bytes()))

if __name__=='__main__':
    if len(sys.argv) not in (3,4) or sys.argv[3:] not in ([],['--fixed-fields']):
        raise SystemExit('python3 -B src/run.py <dataset-v1.0.zip> <output_dir> [--fixed-fields]')
    main(Path(sys.argv[1]),Path(sys.argv[2]),fixed_fields=bool(sys.argv[3:]))

