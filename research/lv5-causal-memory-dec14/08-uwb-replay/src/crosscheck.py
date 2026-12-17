"""Second implementation: decimal text, sorted anchor intersections, rotations, exhaustive offsets.
This checks arithmetic; same author, not an external replication or second registration.
"""
import csv,io,json,hashlib,sys,zipfile
from decimal import Decimal,ROUND_HALF_EVEN
from pathlib import Path
from collections import Counter,defaultdict
from fractions import Fraction

if not __debug__:raise RuntimeError("Do not disable assertions")
def mm(field):
    return int((Decimal(field)*1000).to_integral_value(rounding=ROUND_HALF_EVEN))
def L(z,t):
    return 1000 if abs(z-t)>1000 else abs(z-t)
def audit(zip_path,ref):
    with zip_path.open('rb') as fd:
        assert hashlib.file_digest(fd,'sha256').hexdigest()==ref['source_archive_sha256']
    members=zipfile.ZipFile(zip_path)
    paths=sorted(p for p in members.namelist() if p.startswith('dataset-v1.0/static/') and
                 p.endswith('/ranges.csv') and len(p.split('/'))==4)
    assert len(paths)==18
    keys=[];out={a:[] for a in ['A1','A5']};sums={a:Counter() for a in out}
    split=Counter()
    for s,path in enumerate(paths,1):
        table=defaultdict(dict)
        with members.open(path) as raw:
            h=csv.reader(io.TextIOWrapper(raw,encoding='utf-8-sig',newline=''))
            header=next(h)
            ix=[header.index(k) for k in ('tagId','bootId','cycleSeqNum','anchorId',
                  'rangeAvailable','rangeWithoutClockCorrection','clockCorrectionMeters','trueRange')]
            for row in h:
                tag,boot,num,anc,ok,x,c,y=(row[i] for i in ix)
                if ok!='True' or anc not in out:continue
                channel=table[tag,boot,anc]
                assert int(num) not in channel
                channel[int(num)]=(mm(x),mm(c),mm(y),Decimal(x)*1000,Decimal(c)*1000)
        score={a:Counter() for a in out}
        for tag in ['T1','T2','T3']:
            boots={key[1] for key in table if key[0]==tag}
            candidates={b:sorted(set(table[tag,b,'A1']).intersection(table[tag,b,'A5'])) for b in boots}
            b=min(boots,key=lambda boot:(-len(candidates[boot]),boot))
            cycles=candidates[b][:128]
            assert len(cycles)==128
            keys.extend([[path.split('/')[-2],tag,b,n] for n in cycles])
            for anc in out:
                x,c,y,u,v=zip(*(table[tag,b,anc][n] for n in cycles))
                assert len(set(y))==1
                t=y[0]
                a=[i+j for i,j in zip(x,c)]
                b2=[i+j for i,j in zip(x,c[64:]+c[:64])]
                for key,vec in [('matched',a),('crossed',b2)]:
                    score[anc][key]+=sum(L(i,t) for i in vec)
                    score[anc][key+'_near_correct']+=sum((i<6000)==(t<6000) for i in vec)
                score[anc]['matched_analog']+=sum(L(i+j,t) for i,j in zip(u,v))
                score[anc]['crossed_analog']+=sum(L(i+j,t) for i,j in zip(u,v[64:]+v[:64]))
                # Integer y, forecasts and clipping knots imply all real minima
                # over the closed interval are attained on this integer mesh.
                def contrast(r):
                    return sum(L(i,r) for i in b2)-sum(L(i,r) for i in a)
                score[anc]['min_gap']+=min(contrast(t+d) for d in range(-50,51))
                score[anc]['count']+=len(a)
                score[anc]['gap']+=contrast(t)
                for pos in range(64):
                    h=pos+64
                    delta=L(b2[pos],t)+L(b2[h],t)-L(a[pos],t)-L(a[h],t)
                    score[anc]['positive' if delta>0 else 'negative' if delta<0 else 'flat']+=1
                    if x[pos]==x[h] or c[pos]==c[h]: assert delta==0
                    split[anc,'identical_both']+=int(x[pos]==x[h] and c[pos]==c[h])
                    score[anc]['squared_gap']+=(b2[pos]-t)**2+(b2[h]-t)**2-(a[pos]-t)**2-(a[h]-t)**2
        for anc,ss in score.items():
            out[anc].append(['S%02d'%s,ss['count'],ss['gap'],ss['min_gap']])
            sums[anc].update(ss)
    wire=(json.dumps(keys,sort_keys=True,ensure_ascii=True,indent=2)+'\n').encode()
    assert hashlib.sha256(wire).hexdigest()==ref['selection_manifest_sha256']
    return sums,out

def main(src,folder):
    ref=json.loads((folder/'commitment.json').read_bytes())
    sums,out=audit(src,ref)
    target=json.loads((folder/'report.json').read_bytes())
    assert target['commitment_sha256']==hashlib.sha256((folder/'commitment.json').read_bytes()).hexdigest()
    for anc,ss in sums.items():
        r=target['outcome'][anc]
        assert out[anc]==r['session_rows_id_n_gap_minGap_sums_mm']
        assert ss['count']==6912==r['observations_per_arm']
        assert [ss['matched_near_correct'],ss['crossed_near_correct']]==r['near_correct']
        assert ss['squared_gap']==r['squared_gap_sum_mm2']
        for key in ['matched','crossed','gap','min_gap','matched_analog','crossed_analog']:
            assert Fraction(ss[key])==Fraction(r['cost_sums_mm'][key])
        for k1,k2 in [('positive','strict_pair_win'),('negative','strict_pair_loss'),('flat','tie')]:
            assert ss[k1]==r['ordered_pair_counts'][k2]
        assert r['positive_sessions']==sum(x[2]>0 for x in out[anc])
        assert r['robust_positive_sessions']==sum(x[3]>0 for x in out[anc])
        print(anc,'PASS: gap/minimum mm sums',ss['gap'],ss['min_gap'],'over',ss['count'],
             'paired trials; 18/18 sessions; both questions; analog arithmetic; checksum.')
    print('PASS: alternate parser, selection, rotation, discrete sensitivity mesh and scoring.')
if __name__=='__main__':main(Path(sys.argv[1]),Path(sys.argv[2]))
