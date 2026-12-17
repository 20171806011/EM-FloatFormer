"""Locked UWB-CROSS-64 adapter, private scoring ledger and exact concordance tests."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from struct import Struct
import subprocess,sys

if not __debug__:raise RuntimeError("Do not disable assertions")
HERE=Path(__file__).resolve().parent
PREF='6da0d8701f5cb64f35282138d03bc1810949a42a2025a361e309ce2d6534781c'
assert sha256((HERE.parent/'PREREG.md').read_bytes()).hexdigest()==PREF
old,side,terminal=Struct('<ii'),Struct('<Bi'),Struct('<i')
assert (old.size,side.size,terminal.size)==(8,5,4)
def digest(b):return sha256(b).hexdigest()
def send(stage,buf):
    return subprocess.run([sys.executable,'-B','-I','-S',str(HERE/'reader.py'),stage],
            env={},cwd=HERE,input=buf,stdout=subprocess.PIPE,check=True).stdout

def challenge(blocks):
    """blocks: list of 2*k cycles per stratum, ((x0,x1),(c0,c1)) in exact mm.
    Returns sealed predictions; no truth argument nor truth lookup."""
    frozen={}
    for b,block in enumerate(blocks):
        for i,(xs,_) in enumerate(block):
            assert len(xs)==2
            frozen[b,i]=old.pack(*map(round,xs))
    oldhash=digest(b''.join(frozen.values()))
    # No identifiers on the wire. Hash-shuffled with multiplicity preserved.
    ledger=[]
    for b,block in enumerate(blocks):
        k=len(block)//2
        assert k and len(block)==2*k
        for j in (0,1):
            for i in range(k):
                cells={}
                for u in (0,1):
                    for v in (0,1):
                        early=frozen[b,i+u*k]
                        late=side.pack(j,round(block[i+v*k][1][j]))
                        cells[u,v]=early+late
                        ledger.append(((b,j,i,u,v),early+late))
                # Exact byte equality, within the individual 2x2 table.
                for w in (0,1):
                    assert cells[w,0][:8]==cells[w,1][:8]
                    assert cells[0,w][8:]==cells[1,w][8:]
                for cut in (slice(None,8),slice(8,None)):
                    assert Counter(cells[u,u][cut] for u in (0,1))==Counter(
                        cells[u,1-u][cut] for u in (0,1))
    ledger.sort(key=lambda pair:sha256(b'blind-wire-v1'+pair[1]).digest())
    wire=b''.join(w for _,w in ledger)
    final=send('select',wire)
    back=send('select',b''.join(w for _,w in reversed(ledger)))
    assert len(final)==len(back)==len(ledger)*4
    assert list(terminal.iter_unpack(final))==list(reversed(list(terminal.iter_unpack(back))))
    predhash=digest(final)
    dq=send('distance-first',final)
    qd=send('threshold-first',final)
    assert len(dq)==len(qd)==5*len(ledger)
    out={}
    for (token,packet),(z,),(z1,near),(near2,z2) in zip(ledger,terminal.iter_unpack(final),
            Struct('<iB').iter_unpack(dq),Struct('<Bi').iter_unpack(qd)):
        x=old.unpack(packet[:8]);j,c=side.unpack(packet[8:])
        assert z==z1==z2==x[j]+c and near==near2==int(z<6000)
        assert token not in out
        out[token]=z,near
    assert len(out)==len(ledger)
    receipt={'cycles':len(frozen),'sealed_old_sha256':oldhash,'forecast_cells':len(out),
            'shuffled_wire_sha256':digest(wire),'sealed_forecast_sha256':predhash,
            'query_answers_sha256':digest(dq),'same_suffix_byte_checks':len(out)//2,
            'reverse_order_mismatch':0,'query_order_mismatch':0,'marginal_mismatch':0}
    return out,receipt

def loss(z,y):return min(1000,abs(z-y))
def pct(x):return f'{float(x):.6f}'
def delta(pairs,y):
    return sum(loss(z[1],y)+loss(z[2],y)-loss(z[0],y)-loss(z[3],y)
               for z in pairs)
def robust_min(pairs,y):
    # Piecewise affine in a common stratum offset; endpoints and every kink suffice.
    candidates={-50,0,50}
    for pair in pairs:
        for z in pair:
            candidates.update(k-y for k in (z-1000,z,z+1000) if -50<=k-y<=50)
    return min(delta(pairs,y+h) for h in candidates)

def score(blocks,sealed,geom,session,real=False):
    """No execution of the receiver after the targets are joined."""
    assert len(blocks)==len(geom)==len(session)
    if real:
        assert len(blocks)==54 and set(map(len,blocks))=={128}
        assert len(set(session))==18 and set(Counter(session).values())=={3}
    results={}
    for j,setting in enumerate(('A1','A5')):
        totals=Counter();maximum=0
        sess=defaultdict(lambda:Counter())
        distinct=Counter()
        for b,block in enumerate(blocks):
            y=round(geom[b][j])
            k=len(block)//2
            t=Counter();pairs=[]
            for i in range(k):
                x=[block[i+u*k][0][j] for u in (0,1)]
                c=[block[i+v*k][1][j] for v in (0,1)]
                X,C=list(map(round,x)),list(map(round,c))
                z=[];blind1=blind2=sq=0
                for u,v in [(0,0),(0,1),(1,0),(1,1)]:
                    p,near=sealed[b,j,i,u,v]
                    z.append(p)
                    pair='matched' if u==v else 'crossed'
                    polarity=-1 if u==v else 1
                    full=x[u]+c[v]
                    maximum=max(maximum,abs(full-p))
                    assert abs(full-p)<=1
                    t[pair]+=loss(p,y)
                    t[pair+'_analog']+=loss(full,y)
                    t[pair+'_near_correct']+=int(near==(y<6000))
                    t[pair+'_old_only']+=loss(X[u],y)
                    t[pair+'_correction_only']+=loss(C[v],y)
                    blind1+=polarity*loss(X[u],y);blind2+=polarity*loss(C[v],y)
                    sq+=polarity*(p-y)**2
                assert sq==-2*(X[0]-X[1])*(C[0]-C[1])
                assert blind1==blind2==0
                t['squared_gap']+=sq
                distinct['equal_old_selected']+=int(X[0]==X[1])
                distinct['equal_later']+=int(C[0]==C[1])
                distinct['strict_pair_win']+=int(delta([z],y)>0)
                distinct['strict_pair_loss']+=int(delta([z],y)<0)
                distinct['tie']+=int(delta([z],y)==0)
                pairs.append(z)
            assert delta(pairs,max(max(z) for z in pairs)+1001)==0
            assert t['crossed']-t['matched']==delta(pairs,y)
            assert t['crossed_old_only']==t['matched_old_only']
            assert t['crossed_correction_only']==t['matched_correction_only']
            t['min_gap']=robust_min(pairs,y)
            t['gap']=t['crossed']-t['matched']
            t['analog_gap']=t['crossed_analog']-t['matched_analog']
            assert t['min_gap']<=t['gap']
            t['count']=2*k
            sess[session[b]].update(t)
            totals.update(t)
        n=totals['count']
        rows=[]
        for s,r in sorted(sess.items()):
            rows.append([s,r['count'],r['gap'],r['min_gap']])
        out={'observations_per_arm':n,
            'cost_sums_mm':{key:str(totals[key]) for key in
              ['matched','crossed','gap','min_gap','matched_analog','crossed_analog',
               'analog_gap','matched_old_only','matched_correction_only']},
            'means_mm':{key:pct(Q(totals[key],n)) for key in
              ['matched','crossed','gap','min_gap','matched_analog','crossed_analog',
               'analog_gap','matched_old_only','matched_correction_only']},
            'max_estimate_rounding_mm':str(maximum),
            'ordered_pair_counts':dict(distinct),
            'positive_sessions':sum(row[2]>0 for row in rows),
            'robust_positive_sessions':sum(row[3]>0 for row in rows),
            'session_rows_id_n_gap_minGap_sums_mm':rows,
            'squared_gap_sum_mm2':totals['squared_gap'],
            'near_correct':[totals['matched_near_correct'],totals['crossed_near_correct']],
            'no_calibration_contrast':0,'no_old_contrast':0,'far_truth_contrast':0}
        if real:
            out['witness']=totals['gap']>10*n and out['positive_sessions']>=12
            out['robust_witness']=totals['min_gap']>10*n and out['robust_positive_sessions']>=12
        results[setting]=out
    if real:
        a,b=results['A1'],results['A5']
        results['primary']='WITNESS' if a['witness'] and b['witness'] else (
            'CONTRADICTION' if min(int(r['cost_sums_mm']['gap']) for r in (a,b))<=0 else 'NO_GATE')
        results['robust']=a['robust_witness'] and b['robust_witness']
    return results

def fixture():
    # Synthetic independent old/late unit test with empty-metadata input.
    b=[((2000,8500),(2000,-1500)),((6000,3500),(-2000,3500))]
    g=[(4000,7000)]
    for swap,expect in [(False,2000),(True,-2000)]:
        block=[(b[i][0],b[i^swap][1]) for i in (0,1)]
        s,r=challenge([block]);v=score([block],s,g,['u'])
        for a in ('A1','A5'):
            assert int(v[a]['cost_sums_mm']['gap'])==expect
    assert robust_min([[0,2,2,0]],0)==-4
    print('SYNTHETIC ONLY: positive and reversed provenance, no-old, no-late, '
          'common-suffix, question-order, shared-offset kink and far-truth controls PASS')
if __name__=='__main__':fixture()
