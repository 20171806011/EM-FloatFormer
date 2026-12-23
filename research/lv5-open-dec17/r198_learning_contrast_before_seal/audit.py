from fractions import Fraction as F
import collections as C
import itertools as I
import json
D=3
a=F(3,4)
residual=range(4,8)
rows=list(I.product(range(2),range(2),range(2),range(8)))
def dot(u,t): return (u&t).bit_count()%2
def contrast(x,t):
    A,B,Cc,u=x
    return A^(B&Cc)^dot(u,t)
def sig(x): return tuple(contrast(x,t) for t in residual)
signatures=sorted(set(map(sig,rows)))
ids={s:k for k,s in enumerate(signatures)}
def map_error(enc,law,disclose,wrong=False):
    counts=C.defaultdict(lambda:[F(0),F(0)])
    for x,t,z in I.product(rows,law,range(2)):
        wanted=contrast(x,t)^z
        weight=F(1,2*len(rows)*len(law))
        stream=[(None,1-a)]
        stream += [(0,a/2),(1,a/2)] if wrong else [(z,a)]
        for observed,mass in stream:
            counts[(enc(x),t if disclose else None,observed)][wanted]+=weight*mass
    return sum(min(p) for p in counts.values())
def qualifier():
    # Exact raw and (possibly wrong-root) truth laws for known chosen row.
    out=[]
    for t in residual:
        table=C.Counter()
        for A,B,Cc,Z,V in I.product(range(2),repeat=5):
            mask=A^(B&Cc)^Z
            true=mask^dot(4,t)
            table['true_marginal',true]+=1
            table['decoy_marginal',V]+=1
            table['true_join',mask^true]+=1
            table['decoy_join',mask^V]+=1
        assert table['true_marginal',0]==table['decoy_marginal',0]==16
        assert table['true_marginal',1]==table['decoy_marginal',1]==16
        assert table['true_join',1]==32
        assert table['decoy_join',0]==table['decoy_join',1]==16
        out.append([table['true_join',1],table['decoy_join',1]])
    return out
def main():
    assert len(signatures)==8
    before=lambda x:contrast(x,4)
    guarded=lambda x:contrast(x,4) if x[3]&3==0 else 2
    bent=lambda x:contrast(x,4)^((x[3]&1)&((x[3]>>1)&1))
    full=lambda x:ids[sig(x)]
    bayes=map_error(before,residual,False)
    limited=map_error(bent,residual,True)
    assert bayes==map_error(full,residual,False)==F(13,32)
    assert all(map_error(guarded,[t],False)==bayes for t in residual)
    assert limited==F(5,16) and all(map_error(bent,[t],True)==limited for t in residual)
    assert map_error(full,residual,True)==F(1,8)
    assert map_error(full,residual,True,True)==F(1,2)
    best=min(map_error(lambda x:(c>>ids[sig(x)])&1,residual,True) for c in range(256))
    assert best==limited
    return dict(signature_classes=len(signatures), no_late_law_bayes=bayes,
        completed_late_law_one_bit=limited, completed_late_law_three_bits=map_error(full,residual,True),
        completed_late_wrong_ref=map_error(full,residual,True,True), observed_label_join=qualifier(),
        checked_binary_quotient_encoders=256, exact_quotient_best=best, raw_count=len(rows))
if __name__=='__main__': print(json.dumps(main(),default=str,indent=2,sort_keys=True))
