from fractions import Fraction as F
import itertools as I
import json

def signed(w): return sum(w)
def sign(x): return 1 if x>0 else -1 if x<0 else 0

def public(w,H):
    L=2*H-1
    w=w[:L]
    return max(0,min(L-len(w)+1,H-w.count(1)))
def output(cls,k,H):
    L=2*H-1
    k=min(k,L)
    if cls==0:return 1
    if cls==L-k+1:return -1
    c=H-cls
    return sign(2*c-k)
def private_step(m,x,H):
    return max(-H,min(H-1,m+x))
def state_outputs(K):
    L=K if K%2 else K-1
    H=(L+1)//2
    peak=0
    for k in range(K+1):
        classes=set()
        for w in I.product((-1,1),repeat=k):
            km=min(k,L)
            cls=public(w,H)
            classes.add(cls)
            strict=sign(signed(w))
            a=output(cls,k,H)
            if strict: assert a==strict
            if k<L:
                suffixes=range(L-k+1)
                f=tuple(2*(c+w.count(1))>=L+1 for c in suffixes)
                assert all(v==(c>=cls) for c,v in zip(suffixes,f))
                for bit in (-1,1):
                    clipped=0 if cls==0 else L-k if cls==L-k+1 else max(0,min(L-k,cls-(bit==1)))
                    assert public(w+(bit,),H)==clipped
            m=0
            for x in w:m=private_step(m,x,H)
            if strict: assert (1 if m>=0 else -1)==strict
        peak=max(peak,len(classes))
    assert peak==H+1
    return [peak,2*H]
def brute(K,M):
    # Enumerate unlabeled outputs on all state transition tables with initial state 0;
    # reject any table for which a state must implement both strict signs.
    for mapping in I.product(range(M),repeat=2*M):
        req=[0]*M
        paths=[(0,0)]
        ok=True
        for _ in range(K):
            paths=[(mapping[2*m+(v==1)],c+v) for m,c in paths for v in (-1,1)]
            for m,c in paths:
                sc=sign(c)
                if sc and req[m]==-sc:
                    ok=False
                    break
                if sc:req[m]=sc
            if not ok:break
        if ok:return True
    return False
def approx(K,C):
    errs=[]
    for k in range(K+1):
        m=F(0)
        for w in I.product((-1,1),repeat=k):
            mass=F(1,4)**w.count(-1)*F(3,4)**w.count(1)
            d=0
            for x in w:
                if abs(d)<C: d+=x
            penalty=lambda x: 1 if x<0 else F(1,2) if not x else 0
            m+=F(1,2)*mass*(penalty(d)-penalty(signed(w)))
        assert F(0)<=m<=F(1,18)
        errs.append(m)
    return errs
def main():
    cells=[[1,1]]+[state_outputs(k) for k in range(1,13)]
    tested=[]
    for k in range(1,5):
        wanted=cells[k][1]
        assert not brute(k,wanted-1)
        assert brute(k,wanted)
        tested.append([k,wanted])
    # For p=.25 and C=2, upper bound (.5)*(1/3)^2=1/18, independently replayed.
    return dict(min_states_public_then_homogeneous=cells,brute_through_4=tested,
                approximation_excess_by_stage=approx(10,2),approx_bound=F(1,18))
if __name__=='__main__':print(json.dumps(main(),default=str,indent=2,sort_keys=True))
