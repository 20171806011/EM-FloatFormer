"""Exact, finite audits of the binary echo gate. Standard library; no network."""
from fractions import Fraction as F
from itertools import product
from collections import Counter
import json

G, KAPPA, ETA = F(1,4), F(1,32), F(1,8)

def bitdot(x,y):
    return (x & y).bit_count() % 2

def sign(b):
    return 1-2*b

def bayes():
    checks=0
    for w in (ETA,ETA+KAPPA,ETA+G):
        for q in (0,1):
            loss={}
            for d in product(range(2),repeat=2):
                loss[d]=sum((1-w if t==u else w)*(d[u]!=(t^q))/2
                    for t,u in product(range(2),repeat=2))
                checks+=1
            assert min(loss.values())==w==loss[q,1^q]
    return checks

def independent(n):
    """Enumerate prefix/restart witnesses without any diagonal availability promise."""
    N=1<<n
    count=0
    for x,y,b,z in product(range(N),range(N),range(2),range(N)):
        word=f"{x:0{n}b}"+f"{y:0{n}b}"+str(b)+f"{z:0{n}b}"[::-1]
        for t in range(len(word)+1):
            old,new=word[:t],word[t:]
            if t<=n:
                stored=0
                pred=bitdot(int(new[-n:][::-1],2),int(new[-2*n-1:-n-1],2))^int(new[-n-1])
            elif t<=2*n:
                j=t-n
                stored=bitdot(int(old[:j],2),int(old[n:],2))
                future=int(new[:n-j] or '0',2)
                tail=int(new[-n:][::-1][j:] or '0',2)
                pred=stored^bitdot(tail,future)^int(new[n-j])
            else:
                stored=bitdot(int(old[:n],2),int(old[n:2*n],2))^int(old[2*n])
                pred=stored
            assert stored in (0,1)
            assert x!=z or pred==(b^bitdot(x,y))
            count+=1
    return count

def exact_labels(n):
    """No streaming restriction between the two writes. All labelled early encoders."""
    N=1<<n
    out={}
    for k in range(1,N+1):
        counts=Counter()
        for e in product(range(k),repeat=N):
            cost=max(len({tuple(b^bitdot(x,y) for x in range(N) if e[x]==m)
                          for y,b in product(range(N),range(2))}) for m in range(k))
            counts[cost]+=1
        out[k]=dict(sorted(counts.items()))
    assert min(max(k,min(row)) for k,row in out.items())==4
    return out

def rectangles(n):
    """For each early class enumerate every two-column decoder on its x rows.
    A separate chooser maximizes the raw score for each y and b."""
    N=1<<n
    tab={}
    count=0
    for subset in range(1<<N):
        xs=[x for x in range(N) if subset>>x & 1]
        best=0
        for d in product(range(4),repeat=len(xs)):
            count+=1
            # Signs for each x and late label 0/1; taking max for b=0 and
            # max of the negations for b=1 equals absolute column difference.
            diffs=[sign(v&1)-sign(v>>1) for v in d]
            score=sum(abs(sum(sign(bitdot(x,y))*v for x,v in zip(xs,diffs)))
                      for y in range(N))
            best=max(best,score)
        tab[subset]=best
    full=(1<<N)-1
    v=max(tab[s]+tab[s^full] for s in tab)
    bias=F(v,2*N*N)
    assert count==5**N
    assert bias=={2:F(5,8),3:F(1,2)}[n]
    return dict(decoders=count,early_assignments=len(tab),max_signed_total=v,bias=str(bias))

def block(n,init=(0,1)):
    """Deduplicated truth tables, obtained by all 16 literal updates per letter."""
    rows={init}
    for _ in range(n):
        rows={tuple((r>>(s*2+t))&1 for s in row for t in range(2))
              for row in rows for r in range(16)}
    return rows

def exact_stream2():
    """All physically attainable binary-register x, (y,b), reversed-z truth tables.
    The final unary output map is absorbed into the last tick."""
    n,N=2,4
    X=block(n,(0,))
    Y=block(n+1)
    Z=block(n)
    rev=[int(f"{x:02b}"[::-1],2) for x in range(N)]
    last=[tuple(z[N+i]-z[i] for i in rev) for z in Z]
    best=-100
    for mid in Y:
        # Terms constant in the late state cancel between b=0 and b=1.
        acc=[[sum(sign(bitdot(x,y))*(sign(mid[m*2*N+2*y])-sign(mid[m*2*N+2*y+1]))
                    for y in range(N)) for m in range(2)] for x in range(N)]
        for e in X:
            v=tuple(acc[x][e[x]] for x in range(N))
            for a in last:
                best=max(best,sum(i*j for i,j in zip(a,v)))
    bias=F(best,2*N*N)
    assert bias==F(1,2)
    return dict(block_maps=[len(X),len(Y),len(Z)],triples=len(X)*len(Y)*len(Z),
                max_signed_total=best,bias=str(bias))

def shifted(x,y,b,z,tape):
    s,t=divmod(tape,4)
    early=(x^s)!=0
    late=b^bitdot(s,y^t)^(early and ((y^t)!=0))
    return late^bitdot(z,t)

def scalar(x,y,b,z,tape,n):
    state=x&1
    state &= y&1
    for j in range(1,n):
        s,t=tape&1,(tape>>1)&1
        state^=(s&(y>>j))^(s&t)
        tape>>=2
    # The caller passes the same pre-addressed masks at both dates.
    return state^b

def scalar_full(x,y,b,z,tape,n):
    state=scalar(x,y,b,z,tape,n)
    for j in range(n-1,0,-1):
        state^=(tape>>(2*j-1))&(z>>j)&1
    return state

def paired(x,y,b,z,tape,n,p):
    # Execute the p-bit implementation in stream order, least significant first.
    # At p=1,n=3 only the two named cuts are constrained.
    D=n+1-2*p
    assert D>=0 and D%2==0
    lim=max(4,1<<p)
    mem=x&((1<<p)-1)
    # Consume the first p bits while accumulating parity.
    for j in range(p):
        remaining=p-j
        prev=mem>>remaining
        parity=prev^((mem&1)&((y>>j)&1))
        mem=((mem & ((1<<remaining)-1))>>1) | (parity<<(remaining-1))
        assert mem<lim
    for j in range(p,p+D,2):
        s,t=(tape>>(j-p))&1,(tape>>(j-p+1))&1
        mem=(mem<<1)|((y>>j)&1)
        assert mem<lim
        u,v=mem&1,(y>>(j+1))&1
        mem=(mem>>1)^(u&v)^(s&u)^(t&v)^(s&t)
    for j in range(p+D,n):
        mem=(mem<<1)|((y>>j)&1)
        assert mem<lim
    mem ^= b<<(p-1)
    assert mem<(1<<p)
    for j in range(n-1,p+D-1,-1):
        e=(mem&1)&((z>>j)&1)
        mem=(mem>>1)^(e<<(j-(p+D)))
    for j in range(p+D-2,p-1,-2):
        s,t=(tape>>(j-p))&1,(tape>>(j-p+1))&1
        mem=(mem<<1)|((z>>(j+1))&1)
        assert mem<lim
        u,v=(z>>j)&1,mem&1
        mem=(mem>>1)^(u&v)^(u&t)^(v&s)
    assert mem in (0,1)
    return mem

def audit(n,seeds,predict,bias):
    N=1<<n
    diag=set()
    off=0
    for x,y,b,z in product(range(N),range(N),range(2),range(N)):
        f=b^bitdot(x,y)
        wrong=sum(predict(x,y,b,z,u)!=f for u in range(seeds))
        if x==z:
            diag.add(wrong)
        else:
            off=max(off,wrong)
    assert len(diag)==1
    diag=diag.pop()
    assert 1-2*F(diag,seeds)==bias
    onrisk,offrisk=G*diag/seeds,KAPPA*off/seeds
    assert onrisk>=offrisk
    return dict(all_inputs=2*N**3,table_runs=seeds*2*N**3,tape_values=seeds,
                diagonal_bias=str(bias),diagonal_excess=str(onrisk),
                max_off_diagonal_excess=str(offrisk),max_risk=str(ETA+onrisk))

def main():
    results=dict(bsc_decoders=bayes(),one_cut_restarts_n3=independent(3),
                 early_late_n2=exact_labels(2),
                 two_cut_average={n:rectangles(n) for n in (2,3)},
                 global_average_n2=exact_stream2(),
                 shifted_n2=audit(2,16,shifted,F(5,8)),
                 scalar_n2=audit(2,4,lambda *a:scalar_full(*a,2),F(1,2)),
                 scalar_n3=audit(3,16,lambda *a:scalar_full(*a,3),F(1,4)),
                 two_cut_n3=audit(3,4,lambda *a:paired(*a,3,1),F(1,2)),
                 global_n5_p2=audit(5,4,lambda *a:paired(*a,5,2),F(1,2)))
    print(json.dumps(results,sort_keys=True,indent=2))

if __name__=='__main__':
    main()
