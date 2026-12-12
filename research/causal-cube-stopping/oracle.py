"""Independent finite checks for the inverse-profile and policy statements."""
from hashlib import sha256
from fractions import Fraction as F
from itertools import combinations
from math import comb
import json

from assay import score, summarize, weighted_word, WORLDS
from cube_profile import lex_bill, lex_last, root_bound, scalar_tables, segment, word, central_plain
from exact_game import front
from vector_game import optimum


def digest(x):
    return sha256(json.dumps(x, separators=(',',':')).encode('ascii')).hexdigest()


def tables(depth, limit):
    C,J = scalar_tables(depth,limit)
    inverse = overflow = layers = add = 0
    for d in range(depth):
        for n in range(limit+1):
            z = C[d+1][n]
            assert (n-z)%2==0 and 0<=z<=n
            assert (z==n)==(n<=d+1)
            assert (z==0)==(not n%(2<<d))
            assert z==lex_bill(d+1,n)
            if n>=2<<d:
                assert z==C[d+1][n-(2<<d)]
            if n>=1<<d:
                assert J[d][n]==J[d][n-(1<<d)]+(1<<d)
                overflow+=1
            x = (n+z)//2
            assert J[d][n-x] <= x and J[d+1][n]==x+J[d][x]
            for b in range(n+1):
                assert (z+2*b<=n)==(b+J[d][b]<=n)
                inverse+=1
        for j in range(d+2):
            m = sum(comb(d+1,i) for i in range(j+1))
            if m<=limit:
                assert C[d+1][m]==comb(d,j)
                layers+=1
            if d+1<depth and 2*m<=limit:
                assert C[d+2][2*m]==2*comb(d,j)
                layers+=1
            if not d or not j:
                continue
            base = sum(comb(d,i) for i in range(j))
            for v in range(base-comb(d,j-1),min(base+comb(d,j),limit-base)+1):
                assert C[d+1][base+v]==comb(d-1,j-1)+C[d][v]
                add+=1
    plain = []
    for t in range(1,depth+1):
        n=1<<(t-1)
        if n<=limit:
            assert root_bound(t,n,C)==central_plain(t)
            if t>1:
                assert central_plain(t)==2*C[t-1][n//2]
            plain.append((t,n,str(F(C[t][n],4*n)),str(F(central_plain(t),4*n))))
    return C,J,dict(depth=depth,limit=limit,paired_states=depth*(limit+1),
                    inverse_triples=inverse, overflow_checks=overflow,layer_values=layers,
                    additive_checks=add,hash_C_J=digest((C,J)),one_missing_public_plain=plain)


def graph(J,depth):
    families=segments=ledger=0
    minima=[]
    widths=[]
    for d in range(depth+1):
        V=1<<d
        near = [(1<<i)|sum(1<<(i^(1<<k)) for k in range(d)) for i in range(V)]
        if d<=4:
            balls = [0]*(1<<V)
            mn = [V+1]*(V+1)
            for A in range(1<<V):
                if A:
                    v=A&-A
                    balls[A]=balls[A-v]|near[v.bit_length()-1]
                s=A.bit_count()
                mn[s]=min(mn[s],balls[A].bit_count())
            assert mn==J[d][:V+1]
            minima.append(mn)
            families+=len(balls)
        order=[]
        for j in range(d+1):
            last=0
            for p,A in enumerate(combinations(range(d),j),1):
                order.append(sum(1<<k for k in A))
                last+=int(d-1 in A)
                assert lex_last(d,j,p,comb(d,j))==last and d*last<=p*j
                ledger+=1
        rank={a:r for r,a in enumerate(order)}
        bw=max((rank[v^(1<<k)]-rank[v] for v in order for k in range(d)),default=0)
        assert bw==sum(comb(k,k//2) for k in range(d))
        widths.append(bw)
        seen=closed=last=largest=0
        prefix=[0]
        for i in order:
            prefix.append(prefix[-1]|(1<<i))
        for n,S in enumerate(prefix):
            if n:
                v=order[n-1]
                seen|=1<<v
                closed|=near[v]
                last+=int(2*v>=V)
            p=closed.bit_count()
            largest=max(largest,p-n)
            assert S==seen==segment(d,n)
            assert closed==prefix[p]
            if n<len(J[d]):
                assert p==J[d][n]
            if d:
                assert n-2*last==lex_bill(d,n)
            segments+=1
        assert largest==bw
        assert max(lex_bill(d+1,n) for n in range(2<<d))==1+bw
    return dict(all_families_up_to_4=families,minima=minima,bandwidths=widths,
                segment_dimension=depth,segments=segments,lex_last_checks=ledger)


def paid(W, alt):
    t=len(W[0])+1
    m=len(W)
    def move(i,state,q,k):
        if not i:
            return 1 if k<m else -1
        o,j=state
        return o[q]*W[k%m][i-1]*(-1 if j>>q&1 else 1)
    def shift(i,state,q,a,z):
        if not i:
            return (a,z),0
        o,j=state
        return o,j^(1<<q) if alt else j
    return score(t,(1,)*(2*m),move,shift,None)


def policies(C,depth,limit):
    rows=[]
    visits=paid_visits=0
    for t in range(1,depth+1):
        for n in range(1,limit+1):
            W=word(t,n)
            assert len(W)==n and sum(w[0] for w in W)==C[t][n]
            v=F(C[t][n],4*n)
            out=[]
            for alt in (False,True):
                losses,bias,cuts,calls=summarize([weighted_word(W,(1,)*n,o,alt) for o in WORLDS])
                visits+=calls
                assert bias==(4*v,4*v)
                assert losses==((v,2*v,2*v) if alt and t>1 else (t*v,v,v))
                losses2,_,_,calls=summarize([paid(W,alt)])
                assert losses2[0 if alt else 1]==v
                paid_visits+=calls
                out.extend(str(z) for z in losses+losses2)
            rows.append((t,n,out))
    # Reverse-coordinate reading of the optimal graph segment need not
    # realize the sharp game strategy, although its root bias is correct.
    V=[tuple(-1 if k in A else 1 for k in (2,1,0))
       for j in range(4) for A in combinations(range(3),j)][:5]
    naive=summarize([weighted_word(V,(1,)*5,o,False) for o in WORLDS])
    assert naive[0][1]==F(1,5) and naive[1][0]==F(3,5)
    assert lex_bill(3,5)==3
    return dict(naive_t3_n5_audit=str(naive[0][1]),sharp_t3_n5_audit='3/20',
                depth=depth,limit=limit,word_sources=len(rows),policy_pairs=2*len(rows),
                launch_visits=visits,paid_visits=paid_visits,hash_records=digest(rows))


def complete(C):
    rows=[]
    for t,limit in enumerate((10,8,5,2),1):
        for n in range(1,limit+1):
            v=F(C[t][n],4*n)
            plain,pub,size=optimum(t,(1,)*n)
            G=front(t,n)
            den=n<<t
            ptotal=F(-max(map(min,G)),den)
            ttotal=F(-max(map(sum,G)),4*den)
            assert pub==ttotal==v
            low=F(root_bound(t,n,C),4*n)
            assert low<=min(plain,ptotal)
            if n%2==0:
                assert max(plain,ptotal)<=F(C[t-1][n//2],2*n)
            if n==1<<(t-1):
                assert low==ptotal==plain
            rows.append((t,n,str(v),str(low),str(plain),str(ptotal),size,len(G)))
    return dict(paired_games=len(rows),max_audit_front=max(x[-2] for x in rows),
                max_total_front=max(x[-1] for x in rows),hash_records=digest(rows),
                plain_separation=[x[:6] for x in rows if x[4]!=x[5]])


def large():
    checks=0
    for t in range(1,129):
        m=(t-1)//2
        assert lex_bill(t,1<<(t-1))==comb(2*m,m)<<(t-1-2*m)
        for r in range(t+1):
            n=1<<r
            a=lex_bill(t,n)
            assert 0<=a<=n and (a==0)==(r==t) and (a==n)==(n<=t)
            assert lex_bill(t,(1<<t)-n)==a
            if r:
                assert a<=2*lex_bill(t-1,n//2)
            checks+=1
    rows=[]
    for t in (256,1024,4096,16384,65536):
        for k in sorted({1,3,t.bit_length(),t//4,t//2}):
            n=1<<(t-k)
            a=lex_bill(t,n)
            assert 0<a<=n and (n-a)%2==0
            if k==1:
                assert a==2*comb(t-2,t//2-1)
            raw=a.to_bytes((a.bit_length()+7)//8,'big')
            rows.append(dict(t=t,k=k,bill_bits=a.bit_length(),bill_sha256=sha256(raw).hexdigest(),
                             floor_1e15_D=10**15*a//(4*n)))
    return dict(dyadic_to_t128=checks,large_examples=rows)


def main():
    if not __debug__:
        raise RuntimeError('assertions required')
    C,J,t=tables(12,1024)
    out=dict(tables=t,graph=graph(J,12),policies=policies(C,8,32),
             complete=complete(C),large=large())
    print(json.dumps(out,indent=2,sort_keys=True))


if __name__=='__main__':
    main()
