"""Support on three addresses. Run: python3 -B triple.py bivariate.json
Keep bivariate_verify.py in this directory. Standard library only.
"""
import sys,json,base64,zlib
from itertools import product,permutations,combinations_with_replacement
from fractions import Fraction as Q
from functools import lru_cache
from collections import Counter
import bivariate_verify as root
if not __debug__:raise RuntimeError('enable assertions')
C=10**11;D=root.D;L=10**10
pc=int.bit_count;bit=root.bit;ce=root.ce;word=root.word
q,r,c=root.qh,root.rh,root.cl
ql,rl=root.ql,root.rl
G=root.GATES;TYPES=list(product(G,repeat=3));n=len(TYPES)
assert n==4096 and len(root.DIR)==9 and root.HVAL==(2,4,8,6,14)
def decode(s):return json.loads(zlib.decompress(base64.b64decode(s)))

# Ratios for one X bit conditional on all other output bits.
def ratios(data):
    def one(f,record):
        d,m=f;S=word(d)
        def vals(u,b,x,y):return u**pc(y)*b**(pc(x^y))
        def mat(u,b,i):
            return [[vals(u,b,x,y)*b**(i^bit(m,y))for y in S]for x in S]
        R=[[rl*(z==y)-(z==y^(1<<i)) for z in S]for y in S for i in range(d)]
        def check(i,rows):
            # ratio between separately maximized rows, before q^output
            den=mat(ql,rl,1-i);num=mat(q,r,i);X=den+R
            assert len(rows)==len(num)
            best=0
            for target,alt in zip(num,rows):
                assert all(0<=j<len(X)and type(w)==int and w>=0 for j,w in alt)
                miss=max([0]+[(a*10**12-sum(X[j][y]*w for j,w in alt))/den[0][y]
                                  for y,a in enumerate(target)])
                cost=Q(sum(w for j,w in alt if j<len(den))+ce(miss),10**12)
                best=max(best,cost)
            return best
        lo,hi=ql/check(0,record[0]),q*check(1,record[1])
        return (int(L*max(lo,ql*rl)),ce(L*min(hi,q/rl)))
    assert len(G)==len(data)
    return {f:one(f,R)for f,R in zip(G,data)}
E=[(j,b,t,t|(1<<j)) for j in range(3)for t in range(8)if not bit(t,j)for b in (0,1)]
def row708(j,b,s,t,m):
    lo,hi=m
    if b==0:return [Q(lo*(u==s),L)-(u==t)for u in range(8)]
    return [Q(u==t)-Q(hi*(u==s),L)for u in range(8)]
def prepare(T,B,O):
    V=root.DIR;Q0=root.U
    coeff=[];cost=[]
    for j,b,s,t in E:
        coeff.append(row708(j,b,s,t,(int(L*ql*rl),ce(L*q/rl))))
        cost.append([0]*n)
    for i,j,k in product(range(9),repeat=3):
        coeff.append([Q(V[i][bit(z,0)]*V[j][bit(z,1)]*V[k][bit(z,2)],Q0**3)
                      for z in range(8)])
        cost.append([(T[f][i]*T[g][j]*T[h][k]+D*D-1)//(D*D) for f,g,h in TYPES])
    for k in range(3):
        i,j=sorted(set(range(3))-{k})
        for m0,m in enumerate(root.HVAL):
            for b in (0,1):
                for l,a in enumerate(V):
                    coeff.append([Q(a[bit(z,k)],Q0)*rl**(b^bit(m,bit(z,i)+2*bit(z,j)))
                                  for z in range(8)])
                    cost.append([(B[t[i],t[j]][2*m0+b]*T[t[k]][l]+D-1)//D for t in TYPES])
    assert len(coeff)==len(cost)==1023
    return coeff,cost
def rowfit(A,p,I):
    n0=len(I)
    assert 0<n0<=8
    w=[r**i for i in p]
    t=[[A[j][i]for j in I]+[w[i]]for i in range(8)]
    for i in range(n0):
        j=max(range(i,8),key=lambda u:abs(t[u][i]))
        if not t[j][i]:return [],C
        t[i],t[j]=t[j],t[i]
        t[i]=[x/t[i][i]for x in t[i]]
        for u in range(8):
            if u!=i and t[u][i]:
                t[u]=[x-t[u][i]*y for x,y in zip(t[u],t[i])]
    alt=[(j,max(0,ce(C*t[i][-1])))for i,j in enumerate(I)]
    miss=max([0]+[ce(C*w[u]-sum(b*A[j][u]for j,b in alt))for u in range(8)])
    return alt,miss

def calc(A,P,O,idx,p,I):
    assert -1<=idx<n and all(0<=i<len(A)for i in I)
    if idx>=0:
        f=TYPES[idx]
        X=[row708(j,b,s,t,O[f[j]])for j,b,s,t in E]+A[24:]
    else:X=A
    alt,miss=rowfit(X,p,I)
    V=[miss*D]*n
    delta=[]
    for k,w in alt:
        if k>=24:
            V=[x+w*y for x,y in zip(V,P[k])]
        elif idx>=0:
            j,b,s,t=E[k]
            d=w if not b else -w
            for h in G:
                row=row708(j,b,s,t,O[h])
                assert all(L*w*(X[k][z]-row[z])==
                   (d*(O[f[j]][b]-O[h][b])if z==s else 0)for z in range(8))
            delta.append((s,j,b,d))
    if delta:
        # Fit at the reference gate triple, then pay for any lost coefficient.
        for i,g in enumerate(TYPES):
            r0=[0]*8
            for u,j,b,w in delta:
                r0[u]+=w*(O[f[j]][b]-O[g[j]][b])
            V[i]+=max(0,max(r0))*(D//L)
    return [(x+C-1)//C for x in V]
def lower710():
    ids={g:i for i,g in enumerate(TYPES)}
    return [tuple({ids[g[:j]+(a,)+g[j+1:]]for j in range(3)for a in root.sub1(*g[j])})
            for g in TYPES]
def cover710():
    K={frozenset(x[0] for x in R)for d,m,roles,R in root.patterns()if 2 not in roles}
    M=[a for a in K if not any(a<b for b in K)]
    assert len(M)==11
    ids={g:i for i,g in enumerate(TYPES)}
    return [tuple(ids[p]for p in product(*J))for J in product(M,repeat=3)]
def canon(H):
    return min(tuple(sorted(reorder(f,u) for f in H))for u in permutations(range(3)))
@lru_cache(None)
def reorder(f,u):
    return sum(bit(f,sum(bit(t,i)<<j for i,j in enumerate(u)))<<t for t in word(3))
def used(f):
    return sum(any(bit(f,t)!=bit(f,t^(1<<i))for t in word(3))<<i for i in range(3))
def patterns():
    F=sorted(root.gates(3)-{0,255})
    a=[h for h in combinations_with_replacement(F,2)if used(h[0])|used(h[1])==7]
    b=[(f,)for f in F if used(f)==7]
    print('two, one, classes',len(a),len(b),len(set(map(canon,a+b))))
    return a+b
def price(H,A,P,O,sub,cover,sup):
    k=len(H)
    ans=[sum(bit(m,j)<<i for i,m in enumerate(H))for j in range(8)]
    pats=[tuple(pc(y^z)for z in ans)for y in word(k)]
    W=[[D]*n for y in word(k)]
    for y,idx,J in sup:
        assert 0<=y<len(W)
        t=calc(A,P,O,idx,pats[y],J)
        W[y]=list(map(min,W[y],t))
    for y,B in enumerate(W):
        for i,J in enumerate(sub):
            if J:
                assert max(J)<i
                B[i]=max(B[i],(981*max(B[j]for j in J)+999)//1000)
        cost=q**pc(y)/c**k
        W[y]=[(x*cost.numerator+cost.denominator-1)//cost.denominator for x in B]
    return max(sum(max(t[i]for i in U)for t in W)for U in cover)
def stem(b,v):
    return (b<<1)|v
def pair(h):
    return canon(tuple(sum(bit(m,stem(bit(z,j+1),bit(z,0)))<<z for z in word(3))for j,m in enumerate(h)))
def check(T,B,data,verbose=False):
    od,states=data
    O=ratios(od)
    print('conditional odds x1e10',[(m,O[d,m])for d,m in G])
    A,P=prepare(T,B,O);sub=lower710();cover=cover710()
    allh=patterns();S=set(map(canon,allh))
    assert len(states)==len(S)==275
    out={}
    for H,rows in states:
        h=tuple(H);assert h in S and h not in out
        u=price(h,A,P,O,sub,cover,rows)
        out[h]=(u*10**6+D-1)//D
        if verbose:print('checked',h,u,out[h],flush=True)
    print('supports',sum(len(rows)for H,rows in states))
    print('covered by class length',Counter(len(k)for k,u in out.items()if u<10**6))
    print('covered with names',Counter(len(k) for k in allh if out[canon(k)]<10**6))
    print('max origin-one',max(u for h,u in out.items()if any(f&1 for f in h)))
    print('largest fee below 1',max((u,h)for h,u in out.items()if u<10**6))
    print('largest fee',max((u,h)for h,u in out.items()))
    print('exceptions',sorted((k,u)for k,u in out.items()if u>=10**6))
    print('forks')
    G2=(1,2,4,6,7,8,9,11,13,14)
    for i,x in enumerate(G2):
        print(x,[out[pair((x,z))]for z in G2[i:]])
    return out

d715=decode('''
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
''')

if __name__=="__main__":
    obj=json.loads(open(sys.argv[1],"rb").read())
    B=root.verify(obj)
    T=root.singles(root.freeze(obj[0]),[0]*4)
    check(T,B,d715,"--all" in sys.argv[2:])
