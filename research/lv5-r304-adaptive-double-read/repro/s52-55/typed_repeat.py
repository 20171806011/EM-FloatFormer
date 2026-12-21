"""Repeated controls on pairs, typed costs and an entropy estimate.
Use bivariate_verify.py, repeat.py and bivariate.json. No third-party dependencies.
"""
import base64,json,sys,zlib
from itertools import product
from fractions import Fraction as Q
from functools import lru_cache
from collections import Counter
import bivariate_verify as root
import repeat as prev
if not __debug__:raise RuntimeError("enable assertions")

D=root.D;C=10**11;D0=10**10
ceil=root.ce;pc=int.bit_count;bit=root.bit
q,r,c=root.qh,root.rh,root.cl
GATES=root.GATES;deg=len(GATES)
assert deg==16 and root.HVAL==(2,4,8,6,14) and root.DE==Q(981,1000)
def axes(T,B):
    a=[]
    for j in range(2):
        for z in range(4):
            if bit(z,j):continue
            t=z|(1<<j)
            a.append([root.ql*root.rl*(u==z)-(u==t) for u in range(4)])
            a.append([(u==t)-q/root.rl*(u==z) for u in range(4)])
    U=root.U
    for h,k in product(root.DIR,repeat=2):
        a.append([Q(h[bit(z,0)]*k[bit(z,1)],U*U) for z in range(4)])
    for m in root.HVAL:
        for b in (0,1):
            a.append([root.rl**(b^bit(m,z))for z in range(4)])
    cost={}
    for f,g in product(GATES,repeat=2):
        u=[0]*8+[x*y for x in T[f]for y in T[g]]+[D*x for x in B[f,g]]
        assert len(a)==len(u)==99
        cost[f,g]=u
    return a,cost

def combine(a,p,L):
    # Fit a nonnegative combination on a selected support.
    # Charge the maximum positive residual by sum P <= 1.
    w=[r**k for k in p]
    n=len(L)
    assert 1<=n<=4 and all(type(i)==int and 0<=i<len(a)for i in L)
    t=[[a[i][j]for i in L]+[w[j]]for j in range(4)]
    for i in range(n):
        j=next((j for j in range(i,4)if t[j][i]),None)
        if j is None:return (),C
        t[i],t[j]=t[j],t[i]
        t[i]=[x/t[i][i]for x in t[i]]
        for u in range(4):
            if u!=i:
                t[u]=[x-t[u][i]*y for x,y in zip(t[u],t[i])]
    z=tuple((u,max(0,ceil(C*t[i][-1])))for i,u in enumerate(L))
    d=max(0,max(ceil(C*w[j]-sum(b*a[i][j]for i,b in z))for j in range(4)))
    return z,d
def typed(T,B,bases):
    a,cost=axes(T,B)
    v={}
    for p,rows in bases:
        p=tuple(p)
        assert p not in v and len(p)==4
        alts=[combine(a,p,k)for k in rows]+[((),C)]
        h={}
        for f,g in product(GATES,repeat=2):
            args=cost[f,g]
            value=min(d*D*D+sum(b*args[i]for i,b in W)for W,d in alts)
            h[f,g]=max([(value+D*C-1)//(D*C)]+
                    [ceil(root.DE*h[j,g])for j in root.sub1(*f)]+
                    [ceil(root.DE*h[f,j])for j in root.sub1(*g)])
        v[p]=[h[k]for k in product(GATES,repeat=2)]
    print('profiles, supports, type pairs',len(v),sum(len(L)for p,L in bases),deg**2)
    return v
def images():
    K={frozenset(GATES.index(v[0])for v in A)
       for d,m,roles,A in root.patterns()if 2 not in roles}
    return sorted([tuple(sorted(x))for x in K if not any(x<y for y in K)])
def records(H,tab):
    k=len(H);letters=[sum(bit(m,j)<<i for i,m in enumerate(H))for j in range(4)]
    def row(y):
        u=[pc(z^y)for z in letters];t=min(u)
        p=tuple(a-t for a in u)
        a=q**pc(y)*r**t/c**k
        return [(x*a.numerator+a.denominator-1)//a.denominator for x in tab[p]]
    return [row(y)for y in range(1<<k)]
def point(rows,sets):
    return max(sum(max(row[i]for i in idx)for row in rows)for idx in sets)

@lru_cache(None)
def forms(k):
    # role -1 is a fresh ordinary input. Other roles are own high bits.
    out=set()
    for d,m in GATES:
        for roles in product(range(-1,k),repeat=d):
            cols=[j for j in roles if j>=0]
            if len(set(cols))<len(cols):continue
            L=roles.count(-1)
            @lru_cache(None)
            def local(t):
                def pos(x):
                    return sum((bit(x,roles[:i].count(-1)) if j==-1 else bit(t,j))<<i
                               for i,j in enumerate(roles))
                return GATES.index(root.canon(L,sum(bit(m,pos(x))<<x for x in range(1<<L))))
            out.add(tuple(local(y&sum(1<<j for j in cols))for y in range(1<<k)))
    return sorted(out)
def power(H,rows,prior):
    k=len(H)
    assert len(rows)==len(prior)==1<<k and sum(prior)==D0 and min(prior)>0
    A=forms(k)
    # Scale every term upwards by D, using integers.
    U=[]
    for x,row in zip(prior,rows):
        den=(x*D)**6
        U.append([(z**7*D0**6+den-1)//den for z in row])
    best=0
    for f in A:
        B=[row[i*deg:(i+1)*deg] for row,i in zip(U,f)]
        best=max(best,max(sum(v[j]for v,j in zip(B,g))for g in A))
    lo,hi=0,2*D
    while lo+1<hi:
        b=(lo+hi)//2
        if b**7>=best*D**6:hi=b
        else:lo=b
    assert hi**7>=best*D**6
    return hi,len(A)
def transpose(H):
    return tuple(sorted((m&9)+((m&2)<<1)+((m&4)>>1)for m in H))
R=Q(19999,20000)
def check(E,T,B):
    bases=json.loads(zlib.decompress(base64.b64decode(BASIS)))
    tab=typed(T,B,bases)
    I=images()
    assert len(I)==11 and all(transpose(h) in E for h in E)
    sets=[[i*deg+j for i,j in product(a,b)]for a,b in product(I,repeat=2)]
    lost={};kept=[];n=0;nr=0
    for H in sorted(E,key=lambda h:(len(h),h)):
        if H>transpose(H):continue
        n+=1;k=len(H);rows=records(H,tab)
        a=point(rows,sets)
        key=','.join(map(str,H))
        if key in PI:
            b,m=power(H,rows,PI[key]);nr+=m*m
            print('power test',H,m,a,b)
            a=min(a,b)
        if a<=D*R**k:
            kept.append((float(Q(a,D)/R**k),H))
        else:
            for h in (H,transpose(H)):
                lost[h]=ceil(Q(a*10**6,D))
    print('representatives, power pairs, closest retained',n,nr,max(kept))
    print('counts',sorted(Counter(map(len,lost)).items()))
    print('exceptions, upper/1e6')
    for h in sorted(lost,key=lambda h:(len(h),h)):
        print(h,lost[h])
    return lost
BASIS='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'
PI={"2":[8139848673,1860151327],"8":[8576491104,1423508896],"10":[8051595588,1948404412],"2,4":[6575932008,1578836949,1578836949,266394094],"2,8":[6944914139,1635291049,1195172425,224622387],"2,12":[6515752508,1539840037,1688353799,256053656],"6,8":[6366763775,2174930704,1150010943,308294578],"8,8":[7662962324,998529100,998529100,339979476],"8,10":[7085488608,937692460,1610365257,366453675],"10,12":[6482819155,1568776435,1568776435,379627975],"2,4,8":[5673818519,1371710516,1371710516,221134500,955104752,188097268,188097268,30326661],"2,8,8":[6278794503,1395320872,829581993,179749602,829582031,179749570,265608417,41613012],"2,8,12":[5768983803,1360461323,751420183,178891689,1396035527,212015657,288901845,43289973],"8,8,10":[6328259671,815651978,815651978,117958178,1419442699,197282586,197282586,108470324],"8,10,12":[5785529280,745718367,1375426189,192711145,1375426188,192711144,218330569,114147118],"2,4,8,8":[5106571003,1204452061,1204452061,184605022,670113218,158350785,158350785,23968907,670113218,158350785,158350785,23968907,207902487,32769821,32769821,4910334],"2,8,8,8":[5594235303,1248997598,721555050,159741174,721555050,159741175,113625879,22457114,721555050,159741125,113625916,22457114,113625915,22457114,91864600,12764823],"2,8,8,12":[5132420432,1209671640,661627744,156352245,661627744,156352245,92166902,21919674,1219871462,186874850,171389777,25995705,171389777,25995705,93343819,13000279],"8,8,10,12":[5147387340,661576637,661576637,86171509,1216646037,159949977,159949977,30969924,1216646037,159949977,159949977,30969924,189394042,38671026,38671026,41519953],"2,4,8,8,8":[4545736026,1071658086,1071658086,164369119,586069508,138464716,138464716,21169247,586069508,138464716,138464716,21169247,89917298,19461563,19461563,2953494,586069508,138464716,138464716,21169247,89917298,19461563,19461563,2953494,89917298,19461563,19461563,2953494,75986556,10613793,10613793,1478226]}
if __name__=="__main__":
    path=sys.argv[1]
    obj=json.loads(open(path,"rb").read())
    B=root.verify(obj)
    T=root.singles(root.freeze(obj[0]),[0]*4)
    E=prev.audit()
    assert len(E)==69
    check(E,T,B)
