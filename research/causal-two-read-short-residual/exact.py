"""Offline certificate for T=1,...,7. No floating arithmetic in generation or checks."""
from math import comb, gcd, lcm, isqrt
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import json
if not __debug__: raise SystemExit("do not run with -O")

HERE=Path(__file__).resolve().parent

# All rows and columns are in increasing order unless explicitly reversed.

def det(A):
    M=[list(x) for x in A]; n=len(M); sg=1; den=1
    for j in range(n-1):
        if M[j][j]==0:
            k=next((k for k in range(j+1,n) if M[k][j]!=0),-1)
            if k<0:return 0
            M[j],M[k]=M[k],M[j]; sg=-sg
        c=M[j][j]
        for i in range(j+1,n):
            d=M[i][j]
            for k in range(j+1,n):
                z=c*M[i][k]-d*M[j][k]
                assert z%den==0
                M[i][k]=z//den
        den=c
    return M[-1][-1]*sg
A=[256,1674,4176,4704,2016]+[0]*5
B=[comb(9,k) for k in range(10)]

def m(n):
    return [[x[j-i] if i<=j<=9+i else 0 for x in (A,B) for i in range(n+1)] for j in range(n+10)]

def pluck(M):
    return {js:det([M[j] for j in js]) for js in combinations(range(len(M)),len(M[0]))}


def chart(M):
    k=len(M[0])
    T=[]
    d=det(M[:k]); assert d
    for w in M[k:]:
        T.append([(-1)**j*det(M[:k-1-j]+[w]+M[k-j:k]) for j in range(k)])
    g=gcd(d,*[v for w in T for v in w])
    if d<0:g=-g
    T=[[x//g for x in w] for w in T]
    return d//g,T

def sweep(T):
    Z=list(map(list,T));r=len(Z);c=len(Z[0])
    steps=[]
    for j in range(c):
        for i in range(r-1,0,-1):
            if any(Z[i-1][:j]) or any(Z[i][:j]):continue
            if Z[i-1][j] and Z[i][j]:
                a,b=Z[i][j],Z[i-1][j];g=gcd(a,b)
                a//=g;b//=g
                V=[b*x-a*y for x,y in zip(Z[i],Z[i-1])]
                div=gcd(*V) or 1
                Z[i]=[x//div for x in V]
                assert min(Z[i])>=0
                steps.append((i,a,b,div))
    return steps,Z

def red(T):
    R,V=sweep(T)
    C,Z=sweep(list(zip(*V)))
    return R,C,list(map(list,zip(*Z)))

def emit_chart(n,M):
    d,T=chart(M); k=len(T[0])
    R,K,Z=red(T)
    def emit(tag,st):
        return f"def {tag}{n} : List Step := [\n  "+",\n  ".join(str(tuple(row)) for row in st[::-1])+"]\n"
    return emit("rs",R)+emit("cs",K)+f"theorem head{n} : signed {k} 1 ((tower {n}).take {k}) = {det(M[:k])} := by decide +kernel\n"+f"theorem chart{n} : checkChart {n} {d} rs{n} cs{n} = true := by decide +kernel\n"

D=10**8
G=(0,630,0,-840,0,756,0,-360,0,70)

def check(ok,msg):
    if not ok:raise ValueError(msg)

@lru_cache(None)
def system(n):
    # P_i(u)=D^L f_i(u/D), L=n+9. Base H: 1,t,...,t^n, tG,...,t^nG. Missing G last.
    L=n+9
    rows=[[int(i==k) for i in range(L+1)] for k in range(n+1)]
    rows+=[[G[i-k] if k<=i<=k+9 else 0 for i in range(L+1)] for k in [*range(1,n+1),0]]
    return [[a*D**(L-i) for i,a in enumerate(row)] for row in rows]

def val(row,t):
    y=0
    for c in reversed(row):y=y*t+c
    return y

def norm(w,i=0):
    g=gcd(*w)
    check(g,"null row")
    if w[i]<0:g=-g
    return [c//g for c in w]

def cardinal(n,y):
    m=len(y)
    rows=[norm([val(p,t) for t in y]+p) for p in system(n)]
    for j in range(m):
        piv=next((i for i in range(j,m) if rows[i][j]),None)
        check(piv is not None, "singular")
        rows[j],rows[piv]=rows[piv],rows[j]
        rows[j]=norm(rows[j],j)
        f=rows[j]
        for i,g in enumerate(rows):
            if i!=j and g[j]:
                a,b=f[j],g[j]
                h=gcd(a,b); a//=h; b//=h
                rows[i]=norm([a*x-b*z for x,z in zip(g,f)],i)
    for i,row in enumerate(rows):
        check(all(v==0 for j,v in enumerate(row[:m]) if j!=i) and (i==m or row[i]>0),"pivot")
        yield (row[i] if i<m else 0),row[m:]

def phi(row,y,pnum,pden):
    # returns integer multiplied by (pden * LCM)
    h=lcm(*range(1,len(row)+1))
    primitive=[0]+[c*(h//j) for j,c in enumerate(row,1)]
    mass=val(primitive,D)
    inst=sum((-1)**j*val(primitive,t) for j,t in enumerate(y))
    return pden*inst-(pnum-(1-len(y)%2)*pden)*mass, pden*h, mass

def bound(row,y,r):
    total=0
    for t,h in zip(y,r):
        # Horner for Taylor at t in variable z; accumulate k>=1
        b=list(row)
        for i in range(len(b)-1):
            for j in range(len(b)-2,i-1,-1):
                b[j]+=t*b[j+1]
        direct=[sum(c*comb(i,k)*t**(i-k) for i,c in enumerate(row) if i>=k) for k in range(len(row))]
        assert direct==b
        total+=h*val([0]+list(map(abs,b[1:])),h)
    return total

def signs(n,y,r,pnum,pden,rnum):
    m=len(y)
    check(0<y[0]-r[0] and y[-1]+r[-1]<D,"endpoint")
    check(all(y[j]+r[j]<y[j+1]-r[j+1] for j in range(m-1)),"order")
    out=[]
    for i,(diag,row) in enumerate(cardinal(n,y)):
        center,den,mass=phi(row,y,pnum,pden)
        alt=0
        for k,a in enumerate(row,1):
            alt+=a*(den//pden//k)*(pden*sum((-1)**j*t**k for j,t in enumerate(y))
                            -(pnum-pden*(1-m%2))*D**k)
        assert alt==center
        assert all(val(row,x)==(diag if j==i else 0) for j,x in enumerate(y))
        assert in_span(n,row,True)
        if m==2*n+1: assert in_span(n,row,False)==(i<m)
        width=rnum*abs(mass)
        tail=bound(row,y,r)*den
        if i<m: out.append(F(abs(center)+width+tail,diag*den*r[i]))
        else: out.append(F(width+tail,abs(center)))
    return out
# Frozen trial points only. Acceptance uses the inequalities, not convergence.
SEED={4: [9549150, 34549150, 65450850, 90450850],
                        5: [6698730, 25000000, 50000000, 75000000, 93301270],
                        6: [4951557, 18825510, 38873953, 61126047, 81174490, 95048443],
                        8: [3015369, 11697778, 25000000, 41317591, 58682409, 75000000, 88302222, 96984631],
                        9: [2447174, 9549150, 20610737, 34549150, 50000000, 65450850, 79389263, 90450850, 97552826],
                        10: [2025351, 7937323, 17256963, 29229249, 42884258, 57115742, 70770751, 82743037, 92062677, 97974649],
                        12: [1452909, 5727199, 12574463, 21596763, 32269756, 43973166, 56026834, 67730244, 78403237, 87425537, 94272801, 98547091],
                        13: [1253604, 4951557, 10908426, 18825510, 28305813, 38873953, 50000000, 61126047, 71694187, 81174490, 89091574, 95048443, 98746396],
                        14: [1092620, 4322727, 9549150, 16543470, 25000000, 34549150, 44773577, 55226423, 65450850, 75000000, 83456530, 90450850, 95677273, 98907380],
                        16: [851345, 3376389, 7489143, 13049554, 19868268, 27713082, 36316850, 45386582, 54613418, 63683150, 72286918, 80131732, 86950446, 92510857, 96623611, 99148655]}

def solve(n,m,pnum,pden):
    y=SEED[m][:]
    for it in range(14):
        z=[]
        for i,(diag,row) in enumerate(cardinal(n,y)):
            if i==m:break
            center,den,_=phi(row,y,pnum,pden)
            z.append(y[i]-(-1)**i*round(F(center,diag*den)))
        if z==y:break
        y=z
    return y

def radii(y,N,ratio):
    m=len(y)
    return [max(16,isqrt(t*(D-t))*ratio//(100*N*m)) for t in y]


def in_span(n,row,full):
    # Independent triangular membership, without using the reduction trace.
    w=list(map(F,row))
    basis=system(n)
    for k in range(n,-1,-1):
        p=basis[n+1+k-1] if k else basis[-1]
        k0=k+9
        q=w[k0]/p[k0]
        if k==0 and not full and q:return False
        w=[a-q*b for a,b in zip(w,p)]
    return not any(w[n+1:])


def stats(M,reverse=True):
    d=len(M[0]); vals=pluck(M)
    sign=(-1)**(d*(d-1)//2)
    if reverse:
        for idx,v in vals.items():
            sub=[M[i] for i in idx]
            assert det(sub[::-1])==v*sign
            assert det([r[::-1] for r in sub])==v*sign
            assert det([r[::-1] for r in sub[::-1]])==v
    return dict(total=len(vals),negative=sum(x<0 for x in vals.values()),
                zero=sum(x==0 for x in vals.values()),positive=sum(x>0 for x in vals.values()),
                head=vals[tuple(range(d))],offset=vals.get(tuple(range(1,d+1))),
                min=min(vals.values()),max=max(vals.values()),single_reverse_sign=sign)


def chart_steps(M):
    d,T=chart(M)
    rr,cc,Z=red(T);h=len(T);k=len(T[0])
    expected=[[int(i==j)*(1 if i else h*d) for j in range(k)] for i in range(h)]
    if h==5:
        expected[4]=[0]*k
        if k==9:expected[4][8]=1
    assert Z==expected
    def undo(Z,steps):
        V=list(map(list,Z))
        for i,a,b,v in reversed(steps):
            assert a>0 and b>0 and v>0 and i>=1
            tmp=[v*u+a*w for u,w in zip(V[i],V[i-1])]
            assert all(z%b==0 for z in tmp)
            V[i]=[z//b for z in tmp]
        return V
    assert undo(zip(*undo(zip(*Z),cc)),rr)==T
    assert all(d*M[k+i][j]==sum((-1)**l*T[i][l]*M[k-1-l][j] for l in range(k))
                                for i in range(h) for j in range(k))
    assert T[0][-1]>0
    return dict(delta=d,row_steps=len(rr),column_steps=len(cc),special_h5=(h==5))


def orientations(n):
    full=m(n)
    H=full if n%2 else [[r[n+1]]+r[1:n+1]+r[n+2:] for r in full]
    d=2*n+2
    assert len(H[0])==d-1+n%2
    info=stats(H)
    assert info['negative']==0 and info['head']>0 and info['offset']>0
    assert emit_chart(n,H) in (HERE/'ShortSign.lean').read_text()
    rec=dict(T=n,haar=info,chart=chart_steps(H))
    if n%2:
        rec['e0']=stats([r+[int(i==0)] for i,r in enumerate(H)])
        assert rec['e0']['negative']==0 and rec['e0']['head']>0
    else:
        rec['full']=stats(full)
        assert rec['full']['negative'] and rec['full']['positive']
        rec['signs']={}
        for s in [100,400,800]:
            raw=[]; alt=[]; Q=1000
            for j in range(s,s+d):
                a=[j**k for k in range(n+1)]
                g=sum(c*j**i*Q**(9-i) for i,c in enumerate(G))
                raw.append(a+[z*g for z in a])
                alt.append([sum(c*j**i*(Q-j)**(n+9-i) for i,c in enumerate(col)) for col in zip(*full)])
            z=det(raw)
            assert z and z*Q**((n+1)*(n+9))==det(alt)
            rec['signs'][s]=z
        assert rec['signs'][100]*rec['signs'][400]<0
        if n==4:assert rec['signs'][400]*rec['signs'][800]<0
    return rec


def box(n,k,lower):
    m=2*n+2-int(lower)
    if k is None:
        num,den,rad=5,7,0
    else:
        num,den,rad=35+6*k,112,3
    y=solve(n,m,num,den)
    r=([16]*m if k is None else radii(y,8,150))
    assert all(v>0 for v in r)
    bounds=signs(n,y,r,num,den,rad)
    main=max(bounds[:m])
    assert main < F(9,10)
    if k is None:assert main<F(1,31)
    if lower: assert bounds[-1]<F(11,100)
    return dict(T=n,cuts=m,kind="omit" if lower else "attain",p=[num,rad,den],
                center=y,radii=r,max_scaled=main,omitted_scaled=bounds[-1] if lower else None)

def run():
    assert A==[256*B[k]-sum(c*comb(9-j,k-j) for j,c in enumerate(G) if j<=k) for k in range(10)]
    assert 35-3==32 and 35+6*7+3==80 and F(32,112)==F(2,7) and F(80,112)==F(5,7)
    ori=[orientations(n) for n in range(1,8)]
    b=[box(n,None,False) for n in range(1,8)]
    b+=[box(n,k,lower) for n in (2,4,6) for k in range(8) for lower in (False,True)]
    worst=lambda f:max(v[f] for v in b if v[f] is not None)
    out=dict(scale=D,orientations=ori,boxes=b,max_scaled=worst('max_scaled'),
                                        omitted_scaled=worst('omitted_scaled'),certificate_count=len(b),
                                        distinct_submatrices=sum(v[k]['total'] for v in ori for k in ('haar','e0','full') if k in v),
                                        equations=sum(v['cuts'] for v in b),omitted_rows=sum(v['kind']=="omit" for v in b))
    print(json.dumps(out,indent=2,default=str,sort_keys=True))

if __name__=='__main__':run()
