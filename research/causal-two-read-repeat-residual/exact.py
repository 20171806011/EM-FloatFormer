"""Offline rational audit. All count and root evaluations use integers and Fraction."""
from fractions import Fraction as Q
from itertools import product
from math import comb, lcm, isqrt
from pathlib import Path
from functools import lru_cache
import json

if not __debug__:
    raise SystemExit('Run without -O')
SIG=(-1,1)
S=tuple(Q(i,4) for i in (-3,-1,1,3))
P=Q(5,7)
C=Q(20,49)
GCO={1:Q(630,193),3:-Q(840,193),5:Q(756,193),7:-Q(360,193),9:Q(70,193)}
def G(t):return sum(c*t**i for i,c in GCO.items())
def F(t):return sum(c*t**(i+1)/(i+1) for i,c in GCO.items())
def roots(poly,bins,grid,limit):
    """Revalidate alternating bins, then Newton identities, not sampled roots."""
    assert len(poly)==len(bins)+1 and poly[0]
    def sign(x):
        a=poly[0]
        for i,c in enumerate(poly[1:],1):
            a=a*x+c*grid**i
        return a
    assert all(sign(b)*sign(b+1)<0 for b in bins)
    out=[Q(0)]
    n=len(bins)
    for k in range(1,limit+1):
        val=sum(poly[i]*out[k-i] for i in range(1,min(n,k-1)+1))
        if k<=n:val+=k*poly[k]
        out.append(-Q(val,poly[0]))
    return out

def parent_moms(pack):
    n=pack['n']
    bins=pack['edge_bins']
    assert pack['p']=='5/7' and n==pack['N']+10==len(bins)
    assert bins==sorted(set(bins)) and 0<=bins[0]<bins[-1]<pack['grid']
    so=roots(pack['odd_poly'],bins[::2],pack['grid'],n+1)
    se=roots(pack['even_poly'],bins[1::2],pack['grid'],n+1)
    m=[(n%2-P-so[k]+se[k])/k for k in range(1,n+2)]
    assert not any(m[:n]) and m[n]
    return m

def moments(A,p,N):
    assert all(0<=a<b<=1 for a,b in A)
    assert all(c>=b for (_,b),(c,_) in zip(A,A[1:]))
    return [(sum(b**k-a**k for a,b in A)-p)/k for k in range(1,N+11)]

def tilted(M,q,s):
    return [(M[k]+s*q*sum(c*M[k+i] for i,c in GCO.items()))/2 for k in range(len(M)-9)]

def multiply(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j]+=x*y
    return out

@lru_cache(maxsize=12)
def basis(n):
    """Coefficients of (2+t)^j (2-t)^(n-j) times binomial(n,j)."""
    a=[comb(n,i)*2**(n-i)*(-1)**i for i in range(n+1)]
    matrix=[a]
    for j in range(1,n+1):
        c=[]
        for z in a[:n]:
            v=z+(c[-1] if c else 0)
            assert v%2==0
            c.append(v//2)
        assert multiply(c,[2,-1])==a
        a=multiply(c,[2,1])
        matrix.append([x*comb(n,j) for x in a])
    assert [sum(col) for col in zip(*matrix)]==[4**n]+[0]*n
    return matrix

def atoms(W,q,n):
    den=lcm(*(v.denominator for v in W[:n+1]))
    num=[int(v*den)*q**k for k,v in enumerate(W[:n+1])]
    out=[Q(sum(u*v for u,v in zip(row,num)),4**n*den) for row in basis(n)]
    assert sum(out)==W[0]
    return out

def joint(M,n):
    return {s:sum(abs(x) for q in SIG for x in atoms(tilted(M[q],q,s),q,n)) for s in S}

def exact_prefix(pack):
    n=pack['N']
    M=parent_moms(pack)
    assert [joint({q:M for q in SIG},t) for t in range(n+1)]==[{s:Q(0) for s in S}]*(n+1)
    nxt=n+1
    byTilt={}
    for s in S:
        single=rep=Q(0)
        for q in SIG:
            W=tilted(M,q,s)
            d=W[nxt]*q**nxt
            assert d
            counts=atoms(W,q,nxt)
            single+=abs(d)/2
            rep+=sum(abs(i) for i in counts)
            assert all(z==comb(nxt,j)*(-1)**(nxt-j)*d/4**nxt for j,z in enumerate(counts))
            # Independent polynomial formation for each full ordered transcript.
            sub=[Q(0)]*(nxt+1)
            den=lcm(*(v.denominator for v in W))
            nums=[int(v*den) for v in W]
            for bits in product(SIG,repeat=nxt):
                a=[1]
                for u in bits:a=multiply(a,[2,q*u])
                z=Q(sum(x*y for x,y in zip(a,nums)),4**nxt*den)
                assert z
                sub[bits.count(1)]+=z
            assert sub==counts
        assert single==rep*2**n and rep>0
        byTilt[str(s)]={'single_power':single,'repeated':rep,'ratio':rep/single}
    return {'T':n,'cuts':n+10,'ordered_next_cases':len(SIG)*len(S)*2**nxt,
            'next_moment':M[-1],'first_mismatch':byTilt}

def bracket(x,y,scale=10**15):
    assert x<=y
    return [(x*scale)//1,-((-y*scale)//1)]
def calibrated():
    def derivative(d):
        u,v=F(P+d),F(1-P+d)
        A,B=1-u-v,u-v
        a,b=G(P+d),G(1-P+d)
        return A*B-d*((a+b)*B+A*(a-b))
    def h(d):
        u,v=F(P+d),F(1-P+d)
        return Q(3,14)*(1-u-v)/(u-v)
    lo,hi=Q(0),Q(1,10)
    assert derivative(lo)>0>derivative(hi) and h(hi)>0
    for _ in range(72):
        z=(lo+hi)/2
        if derivative(z)>0:lo=z
        else:hi=z
    assert derivative(lo)>0>derivative(hi) and 0<h(hi)<h(lo)<Q(3,14)
    # Products bounded in opposite directions, not by endpoint values of the product.
    b0=C-2*hi*h(lo); b1=C-2*lo*h(hi)
    assert Q(2,7)<b0<b1<C
    assert ((Q(3,7)+Q(3,4)*F(Q(3,7)))/2)==Q(19586345889,62305969208)>Q(2,7)+Q(1,64)
    a,b=P+lo,P-lo
    pp,pm=P+h(lo),P-h(lo)
    assert pp+(1-2*pp)*F(a)==pm+(1-2*pm)*(1-F(1-b))
    # Each lower/upper endpoint arrangement attains its full-observation value.
    assert (a+pp-2*a*pp+b+pm-2*b*pm)/2==C-2*lo*h(lo)
    return dict(scale=10**15,beta=bracket(b0,b1),d=bracket(lo,hi),h=bracket(h(hi),h(lo)),
                critical_equation_root=[lo,hi],example_d=lo,example_h=h(lo))

def holes(m):
    return [(Q(7*i+1,7*m),Q(7*i+6,7*m)) for i in range(m)]

def floor_scaled(x):return (x*10**12)//1

def examples():
    rows=[]
    for n in [1,2,8,16,32,64,128,256]:
        one=[(Q(0),P)]
        e=joint({q:moments(one,Q(1),n) for q in SIG},n)
        assert set(e.values())=={Q(2,7)}
        delta=Q(2,7*385*3**n)
        e2=joint({q:moments(one,1-delta,n) for q in SIG},n)
        assert set(e2.values())=={Q(2,7)-delta}
        for m in [1,2,4,8]:
            A=holes(m)
            assert sum(b-a for a,b in A)==P
            comp=moments(A,P,n)
            tv=joint({q:comp for q in SIG},n)
            assert max(tv.values())<=C
            # Density floor and a rounded exponential lower estimate, using exp(1)<3.
            delta=Q(1,2695*3**((n+m*m-1)//(m*m)))
            point=moments(A,1-delta,n)
            per=[]
            for q,s in product(SIG,S):
                active=atoms(tilted(point,q,s),q,n)
                assert max(active)<=0
                per.append(sum(active))
            e3=joint({q:point for q in SIG},n)
            assert set(e3.values())=={Q(2,7)-delta}
            assert -sum(per)==len(S)*(Q(2,7)-delta)
            rows.append(dict(T=n,cuts=2*m,fixed_max_tv_floor_1e12=floor_scaled(max(tv.values())),
                    fixed_min_tv_floor_1e12=floor_scaled(min(tv.values())),
                    free_TV_saving_exact=delta,free_bin_inequalities=8*(n+1)))
    return rows

def raw_check():
    # Marginalize the primitive history and latent signs. No device simulator.
    hcut=Q(1,5)
    Mbench=moments(holes(3),Q(0),10)
    Mraw=moments([(Q(0),P)],Q(0),10)
    Mfake=moments([(Q(0),Q(1))],Q(0),10)
    M0=[Q(0)]*20
    led=[]
    for label,under in [('one',Mraw),('holes',Mbench),('free_ref',Mfake),('negative',M0)]:
        losses=[]
        for h,c in product(SIG,repeat=2):
            old=h if h==c else 0
            w=loss=Q(0)
            for z,b,t,v,q in product(SIG,repeat=5):
                hh,cc=(old,old) if old else (-b,b)
                a=cc*z; tilt=v*(Q(1,2)+Q(c*a*t,4))
                plus=tilted(under,q,tilt)[0] if a==-1 else ((1+q*tilt)/2 if hh*z==1 else 0)
                for u in SIG:
                    m=plus if u==1 else (1+q*tilt)/2-plus
                    joint=Q(1,4)*(1+Q(z*t,2))/2*(1+Q(3*b*c,4))/2*m
                    assert joint>=0
                    w+=joint
                    loss+=joint*(hcut*abs(u-h*t)+(1-hcut)*abs(q-v))/2
            assert w==1
            losses.append(loss)
        led.append({'name':label,'values':losses})
    assert set(led[0]['values'])==set(led[1]['values'])=={Q(33,140)}
    assert max(led[2]['values'])>Q(33,140)
    return led

def rerun():
    # s fixed; refreshed X_i are independent. Under one shared X, two positives
    # have an extra variance term even before linking to the stored label.
    out=[]
    for s in S:
        ex=s*sum(c/(i+2) for i,c in GCO.items())
        ex2=Q(1,3)
        one=Q(1,2)+ex/4
        two=Q(1,4)+ex/4+ex2/16
        assert two-one**2==(ex2-ex**2)/16>0
        out.append(dict(s=s,one_plus=one,shared_two_plus=two,refreshed_two_plus=one**2))
    return out

def coefficient_checks():
    # Exact degree elevation for shifted Chebyshev polynomials: examples only.
    rows=[]
    a,b=[1],[-1,2]
    for k in range(1,25):
        for n in (2*k,4*k,k*k+k):
            def coeff(j):
                # Bernstein coefficient of x^i in degree n is C(j,i)/C(n,i).
                return sum(c*Q(comb(j,i),comb(n,i)) for i,c in enumerate(b) if i<=j)
            u=[coeff(j) for j in range(n+1)]
            assert u[0]==(-1)**k and u[-1]==1
            for t in (Q(1,4),Q(1,2),Q(5,7)):
                first=sum(c*t**i for i,c in enumerate(b))
                rhs=sum(v*comb(n,j)*t**j*(1-t)**(n-j) for j,v in enumerate(u))
                assert first==rhs
            peak=max(abs(v) for v in u)
            # exp(z) >= 2^floor(z), an elementary rational check.
            assert peak<=16*2**(2*k*k//n)
            rows.append([k,n,floor_scaled(peak)])
        c=multiply(b,[-2,4])
        for i,x in enumerate(a):c[i]-=x
        a,b=b,c
    return rows

def finite_path():
    # T=2, first order 1 then 2 or 3 according to sign; compare all paths.
    p=Q(5,7)
    m=moments([(Q(0),p)],p,9)
    index=[]
    for s,q in product(S,SIG):
        w=tilted(m,q,s)
        vals=[]
        for a,b in product(SIG,repeat=2):
            k=2 if a==1 else 3
            delta=w[0]/4+q*a*w[1]/8+(q**k)*b*w[k]/8+(q**(k+1))*a*b*w[k+1]/16
            vals.append(delta)
        assert sum(vals)==w[0]
        index.append([str(s),q,sum(abs(v) for v in vals)])
    return index

def patches():
    # The root is not rational: use a nearby rational d, match the balancing
    # h(d) exactly, and compare separately to the certified lower endpoint.
    out=[]
    for d in (Q(0),Q(54931338497,10**12)):
        a,b=P+d,P-d
        h=Q(3,14)*(1-F(a)-F(1-b))/(F(a)-F(1-b)) if d else Q(0)
        pp,pm=P+h,P-h
        assert Q(1,5)<=pp<=Q(4,5)
        betaLo=Q(402249467874656,10**15) if d else C
        for n in (1,9,36,81):
            m=isqrt(n)
            width=Q(1,16384*m)
            for visits in sorted({1,m}):
                left=a-visits*width
                positive=[(Q(0),left+width)]
                positive+=[(left+2*i*width,left+(2*i+1)*width) for i in range(1,visits)]
                assert sum(v-u for u,v in positive)==a
                negative=[(1-b,Q(1))] if d else [(Q(0),b)]
                y1=sum(F(v)-F(u) for u,v in positive)
                y2=sum(F(v)-F(u) for u,v in negative)
                change=abs(y1-F(a))
                assert change<=4*(visits*width)**2
                total=C-2*d*h+Q(3,8)*abs(pp+(1-2*pp)*y1-pm-(1-2*pm)*y2)
                table={1:moments(positive,pp,n),-1:moments(negative,pm,n)}
                tv=joint(table,n)
                margin=Q(visits,67108864*m)
                assert max(tv.values())+margin<=betaLo<=total
                out.append({'d':d,'T':n,'m':visits,'switches':2*visits-1,
                    'max_tv_floor_1e12':floor_scaled(max(tv.values())),
                    'target_floor_minus_margin':betaLo-margin})
    return out

if __name__=='__main__':
    path=Path(__file__).resolve().parent/'records'/'parent-cuts.json'
    old=json.loads(path.read_text())
    result={'sign_order':SIG,'tilts':S,'raw':raw_check(),'threshold_sensitivity':calibrated(),
        'full_ordered_prefix':[exact_prefix(x) for x in old],
        'tilt_repetition':rerun(),'finite_visits':examples(),'elevation':coefficient_checks(),
        'optional_menu_smoke':finite_path(), 'patch':patches()}
    print(json.dumps(result,default=str,sort_keys=True,indent=2))
