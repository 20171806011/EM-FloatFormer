"""binary_states.py. Rational checks. Use python3 -B, without -O."""
from itertools import product
from fractions import Fraction as F
ql,Q=map(F,('.452635694306432','.452635694308432'))
rl,R=map(F,('.283617917258245','.283617917258445'))
H=F('1.1303531785')
lo,hi=1+ql**2+2*ql*rl**2,1+Q**2+2*Q*R**2
B0,B=1+ql*rl,1+Q*R
assert H**2<lo and B<H
p=Q*(1-R)/B
v=Q*R/B
d,h,g=map(F,('.073','.196','.09'))
c=F('.18')
rho=F('.0721')
b=F('.00084')
f=F('1.00338')             # >=exp(4b)
assert f*(1-4*b)>1
negcap=F('.9997')
tmax=F('.012')
T,L=F('.9952'),F('.9996')
k0,k1=F('.000065'),F('.000067')
bits=tuple(product(range(2),repeat=2))
st=tuple(product(range(3),repeat=2))
def vec(tab):
    return {(i,j):tab[i][j] for i,j in st}
def proxy(mu,mass,w):
    u=[F(1,2),F(1,2)-w,w]
    assert min(mu.values())>=0 and min(u)>=0
    cnt=0
    for j in range(1,512):
        A={s for k,s in enumerate(st) if (j>>k)&1}
        if (0,0) in A or not all((a,l) in A for i,k in A for a,l in st if a>=i and l>=k):
            continue
        assert sum(mu[s] for s in A)<=mass*sum(u[i]*u[k] for i,k in A)
        cnt+=1
    assert cnt==18

def pair():
    dx=Q*R*(1-rl)/lo
    dn=ql*rl*(1-R)/hi
    ex,en=1-B0**2/hi,1-B**2/lo
    mu=vec([[1/lo,Q*R**2/lo,0],
            [Q*R**2/lo,Q**2*R**2/lo+ex,dx],
            [0,dx,0]])
    # Veto a positive extra edge at target 00 or a negative one at target state 1.
    u=F('.024')
    w=F('.16')
    mn=(ql*rl**2+ql**2*rl**2)/hi+en+dn
    mx=sum(mu[1,i] for i in range(3))
    assert k0<u*en/hi<=u*ex/lo<k1
    assert k0<w*en*mn<=w*ex*mx<k1
    assert max(u/lo,w*mx,k1)<F('.019')
    proxy(mu,F('.981'),c)
    assert dx*f/(1-k1)<d
    print('D activity incl. costs <',float(dx*f/(1-k1)))
def mt(A,B):
    return [[sum(x*y for x,y in zip(a,z)) for z in zip(*B)] for a in A]
def powers(M,k):
    R0=[[int(i==j) for j in bits] for i in bits]
    out=[R0]
    for _ in range(k):
        R0=mt(R0,M)
        out.append(R0)
    assert all(a<b0 for x,y in zip(mt(R0,M),R0) for a,b0 in zip(x,y))
    return out
def tri():
    t=[[170356,32365,170139],[32365,100367,81748],[170139,81748,378246]]
    mu={z:F(t[z[0]][z[1]],10**7) for z in st}
    def K(x,y,z,a,l):
        return Q**(x+y+z)*R**((x^(y*a))+(y^(x*z))+(z^(y*l)))/H**3
    for x,z in bits:
        for a,l in bits:
            assert sum(mu[i,j] for i,j in st if (i==x or i==2 and x==a)
                       and (j==z or j==2 and z==l))>=K(x,1,z,a,l)
        mu[x,z]+=K(x,0,z,0,0)
    assert sum(mu.values())<=T
    proxy(mu,T,h)
    assert 2*f*sum(mu[2,j] for j in range(3))<T*h
    assert f**2*mu[2,2]<T*h**2
    assert all(mu[i,j]==mu[j,i] for i,j in st)
def end(u,v):
    if not u:return [1,Q*R**(1+v),0]
    if not v:return [R-R*Q*(1-R),Q*R**2,R*Q*(1-R)]
    return [R**2,Q-R*(1-R),R*(1-R)]
def pos():
    for u,v in bits:
        W=end(u,v)
        assert min(W)>=0
        for x,a in bits:
            assert W[x]+W[2]*(x==a)>=Q**x*R**((x^(u*a))+(u^(x*v)))
    M=[[Q**w*R**(v^(u*w))*(v==j)/H for j,w in bits] for u,v in bits]
    A=[[Q**(u+v)*end(u,v)[i]/H**4 for u,v in bits] for i in range(3)]
    Z=[end(v,u) for u,v in bits]
    for k,J in enumerate(powers(M,7)):
        mu=vec(mt(mt(A,J),Z))
        assert sum(mu.values())<L
        proxy(mu,L,c)
        assert all(mu[i,j]==mu[j,i] for i,j in st)
        assert 2*f*sum(mu[2,j] for j in range(3))<L*g
        assert f**2*mu[2,2]<L*g**2
        if k>=6:
            assert sum(J[i][i] for i in range(4))<F('.974')
    print('positive transfer and proxies OK')
def negstats(mu,mass,switch=0):
    assert min(mu.values())>=0 and sum(mu.values())<=mass
    for k in (0,1):
        assert sum(mu[z] for z in st if z[k]==2)<=mass*rho
        assert sum(mu[z] for z in st if z[k]!=0)<=mass/4
    assert mu[2,2]<=mass*rho**2
    a=f*(1+p)*switch
    assert a/(mass+a)<=tmax
    assert mass+a<=negcap
    assert rho*f<d
    return float(mass+a)
def neg():
    def K(x,y,a,l):
        return Q**(x+y)*R**((x^(y*(1-a)))+(y^(x*(1-l))))/H**2
    M=[[K(v,j,u,w) for j,w in bits] for u,v in bits]
    A=[[Q**u*end(u,1-v)[i]/H**2 for u,v in bits] for i in range(3)]
    Z=[[Q**v*end(v,1-u)[j]/H**2 for j in range(3)] for u,v in bits]
    for k,J in enumerate(powers(M,4)):
        if k>=2:
            negstats(vec(mt(mt(A,J),Z)),F('.999'))
            assert sum(J[i][i] for i in range(4))<F('.994')
    print('negative transfer OK')

SHORT={
 (2,0): [
    6125525623,223028056,0,223028056,8120373,0,0,0,0,
    223028056,691652076,563339934,6,45693786,114903401,0,0,0,
    223028056,28631365,0,628706831,45693786,0,566015187,115416563,0,
    8120373,3675574,9284008,3675574,6,0,9284008,0,20682636,
    2,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,
    0,0,0,0,60269991,0,0,0,
    0,42352456,0,12051570,0,0,0,5865967,
    0,0,0,0,0,0,0,0,
    0,0,0,0,28631359,0,513163,0,
    0,0,0,0,0,0,0,0,
    0,11226985,0,0,0,12051570,0,5865967],
 (2,2): [
    6125525623,6,0,223028056,8120373,0,0,223028050,0,
    223028056,165103828,607941934,28631365,88791251,72319098,0,481946248,0,
    223028056,100950463,0,1254992009,45693786,0,0,0,0,
    8120373,12959581,20510992,29268300,1663700,4202273,0,0,12223214],
 (3,0): [
    4794187787,174554554,0,174554554,6355471,0,0,0,0,
    174554554,517709985,440902152,6355471,10142913,25619667,0,0,0,
    174554554,22408550,0,6355471,815893,0,0,0,0,
    6355471,2876717,7266197,231407,104746,264560,0,0,0,
    174554554,6355471,0,22408550,815893,0,0,0,0,
    22408550,69493129,56601076,2876717,8921227,7266197,0,0,0,
    982228749,126094204,0,126094204,16187424,0,0,0,0,
    10142913,6,16187418,1302108,6,2078070,0,0,0,
    173679737,6355471,0,540451780,10142913,0,441776969,16053080,0,
    6355471,10142913,16053080,10142913,63556021,47350475,16053080,47350475,42981149,
    12850397,6,0,35762580,4591048,0,90331624,11596376,0,
    815893,369306,932803,1302108,6,2078070,3288940,932803,3977257,
    6355471,231407,0,6,104746,0,10142907,264560,0,
    815893,1302108,3288940,6,6,932803,1302102,2416944,3977257,
    10142913,1302108,0,6,6,0,16187418,2078070,0,
    104746,6,167159,6,6,0,167159,0,266774,
    6,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,
    874818,0,0,0,0,0,9566588,0,
    0,0,0,0,9566588,0,0,0,
    9558154,0,2876711,0,0,0,0,0,
    0,0,0,0,0,0,338875,0,
    0,5910173,0,319928,0,2876711,0,0,
    0,758722,0,5202176,0,369300,0,1145268,
    0,9432250,0,1210871,0,4591042,0,589378,
    0,97402,0,155447,0,47410,0,75662,
    6,0,0,0,0,0,0,0,
    0,0,23616613,0,0,0,0,0,
    0,0,0,0,0,0,0,0,
    0,8786883,0,0,0,319928,0,0,
    0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,
    0,9432250,0,4591042,0,1210871,0,589378,
    0,0,0,0,0,0,0,0,
    0,0,9566588,0,0,0,0,0,
    0,0,0,0,0,0,0,0,
    0,1128022,0,0,0,5541050,0,806393,
    0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,
    0,498871,0,47410,0,155447,0,75662],
 (3,2): [
    4794187787,174554554,0,174554554,6355471,0,0,0,0,
    174554554,541326597,440902152,6355471,10142913,25619667,0,0,0,
    174554554,6,0,6355471,815893,0,0,22408544,0,
    15142353,2876717,7266197,551334,104746,264560,0,0,0,
    174554554,6355471,0,22408550,815893,0,0,0,0,
    22408550,35762580,90331624,2876717,8421882,7765543,0,0,0,
    405462923,126094204,0,126094204,16187424,0,576765826,0,0,
    24166204,4591048,11596376,3102356,589384,1488692,0,0,0,
    174554554,6355471,0,982228749,35762580,0,0,0,0,
    6355471,10142913,25619667,35762580,6,90331624,0,110906490,0,
    79009625,10142913,0,35762580,4591048,0,0,0,0,
    2876717,1302108,7266197,3102356,589384,1488692,0,0,0,
    6355471,231407,0,10142913,369306,0,0,0,0,
    815893,2530225,2060824,6,4038069,3288940,1302102,0,0,
    35762580,6,0,4591048,589384,0,0,4591042,0,
    6,167165,932803,47416,21466,119750,369300,0,0],
 (3,3): [
    4794187787,6,0,6,6355471,0,174554548,174554548,0,
    174554554,541326597,440902152,6355471,19709501,16053080,0,0,0,
    174554554,22408550,0,6355471,815893,0,0,0,0,
    6355471,2876717,16053080,551334,104746,264560,0,0,0,
    174554554,6355471,0,6,815893,0,22408544,0,0,
    22408550,6,56601076,6,7467963,8719461,2876711,69493123,0,
    982228749,126094204,0,3233811,16187424,0,122860393,0,0,
    10142913,4591048,25619667,6,589384,1488692,3102350,0,0,
    174554554,6,0,982228749,10142913,0,0,22408544,0,
    6355471,6,40887318,35762580,16187424,40887318,0,35762574,49444307,
    22408550,10142913,0,126094204,4591048,0,0,0,0,
    815893,6,2060824,6,589384,1488692,14690032,2521524,8695,
    6355471,6,0,6,104746,0,10142907,815887,0,
    815893,4591048,9796128,6,589384,1488692,1302102,0,1800249,
    10142913,6,0,16187424,589384,0,0,4591042,0,
    104746,6,264560,6,21466,54203,377515,167159,157661],
}

def short():
    den=10**10
    for n,addr in ((2,0),(2,2),(3,0),(3,2),(3,3)):
        a=SHORT[n,addr]
        assert all(type(x)==int and x>=0 for x in a)
        mids=list(product(range(2),repeat=2*n-2))
        t=len(mids)
        assert len(a)==t*(9 if addr else 25)
        rows=a[:9*t]
        ports=[a[9*t:17*t],a[17*t:]]
        sw=0
        for v0 in ports:
            assert sum(v0[::2])==sum(v0[1::2])
            sw+=sum(v0[::2])
        mu={(i,j):F(sum(rows[i*3+j::9]),den) for i,j in st}
        cost=negstats(mu,sum(mu.values()),F(sw,den))
        ntest=0
        for k,u in enumerate(mids):
            for l,r,x,y in product(range(2),repeat=4):
                v0=(l,x,*u,y,r)
                if addr and l!=v0[2*addr]:
                    continue
                ntest+=1
                e=sum((v0[j]^(v0[j+1]*(1-v0[j-1])))+
                      (v0[j+1]^(v0[j]*(1-v0[j+2]))) for j in range(1,2*n,2))
                m=sum(rows[k*9+i*3+j] for i,j in st
                     if (i==x or i==2 and x==1-l) and (j==y or j==2 and y==1-r))
                if not addr:
                    m+=sum(port[8*k+4*x+2*y+c0] for port,c0 in zip(ports,(l,r)))
                assert F(m,den)>=Q**sum(v0[1:-1])*R**e/H**(2*n)
        print('short',n,addr,'tests',ntest,'weighted mass <=',cost)
def combine():
    a=p**4/4
    a3=p*h**3
    assert p+v<F(1,2) and d<g<c<h<p
    assert max(p*c**3,p**2*h**2/2,p**3*h/3)<a
    assert h**4<a3
    assert 1/(1+a)<1-2*b
    for j in (1,2):
        assert (1+(1+a)**(-j))/2<1-j*b
    z=2*p
    assert z<1 and max(h/z,z*z)<F(1,2)
    assert F(3,4)*p*z*d**2<b
    assert (1+z*z)/2*z*z*d*d<2*b
    vals=[B/H*(1+a),T*(1+a3)**2,L*(1+g**4)**2,
          negcap*(1+d**4)**2/(1-tmax**2/2),(1-k0)**4*(1+d**4)**7]
    assert all(0<v0<1 for v0 in vals)
    print('final factors',*[float(x) for x in vals])
if __name__=='__main__':
    pair()
    tri()
    pos()
    neg()
    short()
    combine()
