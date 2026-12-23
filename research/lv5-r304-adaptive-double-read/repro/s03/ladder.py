"""R304 unrestricted inhomogeneous nearest-neighbour circular strip.
Python 3.10+, NumPy. Keep all assertions. Integer scale D.
"""
from itertools import product
from fractions import Fraction as F
import numpy as np

D=10**8
q,Q=map(F,('.452635694306432','.452635694308432'))
r,R=map(F,('.283617917258245','.283617917258445'))
def masks():
    bits=[tuple(i>>j&1 for i in range(8)) for j in range(3)]
    cols=[(0,)*8,(1,)*8]+bits+[tuple(1-x for x in b) for b in bits]
    out={sum((a if s[i]==0 else b)[i]<<i for i in range(8))
         for s,a,b in product(bits,cols,cols)}
    assert len(out)==62
    return sorted(out)
labs=list(product(masks(),repeat=2))
Z=[[22683558,15273144,15251474,5264629,-7015477,-2694704,-6476634,184731,-7017849,-6474585,-2700167,235806,2317829,-561301,-557850,-2170184],[0,39133662,-3417203,23886936,2091655,-9017752,3655666,-8722682,-2611858,-17834284,-1962449,-10823313,-855546,3490355,424566,2582601],[0,0,38963759,26109435,-2435857,-2733864,-17591916,-11731717,1898998,2123454,-9181490,-9758191,-952055,721424,3514052,2862301],[0,0,0,33240334,861150,-1652204,1942535,-11376931,845882,1891842,-1744019,-11474905,170537,22614,28063,4511527],[0,0,0,0,13232487,6391935,12489297,4356463,1262582,-358955,120643,214595,-5073484,-2321095,-1643355,-463695],[0,0,0,0,0,19845272,-1234376,14757660,-336081,-49299,-1301847,-3318402,276575,-6533433,-84418,-4481407],[0,0,0,0,0,0,14073350,8466095,-1468203,1319347,-365908,1085687,1342713,-1103180,-3316141,-4869850],[0,0,0,0,0,0,0,25456833,655189,682843,-1427071,-3227751,-673403,-9079,-826845,-8243652],[0,0,0,0,0,0,0,0,13072172,12793103,6457120,4667795,-4464202,-1726628,-2550996,-838511],[0,0,0,0,0,0,0,0,0,13764661,-1881952,7098512,672496,-3217651,33780,-3608664],[0,0,0,0,0,0,0,0,0,0,19631871,15138340,173370,-801004,-6670378,-5930148],[0,0,0,0,0,0,0,0,0,0,0,25205514,-457597,-1248223,-66636,-9296050],[0,0,0,0,0,0,0,0,0,0,0,0,9337475,7056600,7077874,5449361],[0,0,0,0,0,0,0,0,0,0,0,0,0,10223308,963419,7790115],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,10176099,7149716],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13356865]]
G={
 (240,240): [[4122960, 1600427, 1603878, 1322875], [1600427, 13114269, 413585, 3519971], [1603878, 413585, 13110313, 3473308], [1322875, 3519971, 3473308, 36708750]],
 (170,170): [[2878109, -355795, -356781, -26598], [-355795, 879597, 55323, -81155], [-356781, 55323, 879456, -80028], [-26598, -81155, -80028, 303714]],
 (192,192): [[4089899, 271415, 277882, 289392], [271415, 32012765, -2047507, 8257686], [277882, -2047507, 31994546, 8169432], [289392, 8257686, 8169432, 39919378]],
 (136,136): [[2586243, -21925, -22040, -6903], [-21925, 352942, 47325, -83040], [-22040, 47325, 352549, -82531], [-6903, -83040, -82531, 297303]],
 (204,204): [[4150337, -18047, -17345, 21989], [-18047, 113655955, 520450, 70679], [-17345, 520450, 113707546, 58086], [21989, 70679, 58086, 20142985]],
 (170,240): [[2697530, -387842, 468492, -45344], [-387842, 935803, -41119, 119730], [468492, -41119, 1554001, -160802], [-45344, 119730, -160802, 533979]],
 (240,170): [[2698194, 468860, -388402, -46074], [468860, 1553814, -42031, -159631], [-388402, -42031, 936407, 120518], [-46074, -159631, 120518, 532676]],
}

# Small rational interval operations, fixed scale.
K=10**40
class I:
    def __init__(self,a,b=None):
        if isinstance(a,I):
            self.l,self.h=a.l,a.h
            return
        self.l=int((F(a)*K)//1)
        self.h=-int((-F(a if b is None else b)*K)//1)
        assert self.l<=self.h
    @staticmethod
    def raw(l,h):
        assert l<=h
        x=I.__new__(I)
        x.l=l
        x.h=h
        return x
    def __neg__(self):return I.raw(-self.h,-self.l)
    def __add__(self,x):
        x=I(x)
        return I.raw(self.l+x.l,self.h+x.h)
    __radd__=__add__
    def __sub__(self,x):return self+(-x)
    def __rsub__(self,x):return (-self)+x
    def __mul__(self,x):
        x=I(x)
        a=[self.l*x.l,self.l*x.h,self.h*x.l,self.h*x.h]
        return I.raw(min(a)//K,-((-max(a))//K))
    __rmul__=__mul__
    def __truediv__(self,x):
        x=I(x)
        assert x.l>0
        return self*I.raw(K*K//x.h,-((-K*K)//x.l))
    def __pow__(self,j):
        assert j in (0,1,2)
        return I(1) if j==0 else self if j==1 else self*self

def eye(n):
    return np.array([[I(int(i==j)) for j in range(n)] for i in range(n)],object)
def inverse(A):
    B=A.copy()
    n=len(B)
    C=eye(n)
    for i in range(n):
        d=B[i,i]
        assert d.l>0
        for j in range(n):
            B[i,j]=B[i,j]/d
            C[i,j]=C[i,j]/d
        for j in range(n):
            if j!=i:
                u=B[j,i]
                B[j]=B[j]-B[i]*u
                C[j]=C[j]-C[i]*u
    return C

U=np.array([[I(F(k,10**7)) for k in row] for row in Z],object)
V=inverse(U)
qq=I(q,Q)
rr=I(r,R)
pp=1+qq**2+2*qq*rr**2
def ivround(M):
    a=np.array([v.l*D//K for v in M.ravel()],np.int64).reshape(M.shape)
    b=np.array([-((-v.h*D)//K) for v in M.ravel()],np.int64).reshape(M.shape)
    assert M.shape==(16,16)
    a,b=np.minimum(a,a.T),np.maximum(b,b.T)
    e=int((b-a).max())
    assert e<=100
    return a+np.eye(16,dtype=np.int64)*(16*e)
def box():
    # lower/upper additions at scale 10^12
    A=np.zeros((len(labs),256),np.int64)
    B=A.copy()
    vals=np.array(labs)
    C=10**4
    bound=0
    for l,m,h in product(range(4),repeat=3):
        x=(l&1)+2*(m&1)+4*(h&1)
        y=(l>>1)+2*(m>>1)+4*(h>>1)
        e=(m&1 ^ ((vals[:,0]>>y)&1))+(m>>1 ^ ((vals[:,1]>>x)&1))
        g=np.outer(U[:,4*l+m],V[4*m+h,:]).ravel()
        v=[g*(qq**m.bit_count()*rr**k/pp) for k in range(3)]
        mn=[[t.l*(D*C)//K for t in row] for row in v]
        mx=[[-((-t.h*(D*C))//K) for t in row] for row in v]
        bound+=max(abs(t) for row in mn+mx for t in row)
        assert bound+C<2**63
        A+=np.array(mn,np.int64)[e]
        B+=np.array(mx,np.int64)[e]
    A=A//C
    assert np.max((B+C-1)//C-A)<=2
    return A.reshape(-1,16,16)

E=(204,204)
SH=[(170,240),(240,170)]
BI=[[(240,240),(170,170)],[(192,192),(136,136)],[E]]
legal={(w,w,w) for w in SH}
for a,b,d in product(BI,repeat=3):
    t=a+b+d
    legal.update(tuple(t[i:i+3]) for i in range(len(t)-2))
assert len(legal)==23 and set(G)=={x for t in legal for x in t}

def regular(label):
    # Natural rank-four factorization, one index per central two-bit state.
    a,b=label
    J=np.array([[I(int(m==i%4)) for m in range(4)] for i in range(16)],object)
    H=np.array([[I(int(m==i//4)) for i in range(16)] for m in range(4)],object)
    x,y=(0,1) if a==170 else (1,0)
    for i in range(16):
        l,m=divmod(i,4)
        if label in SH:
            J[i,m]=qq**m.bit_count()*rr**(((m>>x)^(l>>y))&1)/pp
            H[l,i]=rr**(((l>>y)^(m>>x))&1)
        else:
            if a in (240,192,204):
                s,u,v=0,l,m
            else:
                s,u,v=l,m,0
            xx=(s&1)+2*(u&1)+4*(v&1)
            yy=(s>>1)+2*(u>>1)+4*(v>>1)
            e=((u&1)^((a>>yy)&1))+((u>>1)^((b>>xx)&1))
            t=qq**u.bit_count()*rr**e/pp
            if a in (240,192,204):H[l,i]=t
            else:J[i,m]=t
    return J,H

def exact_special(label):
    J,H=regular(label)
    a=label[0]
    e=np.array([I(1)]*4,object)
    if label in SH:
        # K^2=r*l, where K=HJ and the unscaled l sums to 1.
        M=H@J
        s=I(F(43303,100000))
        rho=(M@e)*s
        ell=np.array([(M@M)[0,j]/rho[0] for j in range(4)],object)
    else:
        s=I(F(1803,1000))
        if label==E:
            rho=(H[:,::4]@e)/s
            ell=e*s
        elif a in (192,240):
            last=(136,136) if a==192 else (170,170)
            J1,H1=regular(last)
            rho=(H@J1@e)/s
            ell=e*s
        else:
            first=(192,192) if a==136 else (240,240)
            J1,H1=regular(first)
            rho=e/s
            ell=(e@H1@J)*s
    assert (ell@rho).l<=K<=(ell@rho).h
    X=np.array([[I(F(k,10**6)) for k in row] for row in G[label]],object)
    inverse(X)
    assert G[label]==list(map(list,zip(*G[label])))
    L=eye(4)-np.outer(rho,ell)
    S=np.outer(ell,ell)+L.T@X@L
    A=U@J
    B=H@V
    return ivround(A@inverse(S)@A.T),ivround(B.T@S@B)

def maxi(a):
    return max(abs(int(a.min())),abs(int(a.max())))
def mul(X,Y):
    assert 16*maxi(X)*maxi(Y)+D<2**63
    return X@Y
def transpose(X):
    return X.swapaxes(-1,-2)
def gram(A):
    # SVD only proposes L,R. Bound the remainder by a separate exact factor.
    X,s,Y=np.linalg.svd(A.astype(float)/D)
    L=np.rint(X*(D*np.sqrt(s))[:,None,:]).astype(np.int64)
    B=np.rint((D*np.sqrt(s))[:,:,None]*Y).astype(np.int64)
    assert max(maxi(L),maxi(B),maxi(A))<=2*D
    err=2+(maxi(D*A-mul(L,B))+D-1)//D
    assert err<=15
    pad=np.eye(16,dtype=np.int64)*16*(err+1)
    P=mul(L,transpose(L))//D+pad
    Q0=mul(transpose(B),B)//D+pad
    for lab in G:
        j=labs.index(lab)
        P[j],Q0[j]=exact_special(lab)
    print('max entry units',maxi(P),maxi(Q0),'remainder',err,flush=True)
    return P,Q0

def summax(X,axis):
    return int(np.abs(X).sum(axis=axis).max())
def prod(X,Y,e=0,f=0):
    # round X Y, controlling the largest entry error in units of 1/D
    u=1+(f*summax(X,-1)+e*summax(Y,-2)+16*e*f+D-1)//D
    return mul(X,Y)//D,u
def trace2(Z,e):
    t=np.abs(Z).sum(axis=(-2,-1))
    assert (maxi(Z)+2*e)*int(t.max())+256*e*e+D<2**63
    v=(Z*transpose(Z)).sum(axis=(-2,-1))+2*e*t+256*e*e
    return (v+D-1)//D
def paircost(P,Q0):
    n=len(P)
    assert 256*maxi(P)*maxi(Q0)<2**63
    Y=P.reshape(n,-1)
    S=np.full((n,n),81*D//100,dtype=np.int64)
    cnt=[0,0]
    for i0 in range(0,n,32):
        z=Q0[i0:i0+32].reshape(-1,256)@Y.T
        li,lj=np.where(z>=94*D**2//100)
        cnt[0]+=len(li)
        for j0 in range(0,len(li),4000):
            i=li[j0:j0+4000]+i0
            j=lj[j0:j0+4000]
            Z=mul(Q0[i],P[j])//D
            k=trace2(Z,1)>90*D//100
            if not k.any():continue
            cnt[1]+=int(k.sum())
            W,e=prod(Z[k],Z[k],1,1)
            S[i[k],j[k]]=trace2(W,e)
        if i0%1024==0:print('row',i0,flush=True)
    assert S.min()>=0 and S.max()<112*D//100
    print('pairs',n*n,cnt,'max',int(S.max()),flush=True)
    return S

def triplecost(P,Q0,A,S):
    ii=[];jj=[];kk=[]
    h=(96*D//100)**2
    for j in range(len(A)):
        a,b=S[:,j],S[j]
        if int(a.max())*int(b.max())<=h:continue
        i=np.flatnonzero(a*b.max()>h)
        k=np.flatnonzero(b*a.max()>h)
        x,y=np.where(a[i,None]*b[None,k]>h)
        ii.extend(i[x]);jj.extend([j]*len(x));kk.extend(k[y])
    i,j,k=map(np.array,(ii,jj,kk))
    mask=np.array([(labs[u],labs[v],labs[w]) in legal for u,v,w in zip(i,j,k)])
    assert int(mask.sum())==23
    values=np.zeros_like(i)
    for h0 in range(0,len(i),2000):
        s=slice(h0,h0+2000)
        M=A[j[s]]
        X,e=prod(transpose(M),Q0[i[s]],2,0)
        Y,f=prod(X,M,e,2)
        Z,g=prod(Y,P[k[s]],f,0)
        values[s]=trace2(Z,g)+1
    assert values.min()>0 and values.max()<2*D
    values=(2000*values+1996)//1997
    values[mask]=D
    print('triples',len(i),'exact',int(mask.sum()),'max',int(values.max()),flush=True)
    return i,j,k,values

def potentials(i,j,k,v):
    # Other unscaled costs are at most .96. Unlisted potentials are 1.
    n=len(labs)
    index,inv=np.unique(np.concatenate((n*i+j,n*j+k)),return_inverse=True)
    a,b=np.split(inv,2)
    X=np.full(len(index),D,dtype=np.int64)
    for t in range(100):
        assert int(X.max())*int(v.max())+D<2**63
        old=X.copy()
        np.maximum.at(X,a,(v*old[b]+D-1)//D)
        if np.all(old==X):break
    print('rounds',t,'raised',int((X>D).sum()),'max',int(X.max()),flush=True)
    assert int(X.max())*96*2000<=100*1997*D
    assert np.all(X[a]*D>=v*X[b])
def run():
    A=box()
    P,Q0=gram(A)
    S=paircost(P,Q0)
    i,j,k,v=triplecost(P,Q0,A,S)
    potentials(i,j,k,v)
if __name__=='__main__':
    run()
