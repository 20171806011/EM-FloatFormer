"""Exact Q(sqrt(5)) witness for the hard 222 device. Python 3.10+, no deps."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import json


def need(ok):
    if not ok:
        raise ArithmeticError('private dual failed')


class Quad(tuple):
    """a+b*x where x=(sqrt(5)-1)/2, x*x=1-x. Exact comparisons, no float."""
    def __new__(cls,a,b=0):
        if isinstance(a,cls):
            return a
        return tuple.__new__(cls,(F(a),F(b)))

    def __add__(self,v):
        a,b=self
        c,d=Quad(v)
        return Quad(a+c,b+d)

    __radd__=__add__

    def __neg__(self):
        return Quad(-self[0],-self[1])

    def __sub__(self,v):
        return self+(-Quad(v))

    def __rsub__(self,v):
        return Quad(v)+(-self)

    def __mul__(self,v):
        a,b=self
        c,d=Quad(v)
        return Quad(a*c+b*d,a*d+b*c-b*d)

    __rmul__=__mul__

    def __truediv__(self,v):
        return Quad(self[0]/v,self[1]/v)

    def nonneg(self):
        a,b=self
        c=2*a-b # 2*(a+bx)=c+b*sqrt(5)
        if c>=0:
            return b>=0 or c*c>=5*b*b
        return b>=0 and 5*b*b>=c*c

    def __le__(self,v):
        return (Quad(v)-self).nonneg()

    def __ge__(self,v):
        return (self-Quad(v)).nonneg()

    def fields(self):
        return list(map(str,self))


x=Quad(0,1)
rho=1-x
lam=(1+x)/2
target=(1-lam*lam)/4
need(target==(2-x)/16 and x*x==rho and lam*lam>=F(5,8))
need(target>=F(11,144)+F(1,1024) and target<=F(7,64))
# Available probes by (0-,0+,1-,1+,2-,2+); A,B,C are X, D,E are Y.
I=('A','BE','BCDE','ABD','ACD','ACE')
axes=dict(zip('ABCDE','XXXYY'))
need([''.join('1' if a in row else '0' for row in I) for a in axes]
     ==['100111','011100','001011','001110','011001'])


def test(p,f,metrics,maxima=None):
    """p=prior; f=probability of slot 1, one entry per history/pilot."""
    need(sum(p,Quad(0))==Quad(1) and all(0<=q<=1 for q in p))
    need(all(0<=q<=1 for q in f))
    slots=[]
    for j in (0,1):
        score={}
        for arm in axes:
            score[arm]=sum((p[i//2]*(f[i] if j else 1-f[i])
                            for i,row in enumerate(I) if arm in row),Quad(0))/2
            need(0<=score[arm]<=F(3,4))
            metrics['slot_checks']+=1
        slots.append(score)
    for a,b in product(axes,repeat=2):
        s,t=slots[0][a],slots[1][b]
        need(s+t<=1)
        if axes[a]==axes[b]:
            need(s+t<=lam)
            if maxima is not None:
                key=a+b
                val=2*(s+t)
                if key not in maxima or val>=maxima[key]:
                    maxima[key]=val
            metrics['same_axis']+=1
        else:
            need(s*s+t*t<=F(5,8))
            metrics['mixed_axes']+=1
    metrics['vertices']+=1


def dual():
    branches={}
    maxima={}
    for k in (1,2):
        m=Counter()
        for u,v in product((0,1),repeat=2):
            # Uncharged (zero-prior) history may be given arbitrary entries.
            test([Quad(1)/2 if i in (0,k) else 0 for i in range(3)],(u,v)*3,m)
        branches['merge_0'+str(k)]=m
    m=Counter()
    for j in (0,1):
        test((Quad(1),0,0),(j,)*6,m)
    branches['both_pilots_one_slot_for_0']=m
    for tag,p,zs in [('low',(rho/2,Quad(1)/2,x/2),(0,x)),
                     ('high',(rho,0,x),(x,1))]:
        m=Counter()
        for z,w in product(zs,[0,1]):
            test(p,(0,1,z,w,z,w),m,maxima if tag=='low' else None)
        branches[tag]=m
    counts=sum(branches.values(),Counter())
    need(counts==Counter(slot_checks=180,same_axis=234,mixed_axes=216,vertices=18))
    need(len(maxima)==13)
    return dict(total=counts,branches=branches,
                low_twice_sum_maxima={k:v.fields() for k,v in maxima.items()})


def causal():
    # Independent Bernoulli-x decisions F and G. Include both coin values
    # even when not used. q,h fixed outside all random draws.
    risks=[]
    count=0
    for h,q in product(range(3),(-1,1)):
        err=Quad(0)
        active=Quad(0)
        total=Quad(0)
        for X,Y,U,b,t,fc,gc in product((-1,1),repeat=7):
            j=(b==1) if h==0 else (b==-1 and fc==1)
            a='A' if not j else ('B' if gc==1 else 'C')
            ii=h*2+(U==1)
            d=3*(a in I[ii])-(a in I[ii^1])
            need(1<=4+t*d*X<=7)
            wt=(x if fc==1 else rho)*(x if gc==1 else rho)*(3 if b==U else 1)*(4+t*d*X)/256
            v=lam*t/2-(X+q*Y)
            err+=wt*v*v
            active+=wt*(a in I[2*h+(b==1)])
            total+=wt
            count+=1
        need(total==Quad(1) and active==lam and err-Quad(7)/4==target)
        risks.append(dict(h=h,q=q,active=active.fields(),excess=(err-Quad(7)/4).fields()))
    need(count==768)
    return dict(atoms=count,cases=risks)


if __name__=='__main__':
    print(json.dumps(dict(field='[a,b] denotes a+b*x, x=(sqrt(5)-1)/2',
                          target=target.fields(),public_gap=(target-F(11,144)).fields(),
                          dual=dual(),construction=causal()),sort_keys=True,indent=2))
