"""Transfers for fully reciprocal roots."""
from make_focus import *
from itertools import combinations,product
@lru_cache(None)
def order_after(name,S,w):
    k=len(funcs()[name]).bit_length()-1;f=funcs()[name]
    return sum(1<<j for j in range(k) if not ((S>>j)&1) and any((i&S)==w and f[i]!=f[i^(1<<j)] for i in range(1<<k)))
def bval(name,M,cv,nu,S=0,w=0):
    a=order_after(name,S,w)
    return cv[a.bit_count()]+(nu if a and not (a&~M) else 0.)
class Full(Market):
    def __init__(self,name,ini,cv,nu,M,H,**kw):
        self.nu=nu;self.Rfull=H
        super().__init__(name,ini,cv,1.,M,**kw)
        self.bon=bval(name,M,cv,nu)-nu*H.bit_count()/3
        self.incr=np.array([self.diff(cv,nu,s,w) for s,w in self.se])
        self.C=J=self.C -np.array([cp(ini,name,cv,s,w)-mc(ini,name,cv) for s,w in self.se])+self.incr
        d=params(ini)[5]
        self.factor=d**(d/(1+d))/(1+d)*np.exp(-self.C/(1+d))
        self.prices=np.array([(1/3 if H>>j&1 else .5) if M>>j&1 else 0 for j in range(self.m)])
        self.parts0=parts_of(self.prices)
        self.parts1=[self.parts0]*self.L
    def diff(self,cv,nu,s,w):
        return bval(self.name,self.M,cv,nu,s,w)-bval(self.name,self.M,cv,nu)+nu*(s&self.Rfull).bit_count()
    def grad(self):
        ini,cv,nu=self.ini,self.credit,self.nu
        tm,v0=self.sensitivity()
        def fixed(t):
            u=t[:4]
            nv=t[-1]
            b=bval(self.name,self.M,u,nv)-nv*self.Rfull.bit_count()/3
            return tm@np.array([self.diff(u,nv,s,w) for s,w in self.se])-b
        grad=np.r_[self.gradient(),[fixed(v) for v in np.eye(5)]]
        obj=self.v(True)
        grad[2:5]-=obj
        return obj,grad/sum(ini[3:6])
def fone(label,ini=FOCUS,cv=REW,nu=.001,**kw):
    k,M,H=label
    if k=='0':
        ct,g=constant(ini)
        score=sop(ini,k)[0]-cv[0]/sum(ini[3:6])
        g[2:]-=score
        return score,np.r_[g,-1.,0.,0.,0.,0.]/sum(ini[3:6])
    o=Full(k,ini,cv,nu,M,H,**kw).solve(7e-9)
    return o.grad()
def genfull(select=names):
    for k in select:
        for M in cases(k):
            for H in range(M+1):
                if H&~M:continue
                if k in ('AND','xor','nor') and M==3 and H==2:continue
                yield k,M,H
def ftable(ini=FOCUS,cv=REW,nu=.001,select=names,**kw):
    l=list(genfull(select))
    for k,m,h in l:
        v,_=fone((k,m,h),ini,cv,nu,**kw)
        print(k,m,h,round(v,9),flush=True)
if __name__=='__main__':
    for nu in (0.,.0006,.001,.0018):
        print('nu',nu)
        ftable(nu=nu,select=['0','P','AND','andnot'])

