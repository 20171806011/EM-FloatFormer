"""Add product KL projections for mutual and sensitive addresses."""
import profiles as pf
from profiles import *
import os
def logvec(prog,n):
    z=prog.var(n);t=prog.var(n)
    prog.ge([(v,-1) for v in t],1)
    for e,w in zip(z,t):
        prog.row(0,[(e,1)])
        prog.row(1)
        prog.row(0,[(w,1)])
        prog.cones.append(cb.ExponentialConeT())
    return z
def project_word(mask,n):
    return np.unique(np.arange(n)&mask,return_inverse=True)
def mutual_pairs(n,M):
    return [(g,h) for g,h in allpairs(n) if not ((g^h)&~M)]
class Charge(Profile):
    def __init__(self,name,ini,M=None,parts=None,order=None,law=None,info=None,pairs=None,sub=True,**kw):
        n=len(funcs()[name]);k=n.bit_length()-1
        self.M=M=n-1 if M is None else M
        if pairs is None:pairs=mutual_pairs(n,M)
        if info is None:info=seq_info(k,order)
        super().__init__(name,ini,info=info,pairs=pairs,sub=sub,**kw)
        if law is None:law=[1/3,1/3,0.]
        self.law=law
        self.parts0=parts if parts is not None else ({M:law[0]} if M and law[0]>0 else {})
        self.parts1=[]
        for a,b in pairs:
            p={}
            if M and law[1]>0:p[M]=law[1]
            if a!=b and law[2]>0:p[a^b]=p.get(a^b,0)+law[2]
            self.parts1.append(p)
    def makekl(self,p):
        self.q0={};self.q1={}
        for mask,z in self.parts0.items():
            u,v=project_word(mask,self.n)
            self.q0[mask]=(logvec(p,len(u)),v,z)
        for j,parts in enumerate(self.parts1):
            for mask,z in parts.items():
                u,v=project_word(mask,self.n)
                for x in range(2):
                    self.q1[j,x,mask]=(logvec(p,len(u)),v,z)
    def klrow(self,j,x,y):
        A,B,l,P,R,d,J,tgt=self.params
        J0=(1-A)*np.logaddexp(0,-P/(1-A));J1=J-J0
        const=0;items=[]
        for mask,(u,v,z) in self.q0.items():
            items.append((u[v[y]],z*(1-A)))
            const+=z*(P*(y&mask).bit_count()+J0*mask.bit_count())
        g=self.pairs[j][x]
        for mask in self.parts1[j]:
            u,v,z=self.q1[j,x,mask]
            items.append((u[v[y]],z*(1-B)))
            const+=z*(R*((y^g)&mask).bit_count()+J1*mask.bit_count())
        return items,const
    def append(self,prog,shared=None):
        self.params=params(self.ini)
        A,B,l,P,R,d,J,tgt=self.params
        L=self.L;O=self.O;n=self.n
        self.prog=p=prog
        self.c=c=p.var() if shared is None else shared
        if shared is None:p.q[c]=-1.
        self.t=t=p.var(O)
        self.z=z=p.logpair(self.count,n+1)
        self.eta=eta=p.var(L,2)
        self.D=D=p.var(L,2,O)
        self.H=H=p.var(L,2,O)
        self.makekl(p)
        self.rowy=iy=np.empty((L,2,n),int)
        self.rowp=ip=np.empty((L,2,O),int)
        self.rowe=ie=np.empty((L,2),int)
        for j,gpair in enumerate(self.pairs):
            for x,g in enumerate(gpair):
                for a,jj in enumerate(t):
                    ip[j,x,a]=p.row(0,[(H[j,x,a],1)])
                    p.row(0,[(jj,1)])
                    p.row(0,[(D[j,x,a],self.factor[g,a])])
                    p.cones.append(cb.PowerConeT(d/(1+d)))
                core=[(eta[j,x],1),(c,-1)]
                core+=[(z[cid,n,x],wt*A) for cid,wt in zip(self.index[j],self.weights)]
                ie[j,x]=p.ge(core+[(e,-1) for e in H[j,x]]+[(v,-1) for v in t],0)
                for y in range(n):
                    v0,cc=self.klrow(j,x,y)
                    v=[(eta[j,x],-1)]+v0
                    v+=[(z[cid,y,x],wt*B) for cid,wt in zip(self.index[j],self.weights)]
                    v+=[(a,1) for a in D[j,x,self.hits[y]]]
                    iy[j,x,y]=p.ge(v,l*self.err[x,y]+cc)
        return self
    def witness(self):
        w=super().witness()
        X=self.prog.X
        def odds(u):
            z=X[u]
            return z-z[0]
        w.update(q0={str(k):odds(v[0]) for k,v in self.q0.items()},
                 q1={','.join(map(str,k)):odds(v[0]) for k,v in self.q1.items()})
        return w
    def kl(self,w,p=None):
        A,B,l,P,R,d,J,tgt=self.params
        J0=(1-A)*np.logaddexp(0,-P/(1-A));J1=J-J0
        mu0=expit(-P/(1-A));mu1=expit(-R/(1-B))
        y=np.arange(self.n)
        out=np.zeros((self.L,2,self.n))
        grad=np.zeros(5)
        for mask,(u,v,z) in self.q0.items():
            a=w['q0'][str(mask)]
            lo=(a-LS(a))[v]
            h=self.pc[y&mask]
            k=mask.bit_count()
            out+=z*((1-A)*lo+P*h+J0*k)
            if p is not None:
                grad[0]-=z*np.sum(p*(lo+entr(mu0)*k))
                grad[3]+=z*np.sum(p*(h-k*mu0))
        for (j,x,mask),(u,v,z) in self.q1.items():
            a=w['q1'][','.join(map(str,(j,x,mask)))]
            lo=(a-LS(a))[v]
            h=self.pc[(y^self.pairs[j][x])&mask]
            k=mask.bit_count()
            out[j,x]+=z*((1-B)*lo+R*h+J1*k)
            if p is not None:
                grad[1]-=z*np.sum(p[j,x]*(lo+entr(mu1)*k))
                grad[4]+=z*np.sum(p[j,x]*(h-k*mu1))
        return out,grad
    def audit(self,w):
        A,B,l,P,R,d,J,tgt=self.params
        v=w['z']
        v=np.stack([-np.logaddexp(0,v),-np.logaddexp(0,-v)],axis=-1)
        zv=np.einsum('iqyx,q->ixy',v[self.index],self.weights)
        base=l*self.err[None,:,:]+A*zv[:,:,-1:]+B*zv[:,:,:-1]
        base+=self.kl(w)[0]
        t=w['t'];D=w['D']
        pen=d/(1+d)*D*(D/((1+d)*t*np.exp(self.C[np.array(self.pairs)])))**(1/d)
        return (base+D@self.hits.T).min(axis=2)-pen.sum(axis=2)-t.sum()
    def gradient(self):
        return super().gradient()+self.kl(self.witness(),self.primal())[1]
pf.Profile=Charge
def cases(k,limit=None):
    m=len(funcs()[k]).bit_length()-1
    if m<=1:return list(range(1<<m))
    if k in ('AND','nor','xor'):return [0,1,3]
    return list(range(1<<m))
def small_eval(ini,law,select=names[1:-2],tol=1.e-8,verbose=0,sub=True):
    print('const',sop(ini,'0')[0],flush=True)
    for k in select:
        print(k,end=' ',flush=True)
        for M in cases(k):
            o=solve_profile(k,ini,M=M,law=law,tol=tol,verbose=verbose,sub=sub)
            print('%d:%.8f'%(M,value(o)),end=' ',flush=True)
        print(flush=True)
if __name__=='__main__':
    np.set_printoptions(precision=9)
    ini=json.loads(open('profiles.out').read().strip().splitlines()[-1])
    test_gradient('AND',ini,M=3)
    for law in ([1/3,1/3,0],[1/3,0,.5]):
        print('law',law)
        small_eval(ini,law)
    for M in range(8):
        o=solve_profile('mux00',ini,M=M,verbose=1)
        print('mask',M,'active',[(j,'%.4f'%x) for j,x in zip(o.pairs,o.primal().sum(axis=(1,2))) if x>1.e-4],flush=True)

