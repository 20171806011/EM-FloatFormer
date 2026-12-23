"""Find witnesses with Clarabel. check_chain.py is independent of this solver."""
import json,sys
from math import comb
from pathlib import Path
import numpy as np
from make_focus import Market,native,params,project_word,logvec
from check_chain import NUM,GOAL,Q,jobs,check,constant_bound

class Joint(Market):
    def __init__(self,job):
        k,M,T,flag=job
        A,B,l,p,r,c,b,eta=map(float,NUM)
        ini=[A,B,0.,l,p,r,0.]
        m=len(T)
        o=[1,2,0] if m==3 else list(range(m))
        super().__init__(k,ini,[c,b,0.,0.],1.,M,order=o)
        if flag!="-":
            vals=np.array([((b if flag=="T" else a^b)>>o[0])&1 for a,b in self.pairs])
            self.index=np.column_stack([self.index[:,0],self.count+vals,self.index[:,1:]])
            self.count+=2
            self.weights=np.r_[.5,1/6,self.weights[1:]]
        credit=np.array([c*max([0]+[v for i,v in enumerate(T) if (s&~w)&(1<<i)]) for s,w in self.se])
        self.C+=credit
        self.factor*=np.exp(-credit/(2-A-B))
        own=k=="AND" and M!=3
        pr=[]
        for j,h in enumerate(T):
            a=eta if (h<2 if own else h!=0) else 0.
            pr.append((a/(1+h) if own else 0.)+((M>>j)&1)*(1-a)/3)
        d=min(pr)
        layers={}
        if d:layers[self.n-1,0]=d
        for j,v in enumerate(pr):
            if v>d:
                for S in range(self.n):
                    if S>>j&1==0:
                        layers[1<<j,S]=(v-d)/(m*comb(m-1,S.bit_count()))
        self.layers=layers
    def makekl(self,p):
        self.q0={}
        self.q1={}
        def one(a,b):
            x,w=project_word(a,self.n)
            z,v=project_word(b,self.n)
            tab=np.stack([logvec(p,len(x)) for _ in z])
            return tab,tab[v,w]
        for a,b in self.layers:
            self.q0[a,b]=one(a,b)
        for j in range(self.L):
            for a,b in self.layers:
                for x in (0,1):self.q1[j,x,a,b]=one(a,b)
    def klrow(self,j,x,y):
        A,B,l,p,r,rho,J,_=self.params
        terms=[]
        const=0.
        g=self.pairs[j][x]
        for (a,b),w in self.layers.items():
            terms.append((self.q0[a,b][1][y],w*(1-A)))
            const+=w*(p*(a&y).bit_count()+r*(a&(y^g)).bit_count()+J*a.bit_count())
        for (a,b),w in self.layers.items():
            terms.append((self.q1[j,x,a,b][1][y],w*(1-B)))
        return terms,const
    def witness(self):
        X=self.prog.X
        w=dict(t=np.maximum(1.e-17,X[self.t]),D=np.maximum(0.,X[self.D]),
               z=X[self.z[:,:,1]]-X[self.z[:,:,0]])
        for attr in ["q0","q1"]:
            w[attr]={}
            for k,(u,_) in getattr(self,attr).items():
                v=X[u]
                w[attr][",".join(map(str,k))]=v-v[:,:1]
        return native(w)
def find(job):
    a=Joint(job)
    for tol,solver in [(8.e-9,"qdldl"),(2.e-9,"faer"),(3.e-8,"qdldl"),(4.e-10,"qdldl"),(2.e-8,"faer")]:
        try:a.solve(tol=tol,solver=solver)
        except Exception as e:
            print("solver retry",job,str(e),flush=True)
            continue
        if str(a.prog.o.status) not in ("Solved","AlmostSolved"):
            continue
        w=a.witness()
        v=check(job,json.loads(json.dumps(w,allow_nan=False),parse_float=Q))
        if v>GOAL:return w,v
        print("retry",job,v,flush=True)
    raise RuntimeError(job)
def build():
    ans={}
    vals=[constant_bound()]
    for job in jobs():
        w,v=find(job)
        print(len(ans)+1,job,v,flush=True)
        vals.append(v)
        ans[str(job)]=w
    print("cases including constant",len(vals),"minimum",min(vals,key=lambda x:x.lo),flush=True)
    return json.dumps(ans,separators=(",",":"),allow_nan=False)
if __name__=="__main__":
    dst=Path(sys.argv[1] if len(sys.argv)>1 else "chain.json")
    dst.write_text(build())
