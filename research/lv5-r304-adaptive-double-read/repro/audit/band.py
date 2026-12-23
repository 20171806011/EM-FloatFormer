"""Bilateral nearest-neighbor radius 1 transfer tests."""
import itertools, numpy as np
from scipy.optimize import linprog
from scipy.spatial import ConvexHull
from time import perf_counter
q=.452635694307432016913;r=.283617917258344563
P=1+q*q+2*q*r*r
def truth(k):
    M=(1<<(1<<k))-1
    vals=[sum((1<<i) for i in range(1<<k) if (i>>j)&1) for j in range(k)]
    lits=vals+[0]
    lits+=[M^x for x in lits]
    return sorted(set(h&g|(M^h)&f for h,f,g in itertools.product(lits,repeat=3)))
def tab(filter=None):
    choices=truth(3)
    use=[(f,g) for f in choices for g in choices if not filter or filter(f,g)]
    a,b,c=np.indices((4,4,4));f=np.array([x for x,y in use])[:,None,None,None];g=np.array([y for x,y in use])[:,None,None,None]
    x=(a&1)+2*(b&1)+4*(c&1)
    y=(a>>1)+2*(b>>1)+4*(c>>1)
    e=((f>>y)&1)^(b&1)
    d=((g>>x)&1)^(b>>1)
    w=q**((b&1)+(b>>1))*r**(e+d)/P
    return use,w
def apply(w,v):
    return np.einsum('habc,bc->hab',w,v.reshape(4,4)).reshape(-1,16)
def start():
    return np.tile(np.array([1.,q*r*r,q*r*r,q*q])/P,4)
def prune(Y,src=None,tol=1.e-11):
    z=np.argsort(-Y.sum(axis=1))
    out=np.empty_like(Y)
    ids=[]
    for j in z:
        if not np.any(np.all(out[:len(ids),:]>=Y[j]-tol,axis=1)):
            out[len(ids)]=Y[j]
            ids.append(j)
    return np.array(ids)
def test():
    ls,w=tab()
    Y=apply(w,start())
    ids=prune(Y)
    print('pareto',len(ids),'of',len(ls))
    print([ls[j] for j in ids[:30]])
    Y=Y[ids]
    for j in range(8):
        print(ls[ids[j]],Y[j].reshape(4,4))
    for j in [0,1,2,3,5]:
        J=apply(w,Y[j])
        idx=prune(J)
        print(j,'prev',ls[ids[j]],'np',len(idx),'n_add',len(prune(np.concatenate([J[idx],Y])))-len(Y))
if __name__=='__main__':test()

