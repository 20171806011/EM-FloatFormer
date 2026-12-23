from collections import defaultdict
from math import exp
from itertools import permutations
names=['0','P','AND','andnot','nor','xor','mux00','mux01']
def lookup(name,s,y):
    fs=funcs()
    f=fs[name]
    tab=[v for i,v in enumerate(f) if i&s==y]
    m=len(tab).bit_length()-1
    for a in names:
        h=fs[a]
        k=len(h).bit_length()-1
        for perm in permutations(range(m),k):
            for flip in [0,1]:
                if all((h[sum((x>>j&1)<<i for i,j in enumerate(perm))]^flip)==v for x,v in enumerate(tab)):
                    return a
    raise ValueError((name,s,y))
def post(certs,verbose=1):
    # certs: dictionary {class:[(raw bound, {restriction weight})]}
    def sweep(target):
        rew={}
        for name in names:
            if name not in certs:continue
            vals=certs[name]
            up=min([rew[k] for v,h in vals for k in h]+[.1])
            def margin(r):
                return min(v-target-r+sum(w*(1-exp(r-rew[k])) for k,w in h.items()) for v,h in vals)
            if margin(0)<0:return None
            lo=0.
            for it in range(52):
                z=.5*(lo+up)
                if margin(z)<0:up=z
                else:lo=z
            rew[name]=lo
        return rew
    l,h=-.08,.02
    for i in range(56):
        c=.5*(l+h)
        if sweep(c) is not None:l=c
        else:h=c
    if verbose:print('post',l,sweep(l))
    return l,sweep(l)
if __name__=='__main__':
    import sys
    sys.path.extend(['../audit','../.numlib'])
    from profiles import *
    glob=[0.03055812210767176,0.29258407230335415,0.,0.8730770174578104,1.5613073645350162,1.7962711629129073,0.]
    c=constant(glob)[0]
    certs={'0':[(c,{})]}
    for name in names[1:]:
        o=solve_profile(name,glob)
        z=o.witness()
        h=defaultdict(float)
        for (s,y),w in zip(o.se,z['t']):
            h[lookup(name,s,y)]+=float(w)
        val=float(o.audit(z).min())
        certs[name]=[(val,dict(h))]
        print(name,val,dict(h),flush=True)
    v,rew=post(certs)
    A,B,l,P,R,d,J,tgt=params(glob)
    print((log(2)+v-J-P*d0)/(P+l+R))

