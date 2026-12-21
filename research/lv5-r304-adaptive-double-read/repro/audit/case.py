"""Refine profile conditioning: selector, literal branch (signed), or unreduced."""
import profiles as pf
from profiles import *
def states(m,mode):
    return [(g,h) for g,h in allpairs(1<<m) if all(
        (c!='+' or (g>>j&1)<=(h>>j&1)) and (c!='-' or (g>>j&1)>=(h>>j&1))
        for j,c in enumerate(mode))]
def program(mode,order=None,first=None):
    k=len(mode)
    if order is None:order=list(range(k)) if k<3 else [1,0,2]
    if first is None:first=[0]*k
    out=[]
    a=0
    for j in order:
        c=mode[j]
        if c=='*':out+=[(j,0),(j,1)] if first[j]==0 else [(j,1),(j,0)]
        elif c=='?':out+=[(j,-1),(j,0)]
        elif c in '+-':out+=[(j,-1),(j,0)]
        elif c=='.':out+=[(j,-2),(j,-3)]
        else:raise ValueError(mode)
    return out
def sequence(acts):
    a=b=d=0
    ls=[(0,0,0)]
    for j,c in acts:
        if c==0:a|=1<<j
        if c==1:b|=1<<j
        if c==-1:d|=1<<j
        if c==-3:a|=1<<j;b|=1<<j
        ls.append((a,b,d))
    return [(1/(j+1)-(0 if j+1==len(ls) else 1/(j+2)),a,b,d) for j,(a,b,d) in enumerate(ls)]
def project2(pairs,info):
    ref={};Y=[];W=[]
    for u,a,b,d in info:
        if not u:continue
        zy=[]
        for g0,g1 in pairs:
            key=(a,b,d,g0&a,g1&b,(g0^g1)&d)
            if key not in ref:ref[key]=len(ref)
            zy.append(ref[key])
        W.append(u);Y.append(zy)
    assert abs(sum(W)-1)<1e-9
    return np.array(W),np.array(Y).T,len(ref)
pf.project=project2
def settings(mode,order=None,first=None,actions=None):
    acts=program(mode,order,first) if actions is None else actions
    return dict(pairs=states(len(mode),mode),info=sequence(acts))
def rank(ini,name,mode,tol=4e-8):
    o=solve_profile(name,ini,tol=tol,**settings(mode))
    print(name,mode,'%.9f'%value(o),'%.2f'%o.prog.o.solve_time,o.prog.o.status,flush=True)
    return o
if __name__=='__main__':
    ini=json.loads(open('profiles.out').read().strip().splitlines()[-1])
    for k in ['P','AND','andnot','nor','mux00','mux01']:
        m=len(funcs()[k]).bit_length()-1
        for md in itertools.product('*?',repeat=m):
            rank(ini,k,''.join(md))
        if m<3:
            for md in itertools.product('*+-',repeat=m):
                if all(c=='*' for c in md):continue
                rank(ini,k,''.join(md))

