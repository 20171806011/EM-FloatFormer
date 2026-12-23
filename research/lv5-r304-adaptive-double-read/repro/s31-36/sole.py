"""R304. Projecting one star to its individual edges. Requires edges.py (Appendix 31)."""
from edges import *
import zlib,base64
def oriented(a,b,w):
    assert 0<=a<12 and w in (0,1)
    assert 0<=b<12 if w else b in core
    m,d=forms[a];t,e=forms[b]
    return (0,1)+(1,)*(d-1)+(0,)*(e-w),[(m,*range(1,d+1)),(t,*((0,) if w else ()),*range(d+1,d+e+1-w))]

roles={0:[0],1:[1,2],3:[3,3],4:[4,4],6:[6,8,10],7:[7,9,11]}
caps=[[a for a,row in HULL[str(d)+"."+str(m)]]for d,m in ms]
forb={(a,b,w)for (a,b,w),r0 in ROWS+EXTRA}
def allowed(a):
    c=[(b,1) for b in range(12) if b!=5 and (min(a,b),max(a,b),1)not in forb]
    c.extend((b,0)for b in core if b!=5 and (a,b,0)not in forb)
    return [e for e in c if not(e[1] and {a,e[0]}in ({2,3},{3,9}))]
def order(m,j):
    f,d=forms[m]
    a=roles[m][j]
    for t in permutations([u for u in range(d)if u!=j]):
        p=(j,*t)
        # v[k] is input number p[k] in the unpermuted coordinates
        def rep(v):
            return bits(f,table(bits(v,p.index(k))for k in range(d)))
        if table(rep(v)for v in range(1<<d))==forms[a][0]:return p
    raise AssertionError
@lru_cache(None)
def pr(d,m,x,y,g,h):
    if h[0]==-2:
        _,j,k=h
        assert 0<=j<d and 0<=k<5
        s=bits(y,j);t=bits(g,j)
        return (Q(115,1000)-s,s-Q(283,1000),t-Q(316,1000),(s^t)-Q(113,1000),2*(s|t)-Q(697,1000))[k]
    return min(proj_op(d,m,h,(x,y,g),q,r,cl)for q,r in product((ql,qh),(rl,rh)))-1
def project(root,j,b,w,rr,ss,odds=False):
    a=roles[root][j]
    cols,trees=oriented(a,b,w)
    p=order(root,j)
    f,d=forms[root]
    lo=subscore(a,b,w,1,trees,ss)
    out={}
    for v in product((0,1),repeat=len(cols)):
        z=tuple(v[1+p.index(k)]for k in range(d))
        f0=value(trees[0],v); y=table(z)
        assert f0==bits(f,y)
        g=value(trees[1],v)
        assert v[1]==z[j]
        key=v[1],table(v[k]for k in trees[1][1:]),f0 if w else -1
        H=lo[key]+sum(t*edge(h,v,cols,trees,(a,b),caps)for h,t in rr)
        if odds:
            a0=value(trees[1],(0,*v[1:]))
            a1=value(trees[1],(1,*v[1:]))
            assert g==(a1 if v[0] else a0)
            idx=v[0],y,a0+2*a1
        else:idx=v[0],y,g
        out[idx]=min(H,out.get(idx,H))
    return out,1<<len(cols)

def unique(job,cert):
    root,conf,a=job
    f,d=forms[root]
    assert root in (1,6) and a in (2,6,10,11)
    assert len(conf)==d and all(type(t)==int and t>0 for row in cert for h,t in row)
    ext={};cols=0;co=0;off=1
    for j,(b,w)in enumerate(conf):
        if b<0:
            assert b==w==-1
            continue
        assert w==0 and (b,w)in allowed(roles[root][j])
        ext[j],n=project(root,j,b,w,cert[off],cert[off+1])
        off+=2;cols+=n
    assert off+2==len(cert)
    score={}
    for x,y,g in product(range(2),range(1<<d),range(1<<d)):
        terms=[E.get((x,y,bits(g,j)))for j,E in ext.items()]
        if None in terms:continue
        score[x,y,g]=sum(t*pr(d,f,x,y,g,tuple(h))for h,t in cert[0])+sum(terms)
    col,gs=oriented(a,root,0)
    edge0,sr=cert[off:]
    side=subscore(a,root,0,0,gs,sr)
    gap=Q(999)
    def cost(z):
        key=z[0],table(z[j] for j in gs[0][1:]),value(gs[1],z)
        return side[key]+sum(t*edge(h,z,col,gs,(a,root),caps)for h,t in edge0)
    for u in product((0,1),repeat=len(col)-1):
        zero=(u[0],0,*u[1:]);one=(u[0],1,*u[1:])
        y=table(u[-d:])
        assert bits(f,y)==value(gs[1],zero)==value(gs[1],one)
        delta=(u[0]^value(gs[0],one))-(u[0]^value(gs[0],zero))
        exp=1-2*bits(f,y)+delta
        p0=cost(zero);p1=cost(one)
        have=0
        for g in range(1<<d):
            if (0,y,g) not in score or (1,y,g)not in score:continue
            co+=1;have+=1
            for rho in (lower(1,exp,0),1/lower(-1,-exp,0)):
                L=(score[0,y,g]+p0+rho*(score[1,y,g]+p1))/(1+rho)
                assert L>0,(job,u,g,float(L/S))
                gap=min(gap,L/S)
        assert have
    return sum(map(len,cert)),cols+(1<<len(col)),co,gap

def check(data):
    stats={}
    for job,cert in data:
        t,u,v,s=unique(job,cert)
        row=stats.setdefault(job[0],[0,0,0,0,Q(1)])
        row[0]+=1;row[1]+=t;row[2]+=u;row[3]+=v;row[4]=min(row[4],s)
    for k,row in stats.items():print(label[k],*row[:4],float(row[4]))
    def nm(c):
        return ''.join(label[b]+str(w)for b,w in c)
    def survives(t,config,a):
        for (r,c,s),proof in data:
            if r==t and s==a and all(b<0 or (b,w)==p for (b,w),p in zip(c,config)):return False
        return True
    for t in (1,6):
        opts=[[e for e in allowed(j)if not e[1]]for j in roles[t]]
        for a in (2,6,10,11):
            full=list(product(*opts))
            left=[c for c in full if survives(t,c,a)]
            print(label[a]+label[t],len(full),len(left),' '.join(sorted(set(map(nm,left)))))
            assert a!=10 or not left
            for c in left:
                if t==1:
                    if a==2:assert c[0]==(6,0)and c[1]in ((6,0),(7,0))
                    if a==11:assert c[0]in ((1,0),(6,0))
                if t==6:
                    assert c[1]!=(3,0)
                    if a==2:assert c[1]==(6,0)and c[0]in ((6,0),(7,0))
                    if a==11:assert c[1]in ((1,0),(6,0)) and c[0]in ((6,0),(7,0))

DATA=json.loads(zlib.decompress(base64.b64decode('''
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
''')))
if __name__=='__main__':
    projection(HULL)
    check_edges(ROWS,HULL)
    check(DATA)
