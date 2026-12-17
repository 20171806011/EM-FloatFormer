"""Offline exact valued-elimination tests, including native noisy feedback."""
from itertools import combinations, product
from fractions import Fraction as F
from random import Random


def pareto(table):
    return {a:v for a,v in table.items() if not any(
        b!=a and all(x<=y for x,y in zip(b,a)) for b in table)}


def add_tuple(a,b):
    return tuple(x+y for x,y in zip(a,b))


def minfill(dom,factors):
    neighbors={v:set() for v in dom}
    for scope,_ in factors:
        for x,y in combinations(scope,2):
            neighbors[x].add(y); neighbors[y].add(x)
    out=[]
    while neighbors:
        v=min(neighbors,key=lambda x:(sum(b not in neighbors[a] for a,b in combinations(neighbors[x],2)),
                                     len(neighbors[x]),x))
        live=neighbors.pop(v)
        for u in sorted(live):
            neighbors[u].remove(v)
            neighbors[u].update(live-{u})
        out.append(v)
    return out


def eliminate(dom,factors,dim,order=None,caps=None):
    """Each summarized row retains an explicit independent interior witness."""
    order=order or minfill(dom,factors)
    fac=[(s,{a:{c:{}} for a,c in t.items()}) for s,t in factors]
    peak=0; cases=0
    for v in order:
        here=[(s,t) for s,t in fac if v in s]
        if not here:
            continue
        fac=[(s,t) for s,t in fac if v not in s]
        bag=tuple(sorted(set.union(*(set(s) for s,t in here))))
        remain=tuple(u for u in bag if u!=v)
        peak=max(peak,len(bag)-1)
        out={}
        for values in product(*(dom[u] for u in bag)):
            cases+=1
            a=dict(zip(bag,values))
            good={(0,)*dim:{v:a[v]}}
            for s,t in here:
                opts=t.get(tuple(a[u] for u in s),{})
                joined={}
                for p,pw in good.items():
                    for q,qw in opts.items():
                        w=add_tuple(p,q)
                        if caps and any(x>z for x,z in zip(w,caps)):
                            continue
                        assert not (pw.keys()&qw.keys())
                        joined.setdefault(w,{**pw,**qw})
                good=pareto(joined)
                if not good:
                    break
            if good:
                k=tuple(a[u] for u in remain)
                out[k]=pareto({**out.get(k,{}),**good})
        fac.append((remain,out))
    result={(0,)*dim:{}}
    for s,t in fac:
        assert not s
        joined={}
        for p,pw in result.items():
            for q,qw in t.get((),{}).items():
                w=add_tuple(p,q)
                if caps and any(x>z for x,z in zip(w,caps)):
                    continue
                assert not (pw.keys()&qw.keys())
                joined.setdefault(w,{**pw,**qw})
        result=pareto(joined)
    return result,peak,cases


def make_factor(dom,scope,fn):
    scope=tuple(sorted(scope))
    out={}
    for vals in product(*(dom[x] for x in scope)):
        c=fn(dict(zip(scope,vals)))
        if c is not None:
            out[vals]=c
    return scope,out


def validate(fac,witness):
    out=None
    for s,t in fac:
        c=t[tuple(witness[v] for v in s)]
        out=c if out is None else add_tuple(out,c)
    return out


def ordered_example():
    first=(0,0,1,1,2,2)
    lo=(0,0,0,1,1,2)
    hi=(0,1,1,2,2,2)
    dom={f'x{i}':tuple((a,b) for b in range(l,h+1)) for i,(a,l,h) in enumerate(zip(first,lo,hi))}
    fac=[make_factor(dom,('x0',),lambda a:(1,1,1))]
    for i in range(5):
        u=f'x{i}';v=f'x{i+1}'
        def edge(a,u=u,v=v):
            p=a[u];q=a[v]
            return (int(p!=q),int(p[0]!=q[0]),int(p[1]!=q[1])) if all(x<=y for x,y in zip(p,q)) else None
        fac.append(make_factor(dom,(u,v),edge))
    found,w,c=eliminate(dom,fac,3,tuple(dom))
    assert w==1
    brute=pareto({(len(set(p)),len({x for x,_ in p}),len({y for _,y in p})):()
                 for p in product(*dom.values())})
    assert set(found)==set(brute)=={(3,3,3),(4,3,2)}
    for loss,wit in found.items():
        assert validate(fac,wit)==loss
    print('Ordered-band path: width',w,'with',c,'boundary assignments; optimal profiles',sorted(found))


def physical_cut_risk(n,edges,c):
    # Actual finite-prior cut model: faithful and replaced vertex and edge reads.
    total=sum(m for _,_,m in edges)
    winU=winV=F(0)
    eps=F(1,8)
    for e,(v0,v1,wt) in enumerate(edges):
        for s,w,z,h in product(range(2),repeat=4):
            for x in range(n):
                xp=F(1,4*n)+(F(3,4) if x==(v0,v1)[s] else 0)
                zp=F(7,8) if z==w else F(1,8)
                hp=F(3,4) if h else F(1,4)
                for j,(q0,q1,jw) in enumerate(edges):
                    jp=int(j==e) if h else F(jw,total)
                    if not jp:
                        continue
                    path=F(wt,total*4)*xp*zp*hp*jp
                    b=int(c[x]==c[q1])
                    winU+=path*(F(1,2)+eps*(h and z==w and b==s))
                    winV+=path*(F(5,8)+F(z==w,4))
    return F(1)-winU,F(1)-winV


def cut_examples():
    rng=Random(20261214)
    widest=0; evaluated=0; cases=0
    for n in range(3,8):
        for t in range(6):
            edges=[(i,i+1,rng.randrange(1,5)) for i in range(n-1)]
            edges += [(i,i+2,rng.randrange(1,5)) for i in range(n-2) if (i+t)%3!=0]
            dom={f'v{i}':(0,1) for i in range(n)}
            fac=[make_factor(dom,(f'v{i}',f'v{j}'),
                             lambda a,i=i,j=j,w=w:(w*int(a[f'v{i}']==a[f'v{j}']),))
                 for i,j,w in edges]
            got,width,nrows=eliminate(dom,fac,1,tuple(dom)); e,=got
            brute=min(sum(w*(a[i]==a[j]) for i,j,w in edges) for a in product((0,1),repeat=n))
            assert e==(brute,)
            best=got[e]
            assert validate(fac,best)==e
            if n<=5:
                c=tuple(best[f'v{i}'] for i in range(n))
                risks=physical_cut_risk(n,edges,c)
                assert risks==(F(877,2048)+F(63*e[0],2048*sum(w for _,_,w in edges)),F(5,32))
                cases+=1
            widest=max(widest,width);evaluated+=nrows
    print('Finite-prior constrained cut: 30 exact graph optima;',
          cases,'original-kernel integrations, width at most',widest,'and',evaluated,'evaluated bag assignments')


def probmass(z,b,y,u,v):
    # Draw U,V uniformly; first BSC(U, 1/4), then BSC(V) quality depends on b=U.
    first=3 if z==u else 1
    p=7 if b==u else 5
    return first*(p if y==v else 8-p) # numerator /128


def local_loss(z,b,y,report,q):
    return sum(probmass(z,b,y,u,v) for u,v in product((0,1),repeat=2)
               if (u,v)[q]!=report)


def active_feedback():
    bits=(0,1)
    dom={f'f{z}':bits for z in bits}
    dom.update({f'r{z}':bits for z in bits})
    dom.update({f'a{l}':bits for l in bits})
    dom.update({f'u{l}{y}':bits for l,y in product(bits,repeat=2)})
    dom.update({f'd{l}{q}':bits for l,q in product(bits,repeat=2)})
    dom.update({f't{z}{b}{y}':(-1,0,1) for z,b,y in product(bits,repeat=3)})
    fac=[];zero=(0,0)
    def gate(scope,pred):
        fac.append(make_factor(dom,scope,lambda a:zero if pred(a) else None))
    for z,l in product(bits,repeat=2):
        f=f'f{z}';r=f'r{z}';a=f'a{l}'
        gate((f,r,a),lambda h,f=f,r=r,a=a,l=l:h[f]!=l or h[r]==h[a])
    for z,b,y in product(bits,repeat=3):
        h=f't{z}{b}{y}';r=f'r{z}';f=f'f{z}'
        gate((h,r),lambda a,h=h,r=r,b=b:(a[h]!=-1)==(a[r]==b))
        for l in bits:
            s=f'u{l}{y}'
            gate((h,r,f,s),lambda a,h=h,r=r,f=f,s=s,b=b,l=l:
                 a[r]!=b or a[f]!=l or a[h]==a[s])
        for q in bits:
            d0=f'd0{q}';d1=f'd1{q}'
            def fee(a,h=h,z=z,b=b,y=y,d0=d0,d1=d1,q=q):
                t=a[h]
                w=0 if t==-1 else local_loss(z,b,y,(a[d0],a[d1])[t],q)
                return (w,0) if q==0 else (0,w)
            fac.append(make_factor(dom,(h,d0,d1),fee))
    got,width,rows=eliminate(dom,fac,2)
    raw=set()
    for f0,f1,a0,a1,u00,u01,u10,u11,d00,d01,d10,d11 in product(bits,repeat=12):
        v=[0,0]
        for z,y in product(bits,repeat=2):
            f=(f0,f1)[z]
            b=(a0,a1)[f]
            t=((u00,u01),(u10,u11))[f][y]
            for q in bits:
                val=((d00,d01),(d10,d11))[t][q]
                v[q]+=local_loss(z,b,y,val,q)
        raw.add(tuple(v))
    assert set(got)==set(pareto({w:() for w in raw}))
    for w,sol in got.items():
        assert validate(fac,sol)==w
    for a,b in ((40,40),(32,64),(64,32),(64,64)):
        restricted,_,_=eliminate(dom,fac,2,caps=(a,b))
        assert set(restricted)=={w for w in got if w[0]<=a and w[1]<=b}
    print('Two noisy reads, two late queries: width',width,'evaluated',rows,
          'bag tuples; all 4096 true finite controllers agree; raw losses /128',sorted(got))


def numeric_frontier():
    n=9
    dom={f'v{i}':(0,1) for i in range(n)}
    fac=[make_factor(dom,(f'v{i}',),lambda a,i=i:((1<<i)*a[f'v{i}'],(1<<i)*(1-a[f'v{i}'])))
         for i in range(n)]
    got,w,_=eliminate(dom,fac,2)
    assert w==0 and set(got)=={(j,(1<<n)-1-j) for j in range(1<<n)}
    for loss,wit in got.items():
        assert validate(fac,wit)==loss
    rng=Random(23)
    checks=0
    for i in range(45):
        terms=[F(rng.randrange(90),rng.randrange(1,32)) for _ in range(i+1)]
        step=F(1,59*len(terms))
        f=sum(terms)
        lo=sum((v//step)*step for v in terms)
        hi=sum((-(-v//step))*step for v in terms)
        assert f-F(1,59)<=lo<=f<=hi<=f+F(1,59)
        checks+=1
    print('Width-zero arithmetic frontier:',len(got),'nondominated pairs;',
          checks,'exact rounded lifetime budgets.')


if __name__=='__main__':
    ordered_example()
    cut_examples()
    active_feedback()
    numeric_frontier()
